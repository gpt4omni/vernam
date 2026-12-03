//! Closed-Loop Lean 4 <-> Rust Conformance Suite (`tests/lean_conformance.rs`).
//!
//! Invokes the machine-checked Lean 4 executable `lake exe vernam-conformance-gen`
//! (default 10,000 vectors, overrideable via `VRNM_CONFORMANCE_COUNT`) and verifies
//! bit-exact parity across all 7 formal subsystems:
//!   1. `field127`
//!   2. `ifma` (portable `(52, 52, 23)` IFMA model + 8-wide SIMD `mul_mod_8x`)
//!   3. `supply_turnstile` (Q60 decay, cumulative cap, fee burn, turnstile `drain_only`)
//!   4. `spdz_mac` (MAC residuals, Schwartz-Zippel RLC, `EpochTaintLatch`)
//!   5. `bft_bgw` (`compute_bft_params`, quorum intersection, `LockState`, Shamir PSS)
//!   6. `certified_randomness` (integer rational CHSH verifier, 1-of-M & Toeplitz)
//!   7. `commit_gate_ots` (0-safe underflow-free `ots_hwm + ots_window_64` sliding window)
//!
//! Also parses `formal/spec_constants.json` with a zero-dependency parser and verifies
//! Rust kernel constants against the canonical specification.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vernam_persist::{
    AccountId, AuthenticatedShieldWithdraw, DurableKernel, EpochBarrierAction, ExpressTx,
    KERNEL_HEADER_BYTES, PersistError, SafetyFreezeState, ShieldDepositTx, ShieldWithdrawTx,
    WaveProposal, compute_header_hash_from_bytes, compute_wave_ops_root,
};
use vernam_primitives::ots_window::{MAX_OTS_JUMP, check_and_mark_ots_leaf};
use vernam_primitives::{
    bft_sm, circuit, crypto_suite, domains, field, mpc_checks, multi_asset_turnstile, proof_tokens,
    randomness, shamir, spdz, supply, turnstile,
};
use vernam_rs::simd_field::{Field8x, mul_mod_8x};

// ============================================================================
// Zero-Dependency Canonical JSON Parser
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum JsonVal {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<JsonVal>),
    Object(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self) -> &BTreeMap<String, JsonVal> {
        match self {
            JsonVal::Object(m) => m,
            other => panic!("expected JSON object, got {:?}", other),
        }
    }

    fn as_arr(&self) -> &[JsonVal] {
        match self {
            JsonVal::Array(v) => v,
            other => panic!("expected JSON array, got {:?}", other),
        }
    }

    fn as_str(&self) -> &str {
        match self {
            JsonVal::Str(s) => s.as_str(),
            other => panic!("expected JSON string, got {:?}", other),
        }
    }

    fn as_bool(&self) -> bool {
        match self {
            JsonVal::Bool(b) => *b,
            other => panic!("expected JSON bool, got {:?}", other),
        }
    }

    fn is_null(&self) -> bool {
        matches!(self, JsonVal::Null)
    }

    fn get(&self, key: &str) -> &JsonVal {
        self.as_obj()
            .get(key)
            .unwrap_or_else(|| panic!("missing JSON object key '{}'", key))
    }

    fn as_u128(&self) -> u128 {
        match self {
            JsonVal::Number(s) | JsonVal::Str(s) => s
                .parse::<u128>()
                .unwrap_or_else(|e| panic!("failed to parse u128 from '{}': {}", s, e)),
            other => panic!("expected JSON integer/string u128, got {:?}", other),
        }
    }

    fn as_u64(&self) -> u64 {
        let v = self.as_u128();
        u64::try_from(v).unwrap_or_else(|_| panic!("u128 value {} overflows u64", v))
    }

    fn as_usize(&self) -> usize {
        let v = self.as_u128();
        usize::try_from(v).unwrap_or_else(|_| panic!("u128 value {} overflows usize", v))
    }

    fn as_opt_u128(&self) -> Option<u128> {
        if self.is_null() {
            None
        } else {
            Some(self.as_u128())
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            other => Err(format!(
                "expected byte '{}' at offset {}, got {:?}",
                expected as char, self.pos, other
            )),
        }
    }

    fn parse_root(&mut self) -> Result<JsonVal, String> {
        let val = self.parse_value()?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(format!(
                "unexpected trailing data at offset {}",
                self.pos
            ));
        }
        Ok(val)
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| format!("unexpected EOF at offset {}", self.pos))?;
        match b {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => self.parse_string().map(JsonVal::Str),
            b't' => self.parse_literal(b"true", JsonVal::Bool(true)),
            b'f' => self.parse_literal(b"false", JsonVal::Bool(false)),
            b'n' => self.parse_literal(b"null", JsonVal::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => Err(format!(
                "unexpected byte 0x{:02x} at offset {}",
                other, self.pos
            )),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes.len() - self.pos >= lit.len()
            && &self.bytes[self.pos..self.pos + lit.len()] == lit
        {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at offset {}", self.pos))
        }
    }

    fn parse_number(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let mut has_digits = false;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() {
                has_digits = true;
                self.pos += 1;
            } else {
                break;
            }
        }
        if !has_digits {
            return Err(format!("invalid number at offset {}", start));
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            while let Some(b) = self.peek() {
                if b.is_ascii_digit() {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            while let Some(b) = self.peek() {
                if b.is_ascii_digit() {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| format!("utf8 error in number: {}", e))?;
        Ok(JsonVal::Number(s.to_string()))
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.bytes.len() - self.pos < 4 {
            return Err(format!("truncated \\uXXXX escape at offset {}", self.pos));
        }
        let s = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|e| format!("invalid hex utf8: {}", e))?;
        let val = u16::from_str_radix(s, 16)
            .map_err(|e| format!("invalid \\uXXXX escape '{}': {}", s, e))?;
        self.pos += 4;
        Ok(val)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| format!("unterminated escape at offset {}", self.pos))?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        let ch = char::from_u32(code as u32)
                            .ok_or_else(|| format!("unsupported surrogate 0x{:04x}", code))?;
                        out.push(ch);
                    }
                    other => {
                        return Err(format!(
                            "invalid string escape '\\{}' at offset {}",
                            other as char, self.pos
                        ));
                    }
                }
            } else if b < 0x80 {
                out.push(b as char);
                self.pos += 1;
            } else {
                let tail = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|e| format!("invalid utf8 in string: {}", e))?;
                let ch = tail.chars().next().ok_or("unexpected utf8 end")?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'[')?;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Array(items));
                }
                other => {
                    return Err(format!(
                        "expected ',' or ']' in array at offset {}, got {:?}",
                        self.pos, other
                    ));
                }
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'{')?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':')?;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Object(map));
                }
                other => {
                    return Err(format!(
                        "expected ',' or '}}' in object at offset {}, got {:?}",
                        self.pos, other
                    ));
                }
            }
        }
    }
}

fn parse_json(input: &str) -> JsonVal {
    JsonParser::new(input)
        .parse_root()
        .unwrap_or_else(|e| panic!("JSON parse failure: {}", e))
}

// ============================================================================
// Helpers: Workspace Paths, Temp File Guard, Lean Invocation
// ============================================================================

struct TempFileGuard(PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn manifest_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn conformance_count() -> usize {
    env::var("VRNM_CONFORMANCE_COUNT")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(10_000)
}

fn generate_lean_conformance_bundle(count: usize) -> JsonVal {
    let formal_dir = manifest_dir().join("formal");
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let out_path = env::temp_dir().join(format!(
        "vernam_lean_conformance_{}_{}_{}.json",
        std::process::id(),
        count,
        seq
    ));
    let _guard = TempFileGuard(out_path.clone());

    let output = Command::new("lake")
        .args([
            "exe",
            "vernam-conformance-gen",
            "--count",
            &count.to_string(),
            "--out",
        ])
        .arg(&out_path)
        .current_dir(&formal_dir)
        .output()
        .unwrap_or_else(|e| {
            panic!(
                "failed to invoke `lake exe vernam-conformance-gen` in {}: {}",
                formal_dir.display(),
                e
            )
        });

    assert!(
        output.status.success(),
        "lake exe vernam-conformance-gen failed (status={}):\nstdout: {}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let payload = fs::read_to_string(&out_path).unwrap_or_else(|e| {
        panic!(
            "failed to read Lean conformance output {}: {}",
            out_path.display(),
            e
        )
    });
    parse_json(&payload)
}

fn read_spec_constants(path: &Path) -> JsonVal {
    let text = fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", path.display(), e));
    parse_json(&text)
}

// ============================================================================
// Subsystem Verification Routines (All 7 Subsystems)
// ============================================================================

fn verify_field127_vectors(vectors: &[JsonVal]) -> usize {
    assert!(!vectors.is_empty(), "field127 vector set must be non-empty");
    for (idx, v) in vectors.iter().enumerate() {
        let a = v.get("a").as_u128();
        let b = v.get("b").as_u128();
        let exp_ra = v.get("reduce_a").as_u128();
        let exp_rb = v.get("reduce_b").as_u128();
        let exp_add = v.get("add").as_u128();
        let exp_sub = v.get("sub").as_u128();
        let exp_mul = v.get("mul").as_u128();
        let pow_exp = v.get("pow_exp").as_u128();
        let exp_pow = v.get("pow").as_u128();
        let exp_inv = v.get("inv").as_opt_u128();

        let got_ra = field::reduce(a);
        let got_rb = field::reduce(b);
        assert_eq!(got_ra, exp_ra, "field127[{}] reduce(a) mismatch", idx);
        assert_eq!(got_rb, exp_rb, "field127[{}] reduce(b) mismatch", idx);
        assert_eq!(field::add_mod(a, b), exp_add, "field127[{}] add_mod mismatch", idx);
        assert_eq!(field::sub_mod(a, b), exp_sub, "field127[{}] sub_mod mismatch", idx);
        assert_eq!(field::mul_mod(a, b), exp_mul, "field127[{}] mul_mod mismatch", idx);
        assert_eq!(
            field::pow_mod(a, pow_exp),
            exp_pow,
            "field127[{}] pow_mod mismatch",
            idx
        );
        assert_eq!(
            field::ct_pow_mod(a, pow_exp),
            exp_pow,
            "field127[{}] ct_pow_mod mismatch",
            idx
        );
        assert_eq!(field::inv_mod(a), exp_inv, "field127[{}] inv_mod mismatch", idx);

        // Verify typed PublicField / NonZeroPublicField parity as well.
        let pa = field::PublicField::reduce_from(a);
        let pb = field::PublicField::reduce_from(b);
        assert_eq!(pa.add(pb).as_u128(), exp_add);
        assert_eq!(pa.sub(pb).as_u128(), exp_sub);
        assert_eq!(pa.mul(pb).as_u128(), exp_mul);
        match exp_inv {
            None => assert!(pa.to_nonzero().is_err(), "field127[{}] expected zero", idx),
            Some(inv_v) => {
                let nz = pa.to_nonzero().expect("field127 non-zero element");
                assert_eq!(nz.inv().as_u128(), inv_v, "field127[{}] typed inv mismatch", idx);
                assert_eq!(field::mul_mod(a, inv_v), 1, "field127[{}] a*inv != 1", idx);
            }
        }
    }
    vectors.len()
}

fn verify_ifma_vectors(vectors: &[JsonVal]) -> usize {
    assert!(!vectors.is_empty(), "ifma vector set must be non-empty");
    let mut lane_a = [0u128; 8];
    let mut lane_b = [0u128; 8];
    let mut lane_exp = [0u128; 8];
    let mut lane_fill = 0usize;

    for (idx, v) in vectors.iter().enumerate() {
        let a = v.get("a").as_u128();
        let b = v.get("b").as_u128();
        let exp_l0 = v.get("out_l0").as_u64();
        let exp_l1 = v.get("out_l1").as_u64();
        let exp_l2 = v.get("out_l2").as_u64();
        let exp_unpacked = v.get("unpacked").as_u128();

        let la = field::ifma_model::to_limbs_52_52_23(a);
        let lb = field::ifma_model::to_limbs_52_52_23(b);
        let out = field::ifma_model::fma_mod_ifma_model([0, 0, 0], la, lb);
        assert_eq!(
            out,
            [exp_l0, exp_l1, exp_l2],
            "ifma[{}] (52,52,23) limb tuple mismatch",
            idx
        );
        assert_eq!(
            field::ifma_model::from_limbs_52_52_23(out),
            exp_unpacked,
            "ifma[{}] from_limbs mismatch",
            idx
        );
        assert_eq!(
            field::ifma_model::mul_mod_ifma_model(a, b),
            exp_unpacked,
            "ifma[{}] mul_mod_ifma_model mismatch",
            idx
        );
        assert_eq!(
            field::mul_mod(a, b),
            exp_unpacked,
            "ifma[{}] scalar mul_mod mismatch",
            idx
        );

        lane_a[lane_fill] = a;
        lane_b[lane_fill] = b;
        lane_exp[lane_fill] = exp_unpacked;
        lane_fill += 1;

        if lane_fill == 8 {
            let va = Field8x::from_u128_array(lane_a);
            let vb = Field8x::from_u128_array(lane_b);
            let prod = mul_mod_8x(&va, &vb);
            assert!(prod.is_canonical_limbs(), "ifma[{}..={}] non-canonical SIMD limbs", idx - 7, idx);
            let got = prod.to_u128_array();
            assert_eq!(
                got,
                lane_exp,
                "ifma[{}..={}] simd mul_mod_8x mismatch",
                idx - 7,
                idx
            );
            lane_fill = 0;
        }
    }

    if lane_fill > 0 {
        for j in lane_fill..8 {
            lane_a[j] = 0;
            lane_b[j] = 0;
            lane_exp[j] = 0;
        }
        let va = Field8x::from_u128_array(lane_a);
        let vb = Field8x::from_u128_array(lane_b);
        let prod = mul_mod_8x(&va, &vb);
        assert!(prod.is_canonical_limbs(), "ifma tail non-canonical SIMD limbs");
        let got = prod.to_u128_array();
        assert_eq!(got, lane_exp, "ifma tail simd mul_mod_8x mismatch");
    }

    vectors.len()
}

fn verify_supply_and_turnstile_vectors(vectors: &[JsonVal]) -> usize {
    assert!(
        !vectors.is_empty(),
        "supply_turnstile vector set must be non-empty"
    );
    for (idx, v) in vectors.iter().enumerate() {
        let epoch = v.get("epoch").as_u64();
        let exp_reward = v.get("reward").as_u64();
        let exp_cap = v.get("max_supply_cap").as_u64();
        let fee = v.get("fee").as_u64();
        let exp_burned = v.get("fee_burned").as_u64();
        let exp_val = v.get("fee_validator").as_u64();

        assert_eq!(
            supply::smooth_epoch_reward(epoch),
            exp_reward,
            "supply_turnstile[{}] smooth_epoch_reward({}) mismatch",
            idx,
            epoch
        );
        assert_eq!(
            supply::max_cumulative_supply_at_epoch(epoch),
            exp_cap,
            "supply_turnstile[{}] max_cumulative_supply_at_epoch({}) mismatch",
            idx,
            epoch
        );
        let (got_burned, got_val) = supply::split_fee_burn(fee);
        assert_eq!(
            (got_burned, got_val),
            (exp_burned, exp_val),
            "supply_turnstile[{}] split_fee_burn({}) mismatch",
            idx,
            fee
        );
        assert_eq!(
            got_burned.checked_add(got_val),
            Some(fee),
            "supply_turnstile[{}] fee conservation violated",
            idx
        );
    }

    // Verify ShieldedPoolTurnstile drain_only transitions and solvency invariants.
    let mut pool = turnstile::ShieldedPoolTurnstile::new(
        turnstile::ShieldedPoolId(7),
        500 * supply::VERN_PER_VRNM,
    );
    pool.deposit(100 * supply::VERN_PER_VRNM)
        .expect("initial turnstile deposit");
    pool.on_epoch_rollover();
    assert_eq!(pool.epoch_withdrawal_limit(), 10 * supply::VERN_PER_VRNM);
    assert_eq!(
        pool.withdraw(10 * supply::VERN_PER_VRNM + 1),
        Err(turnstile::TurnstileError::VelocityCapExceeded)
    );
    pool.withdraw(10 * supply::VERN_PER_VRNM)
        .expect("within velocity cap");
    assert_eq!(pool.locked(), 90 * supply::VERN_PER_VRNM);
    assert_eq!(
        pool.locked() + pool.total_withdrawn(),
        pool.total_deposited()
    );

    // f=1 SPDZ abort rotates spdz_epoch without flipping drain_only.
    assert_eq!(pool.rotate_spdz_epoch().expect("spdz epoch rotate"), 1);
    assert!(!pool.is_drain_only());

    // Objective TurnstileSolvencyAnomaly requires full-committee VerifiedMacReceipt,
    // quorum-signed PhaseTurnstileAudit QC, and non-zero delta (CRIT-03).
    let params = bft_sm::compute_bft_params(4).expect("bft params");
    let mut signers = [
        proof_tokens::PqSignerKey::from_seed([1u8; 32], 4).expect("signer 0"),
        proof_tokens::PqSignerKey::from_seed([2u8; 32], 4).expect("signer 1"),
        proof_tokens::PqSignerKey::from_seed([3u8; 32], 4).expect("signer 2"),
        proof_tokens::PqSignerKey::from_seed([4u8; 32], 4).expect("signer 3"),
    ];
    signers.sort_by_key(|s| s.public_key());
    let comm_keys = [
        signers[0].public_key(),
        signers[1].public_key(),
        signers[2].public_key(),
        signers[3].public_key(),
    ];
    let comm_root = proof_tokens::compute_committee_root(&comm_keys);
    let residuals = [
        field::SecretField::ZERO,
        field::SecretField::ZERO,
        field::SecretField::ZERO,
        field::SecretField::ZERO,
    ];
    let latch = spdz::EpochTaintLatch::new(0, 1);
    let zero_delta_err = latch
        .with_exclusive_opening(|tok| {
            let receipt = spdz::verify_mac_residuals_with_token(tok, &residuals)?;
            let transcript = turnstile::compute_turnstile_audit_transcript_digest(
                1,
                0,
                42,
                1,
                turnstile::ShieldedPoolId(7),
                receipt.opening_seq(),
                &comm_root,
                field::PublicField::ZERO,
                receipt.residual_count(),
                &receipt.residuals_digest(),
            );
            let ctx = domains::ReplayContext::new(
                1,
                0,
                42,
                7,
                domains::DomainTag::FraudCertTurnstile,
            );
            let votes = [
                proof_tokens::QuorumVoteInput {
                    validator_id: 0,
                    signature: signers[0]
                        .sign_qc_vote(0, &ctx, 0, 42, 0, &transcript, &comm_root)
                        .expect("vote 0"),
                },
                proof_tokens::QuorumVoteInput {
                    validator_id: 1,
                    signature: signers[1]
                        .sign_qc_vote(0, &ctx, 1, 42, 0, &transcript, &comm_root)
                        .expect("vote 1"),
                },
                proof_tokens::QuorumVoteInput {
                    validator_id: 2,
                    signature: signers[2]
                        .sign_qc_vote(0, &ctx, 2, 42, 0, &transcript, &comm_root)
                        .expect("vote 2"),
                },
            ];
            let audit_qc = proof_tokens::VerifiedQuorumCert::<proof_tokens::PhaseTurnstileAudit>::verify_and_mint(
                ctx, 42, 0, transcript, comm_root, params, &comm_keys, &votes,
            )
            .expect("audit qc");
            let res = turnstile::TurnstileSolvencyAnomaly::from_verified_audit(
                turnstile::ShieldedPoolId(7),
                42,
                field::PublicField::ZERO,
                &receipt,
                &audit_qc,
            );
            Ok::<_, spdz::SpdzKernelError>((res, receipt))
        })
        .expect("exclusive opening with zero residual succeeds");
    assert_eq!(
        zero_delta_err,
        Err(turnstile::TurnstileError::ZeroAnomalyDelta)
    );

    let delta = field::PublicField::from_u64(13);
    let anomaly = latch
        .with_exclusive_opening(|tok| {
            let receipt = spdz::verify_mac_residuals_with_token(tok, &residuals)?;
            let transcript = turnstile::compute_turnstile_audit_transcript_digest(
                1,
                0,
                42,
                1,
                turnstile::ShieldedPoolId(7),
                receipt.opening_seq(),
                &comm_root,
                delta,
                receipt.residual_count(),
                &receipt.residuals_digest(),
            );
            let ctx = domains::ReplayContext::new(
                1,
                0,
                42,
                7,
                domains::DomainTag::FraudCertTurnstile,
            );
            let votes = [
                proof_tokens::QuorumVoteInput {
                    validator_id: 0,
                    signature: signers[0]
                        .sign_qc_vote(1, &ctx, 0, 42, 0, &transcript, &comm_root)
                        .expect("vote 0"),
                },
                proof_tokens::QuorumVoteInput {
                    validator_id: 1,
                    signature: signers[1]
                        .sign_qc_vote(1, &ctx, 1, 42, 0, &transcript, &comm_root)
                        .expect("vote 1"),
                },
                proof_tokens::QuorumVoteInput {
                    validator_id: 2,
                    signature: signers[2]
                        .sign_qc_vote(1, &ctx, 2, 42, 0, &transcript, &comm_root)
                        .expect("vote 2"),
                },
            ];
            let audit_qc = proof_tokens::VerifiedQuorumCert::<proof_tokens::PhaseTurnstileAudit>::verify_and_mint(
                ctx, 42, 0, transcript, comm_root, params, &comm_keys, &votes,
            )
            .expect("audit qc");
            let a = turnstile::TurnstileSolvencyAnomaly::from_verified_audit(
                turnstile::ShieldedPoolId(7),
                42,
                delta,
                &receipt,
                &audit_qc,
            )
            .expect("non-zero solvency delta");
            Ok::<_, spdz::SpdzKernelError>((a, receipt))
        })
        .expect("anomaly receipt minted");

    let mut draining = pool
        .freeze_to_draining_entry(&anomaly)
        .expect("freeze to draining entry");
    assert!(pool.is_drain_only());
    assert_eq!(pool.deposit(1), Err(turnstile::TurnstileError::PoolDrainOnly));
    assert_eq!(draining.locked, 90 * supply::VERN_PER_VRNM);
    draining
        .withdraw(90 * supply::VERN_PER_VRNM)
        .expect("drain all locked funds");
    assert_eq!(draining.locked, 0);
    assert_eq!(
        draining.withdraw(1),
        Err(turnstile::TurnstileError::PoolOverdraw)
    );

    vectors.len()
}

fn verify_spdz_mac_vectors(vectors: &[JsonVal]) -> usize {
    assert!(!vectors.is_empty(), "spdz_mac vector set must be non-empty");
    for (idx, v) in vectors.iter().enumerate() {
        let mac_share = v.get("mac_share").as_u128();
        let alpha_i = v.get("alpha_i").as_u128();
        let opened_val = v.get("opened_val").as_u128();
        let exp_residual = v.get("residual").as_u128();
        let gamma = v.get("gamma").as_u128();
        let exp_rlc = v.get("rlc_eval").as_u128();

        let share = spdz::SpdzWireShare::new(
            0,
            1,
            1,
            field::SecretField::ZERO,
            field::SecretField::new(mac_share).expect("canonical mac_share"),
        );
        let alpha_sec = field::SecretField::new(alpha_i).expect("canonical alpha_i");
        let opened_pub = field::PublicField::new(opened_val).expect("canonical opened_val");
        let got_residual = share
            .mac_residual(opened_pub, &alpha_sec)
            .declassify_public()
            .as_u128();
        assert_eq!(
            got_residual, exp_residual,
            "spdz_mac[{}] mac_residual mismatch",
            idx
        );

        let got_rlc = mpc_checks::schwartz_zippel_rlc(&[mac_share, alpha_i, opened_val], gamma)
            .expect("canonical RLC evaluation");
        assert_eq!(got_rlc, exp_rlc, "spdz_mac[{}] rlc_eval mismatch", idx);
    }

    // Verify EpochTaintLatch clean opening vs irreversible abort transitions.
    let latch = spdz::EpochTaintLatch::new(3, 9);
    assert!(!latch.is_tainted());
    let first_sample = &vectors[0];
    let r_pos = first_sample.get("residual").as_u128();
    let r_neg = field::sub_mod(0, r_pos);
    let ok_open = latch.with_exclusive_opening(|tok| {
        let r0 = field::SecretField::new(r_pos).expect("canonical");
        let r1 = field::SecretField::new(r_neg).expect("canonical");
        let receipt = spdz::verify_mac_residuals_with_token(tok, &[r0, r1])?;
        Ok::<_, spdz::SpdzKernelError>((receipt.residual_count(), receipt))
    });
    assert_eq!(ok_open, Ok(2));
    assert!(!latch.is_tainted());

    // Non-zero residual triggers MacCheckFailed and DropBomb permanently taints the latch.
    let bad_open: Result<(), spdz::SpdzOpeningError<spdz::SpdzKernelError>> =
        latch.with_exclusive_opening(|tok| {
            let r0 = field::SecretField::new(1).expect("canonical");
            let receipt = spdz::verify_mac_residuals_with_token(tok, &[r0])?;
            Ok(((), receipt))
        });
    assert_eq!(
        bad_open,
        Err(spdz::SpdzOpeningError::Inner(
            spdz::SpdzKernelError::MacCheckFailed
        ))
    );
    assert!(latch.is_tainted());
    assert!(matches!(
        latch.acquire_share_token(),
        Err(spdz::SpdzKernelError::EpochTainted {
            shard_id: 3,
            epoch_id: 9,
        })
    ));
    let post_taint: Result<(), spdz::SpdzOpeningError<spdz::SpdzKernelError>> =
        latch.with_exclusive_opening(|tok| {
            let receipt = spdz::verify_mac_residuals_with_token(tok, &[field::SecretField::ZERO])?;
            Ok(((), receipt))
        });
    assert_eq!(
        post_taint,
        Err(spdz::SpdzOpeningError::EpochTainted {
            shard_id: 3,
            epoch_id: 9,
        })
    );

    vectors.len()
}

fn verify_bft_bgw_vectors(vectors: &[JsonVal]) -> usize {
    assert!(!vectors.is_empty(), "bft_bgw vector set must be non-empty");
    // Boundary check below minimum committee size.
    for n in 0..bft_sm::MIN_BFT_COMMITTEE_SIZE {
        assert_eq!(
            bft_sm::compute_bft_params(n),
            Err(bft_sm::BftSmError::InvalidCommitteeSize)
        );
    }

    for (idx, v) in vectors.iter().enumerate() {
        let committee_size = v.get("committee_size").as_usize();
        let bp = v.get("bft_params");
        let eval_x = v.get("eval_x").as_u64();
        let poly_y = v.get("poly_y").as_u128();
        let pss_refreshed_y = v.get("pss_refreshed_y").as_u128();

        assert!(field::is_canonical(poly_y), "bft_bgw[{}] non-canonical poly_y", idx);
        assert!(
            field::is_canonical(pss_refreshed_y),
            "bft_bgw[{}] non-canonical pss_refreshed_y",
            idx
        );

        let rust_params = bft_sm::compute_bft_params(committee_size);
        if bp.is_null() {
            assert!(
                rust_params.is_err(),
                "bft_bgw[{}] expected Err for N={}",
                idx,
                committee_size
            );
        } else {
            let p = rust_params.unwrap_or_else(|e| {
                panic!("bft_bgw[{}] unexpected Err {:?} for N={}", idx, e, committee_size)
            });
            assert_eq!(p.committee_size, bp.get("n").as_usize());
            assert_eq!(p.max_faults, bp.get("f").as_usize());
            assert_eq!(p.threshold, bp.get("t").as_usize());
            assert_eq!(p.is_valid(), bp.get("valid").as_bool());
            assert_eq!(
                bft_sm::quorums_intersect_honestly(p, p.threshold, p.threshold),
                bp.get("intersect_tt").as_bool()
            );

            // Spot-check LockState monotonic transitions on representative committee sizes.
            if idx < 32 {
                let mut ls = bft_sm::LockState::genesis();
                let tag_a = [0xAAu8; 16];
                let tag_b = [0xBBu8; 16];
                assert_eq!(
                    ls.try_lock(1, 2, tag_a, p.threshold - 1, p),
                    Err(bft_sm::BftSmError::QuorumNotMet)
                );
                ls.try_lock(1, 2, tag_a, p.threshold, p)
                    .expect("valid prepare QC lock");
                assert_eq!(
                    ls.try_lock(1, 1, tag_b, p.threshold, p),
                    Err(bft_sm::BftSmError::ViewRegression)
                );
                assert_eq!(
                    ls.try_lock(1, 2, tag_b, p.threshold, p),
                    Err(bft_sm::BftSmError::ConflictingLockAtSameView)
                );
                assert_eq!(
                    ls.try_commit(1, 2, tag_b, p.threshold, p),
                    Err(bft_sm::BftSmError::LockTagMismatch)
                );
                ls.try_commit(1, 2, tag_a, p.threshold, p)
                    .expect("valid commit QC");
                assert_eq!(ls.committed_height, 1);
                assert!(!ls.has_lock);
            }
        }

        // Verify Shamir degree-1 PSS refresh arithmetic against Lean's `(eval_x, poly_y, pss_refreshed_y)`.
        // In Lean: `pss_refreshed_y = (poly_y + eval_x * z1) mod P`.
        // Reconstruct `z1 = (pss_refreshed_y - poly_y) * inv(eval_x)` and verify Rust Shamir PSS matches!
        assert!(eval_x >= 1, "bft_bgw[{}] eval_x must be >= 1", idx);
        let inv_x = field::inv_mod(eval_x as u128).expect("non-zero eval_x");
        let z1 = field::mul_mod(field::sub_mod(pss_refreshed_y, poly_y), inv_x);
        if z1 != 0 {
            let x_other = if eval_x == 1 { 2u64 } else { 1u64 };
            // Choose c0 = 7, solve c1 so eval([c0, c1], eval_x) == poly_y.
            let c0 = 7u128;
            let c1 = field::mul_mod(field::sub_mod(poly_y, c0), inv_x);
            let y_eval = shamir::eval_poly(&[c0, c1], eval_x as u128).expect("eval_poly");
            assert_eq!(y_eval, poly_y, "bft_bgw[{}] shamir eval_poly mismatch", idx);
            let y_other = shamir::eval_poly(&[c0, c1], x_other as u128).expect("eval_poly other");
            let shares = [
                shamir::Share::new(eval_x, y_eval).expect("share 1"),
                shamir::Share::new(x_other, y_other).expect("share 2"),
            ];
            let mut refreshed = [shamir::Share { x: 1, y: 0 }; 2];
            shamir::pss_refresh_zero_poly_with_threshold(&shares, &[z1], 2, &mut refreshed)
                .expect("pss refresh");
            assert_eq!(
                refreshed[0].y, pss_refreshed_y,
                "bft_bgw[{}] shamir pss_refresh mismatch",
                idx
            );
            assert_eq!(
                shamir::reconstruct_at_zero(&refreshed, 2).expect("reconstruct"),
                c0,
                "bft_bgw[{}] pss refresh altered secret",
                idx
            );
        }
    }

    vectors.len()
}

fn verify_certified_randomness_vectors(vectors: &[JsonVal]) -> (usize, usize) {
    assert!(
        !vectors.is_empty(),
        "certified_randomness vector set must be non-empty"
    );
    let mut super_tsirelson_count = 0usize;

    for (idx, v) in vectors.iter().enumerate() {
        let n00 = v.get("n00").as_u64();
        let w00 = v.get("w00").as_u64();
        let n01 = v.get("n01").as_u64();
        let w01 = v.get("w01").as_u64();
        let n10 = v.get("n10").as_u64();
        let w10 = v.get("w10").as_u64();
        let n11 = v.get("n11").as_u64();
        let w11 = v.get("w11").as_u64();
        let margin_num = v.get("margin_num").as_u128();
        let margin_den = v.get("margin_den").as_u128();
        let exp_excess = v.get("certified_excess").as_u128();
        let exp_millibits = v.get("certified_millibits").as_u64() as u32;
        let combined_sources = v.get("combined_sources").as_u128();
        let inner_product = v.get("inner_product").as_u128();

        assert!(field::is_canonical(combined_sources));
        assert!(field::is_canonical(inner_product));

        // Convert Lean CHSH win counts (`a xor b = x and y`) into Rust `equal_outcomes` counts:
        // for (0,0),(0,1),(1,0) a win is equal outcomes; for (1,1) a win is unequal outcomes.
        let transcript = randomness::ChshTranscript {
            s00: randomness::ChshSettingCounts {
                trials: n00,
                equal_outcomes: w00,
            },
            s01: randomness::ChshSettingCounts {
                trials: n01,
                equal_outcomes: w01,
            },
            s10: randomness::ChshSettingCounts {
                trials: n10,
                equal_outcomes: w10,
            },
            s11: randomness::ChshSettingCounts {
                trials: n11,
                equal_outcomes: n11 - w11,
            },
        };

        let threshold_num = 2u128 * margin_den + margin_num;
        let rust_res = randomness::verify_chsh_rational(&transcript, threshold_num, margin_den);

        // Compute exact common denominator D = n00 * n01 * n10 * n11 and win sum W_num
        // to detect vectors exceeding the physical Tsirelson ceiling S^2 > 8.
        let d00 = n00 as u128;
        let d01 = n01 as u128;
        let d10 = n10 as u128;
        let d11 = n11 as u128;
        let denom = d00 * d01 * d10 * d11;
        let win_sum_num = (w00 as u128) * (d01 * d10 * d11)
            + (w01 as u128) * (d00 * d10 * d11)
            + (w10 as u128) * (d00 * d01 * d11)
            + (w11 as u128) * (d00 * d01 * d10);
        // S = (2 * W_num - 4 * D) / D. Check Tsirelson bound: (2*W_num - 4*D)^2 <= 8 * D^2.
        let s_signed_num = (2i128 * (win_sum_num as i128)) - (4i128 * (denom as i128));
        let s_abs = s_signed_num.unsigned_abs();
        let exceeds_tsirelson = s_abs * s_abs > 8 * denom * denom;

        if exceeds_tsirelson {
            // MED-01: BOTH Lean `verifyChshRational` AND Rust `verify_chsh_rational` enforce
            // the physical Tsirelson ceiling `S^2 <= 8` in exact lockstep!
            assert_eq!(
                rust_res,
                Err(randomness::RandomnessError::ChshExceedsTsirelsonBound),
                "certified_randomness[{}] expected Tsirelson rejection in Rust",
                idx
            );
            assert_eq!(
                exp_excess, 0,
                "certified_randomness[{}] super-Tsirelson vector must return 0 in Lean",
                idx
            );
            super_tsirelson_count += 1;
        } else if exp_excess == 0 {
            assert_eq!(
                rust_res,
                Err(randomness::RandomnessError::ChshViolationBelowThreshold),
                "certified_randomness[{}] classical/sub-margin vector must fail in Rust",
                idx
            );
        } else {
            let receipt = rust_res.unwrap_or_else(|e| {
                panic!(
                    "certified_randomness[{}] expected Ok receipt, got {:?}",
                    idx, e
                )
            });
            // Exact rational identity:
            // ((s_abs_num - 2 * s_den) * margin_den - margin_num * s_den) * D == exp_excess * s_den
            let lhs = ((receipt.s_abs_num - 2 * receipt.s_den) * margin_den
                - margin_num * receipt.s_den)
                * denom;
            let rhs = exp_excess * receipt.s_den;
            assert_eq!(
                lhs, rhs,
                "certified_randomness[{}] rational excess mismatch between Lean and Rust",
                idx
            );
            assert_eq!(receipt.total_trials, n00 + n01 + n10 + n11);
            assert_eq!(
                receipt.certified_millibits_per_trial, exp_millibits,
                "certified_randomness[{}] millibits mismatch between Lean and Rust (MED-01 slope 360)",
                idx
            );
            assert!(receipt.certified_millibits_per_trial <= 298);
        }
    }

    // Verify 1-of-M uniform-survival mixer and bilinear-Toeplitz extractor match field arithmetic.
    let s0 = [field::SecretField::new(1).expect("c")];
    let s1 = [field::SecretField::new(2).expect("c")];
    let s2 = [field::SecretField::new(3).expect("c")];
    let mut mixed = [field::SecretField::ZERO];
    randomness::mix_1_of_m_sources(&[&s0, &s1, &s2], &mut mixed).expect("mix_1_of_m");
    assert_eq!(
        mixed[0].declassify_public().as_u128(),
        vectors[0].get("combined_sources").as_u128()
    );

    let x = [
        field::SecretField::new(1).expect("c"),
        field::SecretField::new(2).expect("c"),
    ];
    let y = [
        field::SecretField::new(2).expect("c"),
        field::SecretField::new(3).expect("c"),
    ];
    let mut ext = [field::SecretField::ZERO];
    randomness::extract_bilinear_toeplitz(&x, &y, &[], &mut ext).expect("toeplitz");
    assert_eq!(
        ext[0].declassify_public().as_u128(),
        vectors[0].get("inner_product").as_u128()
    );

    (vectors.len(), super_tsirelson_count)
}

fn verify_commit_gate_ots_vectors(vectors: &[JsonVal]) -> usize {
    assert!(
        !vectors.is_empty(),
        "commit_gate_ots vector set must be non-empty"
    );

    let mut saw_leaf_0_fresh = false;
    let mut saw_leaf_64_fresh = false;
    let mut saw_0_to_63 = false;
    let mut saw_0_to_64 = false;
    let mut saw_u64_max = false;
    let mut saw_replay = false;

    for (idx, v) in vectors.iter().enumerate() {
        let init_hwm = v.get("hwm").as_u64();
        let init_window = v.get("window").as_u64();
        let leaf_u128 = v.get("leaf").as_u128();
        let next = v.get("next");

        if init_window == 0 && leaf_u128 == 0 {
            saw_leaf_0_fresh = true;
        }
        if init_window == 0 && leaf_u128 == 64 {
            saw_leaf_64_fresh = true;
        }
        if init_hwm == 0 && init_window == 1 && leaf_u128 == 63 {
            saw_0_to_63 = true;
        }
        if init_hwm == 0 && init_window == 1 && leaf_u128 == 64 {
            saw_0_to_64 = true;
        }
        if leaf_u128 == u64::MAX as u128 {
            saw_u64_max = true;
        }

        if leaf_u128 > u64::MAX as u128 {
            assert!(
                next.is_null(),
                "commit_gate_ots[{}] leaf > u64::MAX must be rejected by Lean",
                idx
            );
            continue;
        }
        let leaf = leaf_u128 as u64;
        let mut hwm = init_hwm;
        let mut window = init_window;
        let rust_res = check_and_mark_ots_leaf(&mut hwm, &mut window, leaf);

        if next.is_null() {
            assert!(
                rust_res.is_err(),
                "commit_gate_ots[{}] Lean rejected (hwm={}, win={}, leaf={}) but Rust accepted -> ({}, {})",
                idx,
                init_hwm,
                init_window,
                leaf,
                hwm,
                window
            );
            assert_eq!(
                (hwm, window),
                (init_hwm, init_window),
                "commit_gate_ots[{}] rejected call must not mutate state",
                idx
            );
            if init_window != 0 && leaf <= init_hwm {
                saw_replay = true;
            }
        } else {
            assert!(
                rust_res.is_ok(),
                "commit_gate_ots[{}] Lean accepted (hwm={}, win={}, leaf={}) but Rust rejected: {:?}",
                idx,
                init_hwm,
                init_window,
                leaf,
                rust_res
            );
            let exp_hwm = next.get("hwm").as_u64();
            let exp_window = next.get("window").as_u64();
            assert_eq!(
                (hwm, window),
                (exp_hwm, exp_window),
                "commit_gate_ots[{}] state mismatch after leaf={}",
                idx,
                leaf
            );
        }
    }

    assert!(saw_leaf_0_fresh, "missing boundary vector: fresh leaf = 0");
    assert!(saw_leaf_64_fresh, "missing boundary vector: fresh leaf = 64");
    assert!(saw_0_to_63, "missing boundary vector: 0 -> 63");
    assert!(saw_0_to_64, "missing boundary vector: 0 -> 64");
    assert!(saw_u64_max, "missing boundary vector: u64::MAX");
    assert!(saw_replay, "missing boundary vector: replay rejection");

    vectors.len()
}

fn verify_commit_gate_wave_freeze_vectors(vectors: &[JsonVal]) -> usize {
    use domains::{DomainTag, ReplayContext};
    use proof_tokens::{
        BootQuorumMode, BootStatusAck, CanonicalAuthPayload, PhaseHeaderFinality, PhasePrepare,
        PhaseShieldWithdraw, PqSignerKey, QuorumVoteInput, VerifiedAuth, VerifiedQuorumCert,
        compute_committee_root, verify_boot_ack_quorum,
    };

    assert!(!vectors.is_empty(), "commit_gate_wave_freeze vectors must be non-empty");

    let mut signers = [
        PqSignerKey::from_seed([0x11u8; 32], 4).unwrap(),
        PqSignerKey::from_seed([0x22u8; 32], 4).unwrap(),
        PqSignerKey::from_seed([0x33u8; 32], 4).unwrap(),
        PqSignerKey::from_seed([0x44u8; 32], 4).unwrap(),
    ];
    signers.sort_by_key(PqSignerKey::public_key);
    let pubkeys = [
        signers[0].public_key(),
        signers[1].public_key(),
        signers[2].public_key(),
        signers[3].public_key(),
    ];
    let comm_root = compute_committee_root(&pubkeys);
    let params = bft_sm::compute_bft_params(4).unwrap();
    let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
    let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();

    let sign_qc = |ep: u64, h: u64, v: u64, digest: [u8; 32], leaf: u64| {
        let ctx = ReplayContext::new(1, 0, ep, 0, DomainTag::BftHeaderFinality);
        let votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: signers[0]
                    .sign_qc_vote(leaf, &ctx, 0, h, v, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: signers[1]
                    .sign_qc_vote(leaf, &ctx, 1, h, v, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: signers[2]
                    .sign_qc_vote(leaf, &ctx, 2, h, v, &digest, &comm_root)
                    .unwrap(),
            },
        ];
        VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
            ctx, h, v, digest, comm_root, params, &pubkeys, &votes,
        )
        .unwrap()
    };

    let mk_temp_dir = |tag: &str| {
        let p = env::temp_dir().join(format!(
            "vernam_lean_conf_{}_{}_{}",
            std::process::id(),
            tag,
            TEMP_COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).unwrap();
        p
    };

    let mut verified = 0usize;
    for vec in vectors {
        let case = vec.get("case").as_str();
        match case {
            "accepted_valid" => {
                assert_eq!(vec.get("decision").as_str(), "accepted");
                assert!(!vec.get("step_freezes").as_bool());
                let dir = mk_temp_dir("accepted");
                let mut dk = DurableKernel::open_or_genesis(
                    &dir,
                    1,
                    comm_root,
                    [0x5Au8; 32],
                    [0u8; 32],
                    &[(alice.signer_addr(), 100_000), (bob.signer_addr(), 50_000)],
                )
                .unwrap();
                let mut p = WaveProposal {
                    proposed_header_hash: [0u8; 32],
                    claimed_header_bytes: None,
                    new_height: 1,
                    new_view: 0,
                    slash_actions: &[],
                    unbond_txs: &[],
                    bond_txs: &[],
                    mint_epoch: None,
                    express_txs: &[],
                    create_and_fund_txs: &[],
                    fee_recipient: AccountId(0),
                    open_pools: &[],
                    shield_deposits: &[],
                    shield_withdrawals: &[],
                    spdz_solvency_anomalies: &[],
                    spdz_f1_rotations: &[],
                    pop_submission: None,
                    circuit_ops: None,
                    commit_checkpoint_mst: true,
                    epoch_barrier: None,
                };
                let cand = dk.preview_candidate_header(&p).unwrap();
                p.proposed_header_hash = cand.compute_header_hash();
                p.claimed_header_bytes = Some(cand.to_canonical_bytes());
                let qc = sign_qc(0, 1, 0, p.proposed_header_hash, 0);
                let hdr = dk.commit_wave(&p, &qc).unwrap();
                assert_eq!(hdr.height(), 1);
                assert_eq!(hdr.freeze_state(), SafetyFreezeState::Active);
                drop(dk);
                let _ = fs::remove_dir_all(&dir);
            }
            "krn01_swap_auth_context" => {
                assert_eq!(vec.get("decision").as_str(), "reject_unbound");
                assert!(!vec.get("step_freezes").as_bool());
                let dir = mk_temp_dir("krn01_swap");
                let mut dk = DurableKernel::open_or_genesis(
                    &dir,
                    1,
                    comm_root,
                    [0x5Bu8; 32],
                    [0u8; 32],
                    &[(alice.signer_addr(), 100_000), (bob.signer_addr(), 50_000)],
                )
                .unwrap();
                let tx = ExpressTx {
                    sender_id: AccountId(0),
                    recipient_id: AccountId(1),
                    amount: 500,
                    fee: 10,
                    ots_leaf: 0,
                };
                let good_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth);
                let good_sig = alice.sign_auth(0, &good_ctx, &tx.canonical_payload_digest()).unwrap();
                let good_auth = VerifiedAuth::verify_and_mint(
                    tx,
                    good_ctx,
                    DomainTag::ExpressTxAuth,
                    alice.signer_addr(),
                    &alice.public_key(),
                    0,
                    &good_sig,
                )
                .unwrap();
                let good_slice = [good_auth];
                let mut p_honest = WaveProposal {
                    proposed_header_hash: [0u8; 32],
                    claimed_header_bytes: None,
                    new_height: 1,
                    new_view: 0,
                    slash_actions: &[],
                    unbond_txs: &[],
                    bond_txs: &[],
                    mint_epoch: None,
                    express_txs: &good_slice,
                    create_and_fund_txs: &[],
                    fee_recipient: AccountId(0),
                    open_pools: &[],
                    shield_deposits: &[],
                    shield_withdrawals: &[],
                    spdz_solvency_anomalies: &[],
                    spdz_f1_rotations: &[],
                    pop_submission: None,
                    circuit_ops: None,
                    commit_checkpoint_mst: true,
                    epoch_barrier: None,
                };
                let cand = dk.preview_candidate_header(&p_honest).unwrap();
                let cand_hash = cand.compute_header_hash();
                let cand_bytes = cand.to_canonical_bytes();
                let qc = sign_qc(0, 1, 0, cand_hash, 1);

                let bad_ctx = ReplayContext::new(1, 0, 999, 0, DomainTag::ExpressTxAuth);
                let bad_sig = alice.sign_auth(0, &bad_ctx, &tx.canonical_payload_digest()).unwrap();
                let bad_auth = VerifiedAuth::verify_and_mint(
                    tx,
                    bad_ctx,
                    DomainTag::ExpressTxAuth,
                    alice.signer_addr(),
                    &alice.public_key(),
                    0,
                    &bad_sig,
                )
                .unwrap();
                let bad_slice = [bad_auth];
                p_honest.express_txs = &bad_slice;
                p_honest.proposed_header_hash = cand_hash;
                p_honest.claimed_header_bytes = Some(cand_bytes);
                assert!(matches!(dk.commit_wave(&p_honest, &qc), Err(PersistError::UnboundPayload)));
                assert_eq!(dk.header().freeze_state(), SafetyFreezeState::Active);
                drop(dk);
                let _ = fs::remove_dir_all(&dir);
            }
            "krn01_swap_withdraw_qc_committee" => {
                assert_eq!(vec.get("decision").as_str(), "reject_unbound");
                assert!(!vec.get("step_freezes").as_bool());
                // F-06: Exercise actual Rust DurableKernel transition with swapped withdraw QC committee!
                let dir = mk_temp_dir("krn01_swap_wqc");
                let mut dk = DurableKernel::open_or_genesis(
                    &dir,
                    1,
                    comm_root,
                    [0x61u8; 32],
                    [0u8; 32],
                    &[(alice.signer_addr(), 100_000), (bob.signer_addr(), 50_000)],
                )
                .unwrap();

                // Wave 1: open shielded pool 1 and deposit 5_000 from Alice.
                let dep_tx = ShieldDepositTx {
                    pool_id: turnstile::ShieldedPoolId(1),
                    sender_id: AccountId(0),
                    amount: 5_000,
                    ots_leaf: 0,
                };
                let dep_ctx = ReplayContext::new(1, 0, 0, 1, DomainTag::ShieldDepositAuth);
                let dep_sig = alice
                    .sign_auth(0, &dep_ctx, &dep_tx.canonical_payload_digest())
                    .unwrap();
                let dep_auth = VerifiedAuth::verify_and_mint(
                    dep_tx,
                    dep_ctx,
                    DomainTag::ShieldDepositAuth,
                    alice.signer_addr(),
                    &alice.public_key(),
                    0,
                    &dep_sig,
                )
                .unwrap();
                let dep_slice = [dep_auth];
                let mut p1 = WaveProposal {
                    proposed_header_hash: [0u8; 32],
                    claimed_header_bytes: None,
                    new_height: 1,
                    new_view: 0,
                    slash_actions: &[],
                    unbond_txs: &[],
                    bond_txs: &[],
                    mint_epoch: None,
                    express_txs: &[],
                    create_and_fund_txs: &[],
                    fee_recipient: AccountId(0),
                    open_pools: &[50_000],
                    shield_deposits: &dep_slice,
                    shield_withdrawals: &[],
                    spdz_solvency_anomalies: &[],
                    spdz_f1_rotations: &[],
                    pop_submission: None,
                    circuit_ops: None,
                    commit_checkpoint_mst: true,
                    epoch_barrier: None,
                };
                let cand1 = dk.preview_candidate_header(&p1).unwrap();
                p1.proposed_header_hash = cand1.compute_header_hash();
                p1.claimed_header_bytes = Some(cand1.to_canonical_bytes());
                let qc1 = sign_qc(0, 1, 0, p1.proposed_header_hash, 9);
                dk.commit_wave(&p1, &qc1).unwrap();

                // Wave 2: build an honest withdraw signed by real committee `comm_root`, preview & sign QC.
                let w_tx = ShieldWithdrawTx {
                    pool_id: turnstile::ShieldedPoolId(1),
                    recipient_id: AccountId(1),
                    amount: 1_000,
                    ots_leaf: 0,
                    withdraw_nullifier: [0x99u8; 32],
                };
                let w_digest = w_tx.canonical_payload_digest();
                let w_ctx = ReplayContext::new(1, 0, 0, 1, DomainTag::ShieldWithdrawAuth);
                let w_user_sig = bob.sign_auth(0, &w_ctx, &w_digest).unwrap();
                let w_auth = VerifiedAuth::verify_and_mint(
                    w_tx,
                    w_ctx,
                    DomainTag::ShieldWithdrawAuth,
                    bob.signer_addr(),
                    &bob.public_key(),
                    0,
                    &w_user_sig,
                )
                .unwrap();
                let w_votes_good = [
                    QuorumVoteInput {
                        validator_id: 0,
                        signature: signers[0]
                            .sign_qc_vote(10, &w_ctx, 0, 2, 0, &w_digest, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 1,
                        signature: signers[1]
                            .sign_qc_vote(10, &w_ctx, 1, 2, 0, &w_digest, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 2,
                        signature: signers[2]
                            .sign_qc_vote(10, &w_ctx, 2, 2, 0, &w_digest, &comm_root)
                            .unwrap(),
                    },
                ];
                let w_qc_good = VerifiedQuorumCert::<PhaseShieldWithdraw>::verify_and_mint(
                    w_ctx, 2, 0, w_digest, comm_root, params, &pubkeys, &w_votes_good,
                )
                .unwrap();
                let good_withdraw = [AuthenticatedShieldWithdraw {
                    auth: w_auth.clone(),
                    withdraw_qc: w_qc_good,
                }];
                let mut p2 = WaveProposal {
                    proposed_header_hash: [0u8; 32],
                    claimed_header_bytes: None,
                    new_height: 2,
                    new_view: 0,
                    slash_actions: &[],
                    unbond_txs: &[],
                    bond_txs: &[],
                    mint_epoch: None,
                    express_txs: &[],
                    create_and_fund_txs: &[],
                    fee_recipient: AccountId(0),
                    open_pools: &[],
                    shield_deposits: &[],
                    shield_withdrawals: &good_withdraw,
                    spdz_solvency_anomalies: &[],
                    spdz_f1_rotations: &[],
                    pop_submission: None,
                    circuit_ops: None,
                    commit_checkpoint_mst: true,
                    epoch_barrier: None,
                };
                let cand2 = dk.preview_candidate_header(&p2).unwrap();
                let cand2_hash = cand2.compute_header_hash();
                let cand2_bytes = cand2.to_canonical_bytes();
                let qc2 = sign_qc(0, 2, 0, cand2_hash, 11);

                // Swap withdraw_qc to a different committee root (`alt_comm_root != comm_root`).
                let mut alt_signers = [
                    PqSignerKey::from_seed([0x71u8; 32], 4).unwrap(),
                    PqSignerKey::from_seed([0x72u8; 32], 4).unwrap(),
                    PqSignerKey::from_seed([0x73u8; 32], 4).unwrap(),
                    PqSignerKey::from_seed([0x74u8; 32], 4).unwrap(),
                ];
                alt_signers.sort_by_key(PqSignerKey::public_key);
                let alt_pubkeys = [
                    alt_signers[0].public_key(),
                    alt_signers[1].public_key(),
                    alt_signers[2].public_key(),
                    alt_signers[3].public_key(),
                ];
                let alt_comm_root = compute_committee_root(&alt_pubkeys);
                assert_ne!(alt_comm_root, comm_root);
                let w_votes_alt = [
                    QuorumVoteInput {
                        validator_id: 0,
                        signature: alt_signers[0]
                            .sign_qc_vote(0, &w_ctx, 0, 2, 0, &w_digest, &alt_comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 1,
                        signature: alt_signers[1]
                            .sign_qc_vote(0, &w_ctx, 1, 2, 0, &w_digest, &alt_comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 2,
                        signature: alt_signers[2]
                            .sign_qc_vote(0, &w_ctx, 2, 2, 0, &w_digest, &alt_comm_root)
                            .unwrap(),
                    },
                ];
                let w_qc_alt = VerifiedQuorumCert::<PhaseShieldWithdraw>::verify_and_mint(
                    w_ctx, 2, 0, w_digest, alt_comm_root, params, &alt_pubkeys, &w_votes_alt,
                )
                .unwrap();
                let bad_withdraw = [AuthenticatedShieldWithdraw {
                    auth: w_auth,
                    withdraw_qc: w_qc_alt,
                }];
                p2.shield_withdrawals = &bad_withdraw;
                p2.proposed_header_hash = cand2_hash;
                p2.claimed_header_bytes = Some(cand2_bytes);
                assert!(matches!(
                    dk.commit_wave(&p2, &qc2),
                    Err(PersistError::UnboundPayload)
                ));
                assert_eq!(dk.header().freeze_state(), SafetyFreezeState::Active);
                drop(dk);
                let _ = fs::remove_dir_all(&dir);
            }
            "stale_height_never_freezes" => {
                assert_eq!(vec.get("decision").as_str(), "reject_stale_height");
                assert!(!vec.get("step_freezes").as_bool());
                let dir = mk_temp_dir("stale_h");
                let mut dk = DurableKernel::open_or_genesis(
                    &dir,
                    1,
                    comm_root,
                    [0x5Cu8; 32],
                    [0u8; 32],
                    &[(alice.signer_addr(), 100_000)],
                )
                .unwrap();
                let mut p = WaveProposal {
                    proposed_header_hash: [0x22u8; 32],
                    claimed_header_bytes: None,
                    new_height: 2,
                    new_view: 0,
                    slash_actions: &[],
                    unbond_txs: &[],
                    bond_txs: &[],
                    mint_epoch: None,
                    express_txs: &[],
                    create_and_fund_txs: &[],
                    fee_recipient: AccountId(0),
                    open_pools: &[],
                    shield_deposits: &[],
                    shield_withdrawals: &[],
                    spdz_solvency_anomalies: &[],
                    spdz_f1_rotations: &[],
                    pop_submission: None,
                    circuit_ops: None,
                    commit_checkpoint_mst: true,
                    epoch_barrier: None,
                };
                let qc = sign_qc(0, 2, 0, p.proposed_header_hash, 2);
                p.claimed_header_bytes = None;
                assert!(matches!(
                    dk.commit_wave(&p, &qc),
                    Err(PersistError::StaleOrOutOfOrderHeight)
                ));
                assert_eq!(dk.header().freeze_state(), SafetyFreezeState::Active);
                drop(dk);
                let _ = fs::remove_dir_all(&dir);
            }
            "stale_view_never_freezes" => {
                assert_eq!(vec.get("decision").as_str(), "reject_stale_view");
                assert!(!vec.get("step_freezes").as_bool());
                // F-06: Exercise actual Rust DurableKernel stale-view rejection without freezing!
                let dir = mk_temp_dir("stale_v");
                let mut dk = DurableKernel::open_or_genesis(
                    &dir,
                    1,
                    comm_root,
                    [0x62u8; 32],
                    [0u8; 32],
                    &[(alice.signer_addr(), 100_000)],
                )
                .unwrap();

                // Lock DurableKernel at (height = 1, view = 5) via verified Prepare QC.
                let prep_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BftVotePrepare);
                let prep_digest = [0xABu8; 32];
                let prep_votes = [
                    QuorumVoteInput {
                        validator_id: 0,
                        signature: signers[0]
                            .sign_qc_vote(12, &prep_ctx, 0, 1, 5, &prep_digest, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 1,
                        signature: signers[1]
                            .sign_qc_vote(12, &prep_ctx, 1, 1, 5, &prep_digest, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 2,
                        signature: signers[2]
                            .sign_qc_vote(12, &prep_ctx, 2, 1, 5, &prep_digest, &comm_root)
                            .unwrap(),
                    },
                ];
                let prep_qc = VerifiedQuorumCert::<PhasePrepare>::verify_and_mint(
                    prep_ctx, 1, 5, prep_digest, comm_root, params, &pubkeys, &prep_votes,
                )
                .unwrap();
                dk.record_prepare_qc(&prep_qc).unwrap();

                // Present a stale view=0 proposal + quorum-bound invalid op: MUST return StaleView and NEVER freeze!
                let mut p = WaveProposal {
                    proposed_header_hash: [0u8; 32],
                    claimed_header_bytes: None,
                    new_height: 1,
                    new_view: 0,
                    slash_actions: &[],
                    unbond_txs: &[],
                    bond_txs: &[],
                    mint_epoch: None,
                    express_txs: &[],
                    create_and_fund_txs: &[],
                    fee_recipient: AccountId(0),
                    open_pools: &[],
                    shield_deposits: &[],
                    shield_withdrawals: &[],
                    spdz_solvency_anomalies: &[],
                    spdz_f1_rotations: &[],
                    pop_submission: Some((7, 7, [0x42u8; 32])),
                    circuit_ops: None,
                    commit_checkpoint_mst: true,
                    epoch_barrier: None,
                };
                let mut raw: [u8; KERNEL_HEADER_BYTES] = dk.header().to_canonical_bytes();
                raw[10..18].copy_from_slice(&1u64.to_le_bytes());
                raw[26..34].copy_from_slice(&0u64.to_le_bytes());
                raw[34..42].copy_from_slice(&1u64.to_le_bytes());
                raw[191..223].copy_from_slice(&compute_wave_ops_root(&p));
                raw[319..351].copy_from_slice(&dk.header().compute_header_hash());
                let digest = compute_header_hash_from_bytes(&raw);
                p.proposed_header_hash = digest;
                p.claimed_header_bytes = Some(raw);
                let qc = sign_qc(0, 1, 0, digest, 13);
                assert!(matches!(
                    dk.commit_wave(&p, &qc),
                    Err(PersistError::StaleView)
                ));
                assert_eq!(dk.header().freeze_state(), SafetyFreezeState::Active);
                drop(dk);
                let _ = fs::remove_dir_all(&dir);
            }
            "quorum_bound_invalid_freezes" => {
                assert_eq!(vec.get("decision").as_str(), "freeze_byzantine_quorum");
                assert!(vec.get("step_freezes").as_bool());
                let dir = mk_temp_dir("freeze_bound");
                let mut dk = DurableKernel::open_or_genesis(
                    &dir,
                    1,
                    comm_root,
                    [0x5Du8; 32],
                    [0u8; 32],
                    &[(alice.signer_addr(), 100_000)],
                )
                .unwrap();
                let mut p = WaveProposal {
                    proposed_header_hash: [0u8; 32],
                    claimed_header_bytes: None,
                    new_height: 1,
                    new_view: 0,
                    slash_actions: &[],
                    unbond_txs: &[],
                    bond_txs: &[],
                    mint_epoch: None,
                    express_txs: &[],
                    create_and_fund_txs: &[],
                    fee_recipient: AccountId(0),
                    open_pools: &[],
                    shield_deposits: &[],
                    shield_withdrawals: &[],
                    spdz_solvency_anomalies: &[],
                    spdz_f1_rotations: &[],
                    pop_submission: Some((7, 7, [0x42u8; 32])),
                    circuit_ops: None,
                    commit_checkpoint_mst: true,
                    epoch_barrier: None,
                };
                let mut raw: [u8; KERNEL_HEADER_BYTES] = dk.header().to_canonical_bytes();
                raw[10..18].copy_from_slice(&1u64.to_le_bytes());
                raw[26..34].copy_from_slice(&0u64.to_le_bytes());
                raw[34..42].copy_from_slice(&1u64.to_le_bytes());
                raw[191..223].copy_from_slice(&compute_wave_ops_root(&p));
                raw[319..351].copy_from_slice(&dk.header().compute_header_hash());
                let bad_digest = compute_header_hash_from_bytes(&raw);
                p.proposed_header_hash = bad_digest;
                p.claimed_header_bytes = Some(raw);
                let qc = sign_qc(0, 1, 0, bad_digest, 3);
                assert!(matches!(
                    dk.commit_wave(&p, &qc),
                    Err(PersistError::QuorumSignedInvalidState { reason_code: 103 })
                ));
                assert!(matches!(
                    dk.header().freeze_state(),
                    SafetyFreezeState::Frozen { .. }
                ));
                drop(dk);
                let _ = fs::remove_dir_all(&dir);
            }
            "krn02_skipped_epoch_mint" => {
                assert!(vec.get("ok").as_bool());
                let expected_r1 = vec.get("epoch1_reward").as_u64();
                let mut s = supply::SupplyLedger::new();
                assert_eq!(s.mint_epoch(1).unwrap(), expected_r1);
                // Also end-to-end through DurableKernel epoch rotation without minting epoch 0:
                let dir = mk_temp_dir("krn02_skip");
                let mut dk = DurableKernel::open_or_genesis(
                    &dir,
                    1,
                    comm_root,
                    [0x5Eu8; 32],
                    [0u8; 32],
                    &[(alice.signer_addr(), 100_000)],
                )
                .unwrap();
                for (h, ep, barrier, mint, leaf) in [
                    (1u64, 0u64, Some(EpochBarrierAction::BeginResharingDrain), None, 4u64),
                    (2u64, 0u64, Some(EpochBarrierAction::FinalizeEpochRotation), None, 5u64),
                    (3u64, 1u64, None, Some((1u64, AccountId(0))), 6u64),
                ] {
                    let mut p = WaveProposal {
                        proposed_header_hash: [0u8; 32],
                        claimed_header_bytes: None,
                        new_height: h,
                        new_view: 0,
                        slash_actions: &[],
                        unbond_txs: &[],
                        bond_txs: &[],
                        mint_epoch: mint,
                        express_txs: &[],
                        create_and_fund_txs: &[],
                        fee_recipient: AccountId(0),
                        open_pools: &[],
                        shield_deposits: &[],
                        shield_withdrawals: &[],
                        spdz_solvency_anomalies: &[],
                        spdz_f1_rotations: &[],
                        pop_submission: None,
                        circuit_ops: None,
                        commit_checkpoint_mst: true,
                        epoch_barrier: barrier,
                    };
                    let cand = dk.preview_candidate_header(&p).unwrap();
                    p.proposed_header_hash = cand.compute_header_hash();
                    p.claimed_header_bytes = Some(cand.to_canonical_bytes());
                    let qc = sign_qc(ep, h, 0, p.proposed_header_hash, leaf);
                    dk.commit_wave(&p, &qc).unwrap();
                }
                assert_eq!(dk.header().supply().last_minted_epoch, Some(1));
                assert_eq!(dk.header().supply().total_minted, 100_000 + expected_r1);
                drop(dk);
                let _ = fs::remove_dir_all(&dir);
            }
            "krn03_boot_quorum_and_ahead" => {
                assert!(vec.get("f1_rejected").as_bool());
                assert!(vec.get("quorum_2f1_accepted").as_bool());
                assert!(vec.get("local_ahead_rejected").as_bool());
                let boot_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BootStatusAck);
                let nonce = [0x77u8; 32];
                let tip_hash = [0x55u8; 32];
                let tip_qc = sign_qc(0, 10, 0, tip_hash, 7);
                let mk_ack = |vid: u64| {
                    let sig = signers[vid as usize]
                        .sign_boot_ack(8, &boot_ctx, vid, &nonce, 10, &tip_hash, &comm_root)
                        .unwrap();
                    BootStatusAck::verify_and_mint_with_tip_qc(
                        vid, boot_ctx, nonce, 10, tip_hash, comm_root, &pubkeys, &sig, tip_qc,
                    )
                    .unwrap()
                };
                let (a0, a1, a2) = (mk_ack(0), mk_ack(1), mk_ack(2));
                assert!(verify_boot_ack_quorum(
                    &[a0, a1],
                    params,
                    BootQuorumMode::ActiveCommitteeCatchUp,
                    1,
                    0,
                    &nonce,
                    &comm_root
                )
                .is_err());
                assert!(verify_boot_ack_quorum(
                    &[a0, a1, a2],
                    params,
                    BootQuorumMode::ActiveCommitteeCatchUp,
                    1,
                    0,
                    &nonce,
                    &comm_root
                )
                .is_ok());
            }
            other => panic!("unknown commit_gate_wave_freeze case: {}", other),
        }
        verified += 1;
    }

    verified
}

fn verify_sovereign_modular_vectors(vectors: &[JsonVal]) -> usize {
    use crypto_suite::{
        CRYPTO_SUITE_PROTOCOL_VERSION, CryptoSuiteId, encode_suite_context_header,
        encode_suite_domain_header, suite_domain_digest, suite_domain_digest_with_context,
    };
    use domains::{DomainTag, ReplayContext};
    use multi_asset_turnstile::{
        AssetPolicyFlags, AssetPolicyRegistry, MultiAssetTurnstileError, SubnetAssetTurnstile,
        TeleportNullifier, TurnstileStatus,
    };

    assert!(
        !vectors.is_empty(),
        "sovereign_modular vectors must be non-empty"
    );

    let parse_u8_vec = |val: &JsonVal| -> Vec<u8> {
        val.as_arr()
            .iter()
            .map(|x| u8::try_from(x.as_u64()).expect("byte out of u8 range"))
            .collect()
    };

    let mut verified = 0usize;
    for vec in vectors {
        let case = vec.get("case").as_str();
        match case {
            "f01_cross_mode_framing" => {
                assert!(vec.get("cross_mode_disjoint").as_bool());
                let ctx = ReplayContext::new(1, 58, 0, 0xCAFE_BABE, DomainTag::BftHeaderFinality);
                let payload_b = [0xAAu8; 32];
                let ctx_bytes = ctx.to_canonical_bytes();
                let mut payload_a = Vec::with_capacity(58);
                payload_a.extend_from_slice(&ctx_bytes[16..]);
                payload_a.extend_from_slice(&(payload_b.len() as u64).to_le_bytes());
                payload_a.extend_from_slice(&payload_b);

                let mut rust_bare_wots = Vec::new();
                rust_bare_wots.extend_from_slice(&encode_suite_domain_header(
                    CRYPTO_SUITE_PROTOCOL_VERSION,
                    CryptoSuiteId::WotsSha3_256,
                    DomainTag::ExpressTxAuth,
                    payload_a.len() as u64,
                ));
                rust_bare_wots.extend_from_slice(&payload_a);
                assert_eq!(rust_bare_wots, parse_u8_vec(vec.get("bare_wots_preimage")));

                let mut rust_ctx_wots = Vec::new();
                rust_ctx_wots.extend_from_slice(&encode_suite_context_header(
                    CRYPTO_SUITE_PROTOCOL_VERSION,
                    CryptoSuiteId::WotsSha3_256,
                    &ctx,
                    payload_b.len() as u64,
                ));
                rust_ctx_wots.extend_from_slice(&payload_b);
                assert_eq!(rust_ctx_wots, parse_u8_vec(vec.get("ctx_wots_preimage")));
                assert_ne!(rust_bare_wots, rust_ctx_wots);
                assert_ne!(
                    suite_domain_digest(
                        CryptoSuiteId::WotsSha3_256,
                        DomainTag::ExpressTxAuth,
                        &payload_a
                    ),
                    suite_domain_digest_with_context(CryptoSuiteId::WotsSha3_256, &ctx, &payload_b)
                );

                let p_small = [1u8, 2, 3, 4];
                let mut rust_bare_hybrid = Vec::new();
                rust_bare_hybrid.extend_from_slice(&encode_suite_domain_header(
                    CRYPTO_SUITE_PROTOCOL_VERSION,
                    CryptoSuiteId::HybridWotsUss,
                    DomainTag::BftHeaderFinality,
                    p_small.len() as u64,
                ));
                rust_bare_hybrid.extend_from_slice(&p_small);
                assert_eq!(
                    rust_bare_hybrid,
                    parse_u8_vec(vec.get("bare_hybrid_preimage"))
                );

                let ctx_small = ReplayContext::new(1, 0, 10, 0, DomainTag::ExpressTxAuth);
                let mut rust_ctx_hybrid = Vec::new();
                rust_ctx_hybrid.extend_from_slice(&encode_suite_context_header(
                    CRYPTO_SUITE_PROTOCOL_VERSION,
                    CryptoSuiteId::HybridWotsUss,
                    &ctx_small,
                    p_small.len() as u64,
                ));
                rust_ctx_hybrid.extend_from_slice(&p_small);
                assert_eq!(rust_ctx_hybrid, parse_u8_vec(vec.get("ctx_hybrid_preimage")));

                assert_eq!(
                    CryptoSuiteId::validate_no_downgrade(
                        CryptoSuiteId::WotsSha3_256,
                        CryptoSuiteId::WotsSha3_256
                    )
                    .is_ok(),
                    vec.get("downgrade_1_1_ok").as_bool()
                );
                assert_eq!(
                    CryptoSuiteId::validate_no_downgrade(
                        CryptoSuiteId::WotsSha3_256,
                        CryptoSuiteId::HybridWotsUss
                    )
                    .is_ok(),
                    vec.get("downgrade_1_2_ok").as_bool()
                );
                assert_eq!(
                    CryptoSuiteId::validate_no_downgrade(
                        CryptoSuiteId::HybridWotsUss,
                        CryptoSuiteId::WotsSha3_256
                    )
                    .is_err(),
                    vec.get("downgrade_2_1_rej").as_bool()
                );
                assert_eq!(
                    CryptoSuiteId::validate_no_downgrade(
                        CryptoSuiteId::HybridWotsUss,
                        CryptoSuiteId::HybridWotsUss
                    )
                    .is_ok(),
                    vec.get("downgrade_2_2_ok").as_bool()
                );
            }
            "f04_asset_policy_flags" => {
                let flags_b = AssetPolicyFlags::from_bits(
                    AssetPolicyFlags::FIXED_CAP
                        | AssetPolicyFlags::ALLOWLIST_ONLY
                        | AssetPolicyFlags::PAUSABLE,
                )
                .unwrap();
                assert_eq!(flags_b.bits() as u64, vec.get("flags_bitmask").as_u64());
                let mut reg = AssetPolicyRegistry::<4>::new();
                let asset = [1u8; 32];
                let acct10 = [10u8; 32];
                let acct20 = [20u8; 32];
                assert_eq!(
                    reg.register(asset, flags_b, 500, 501).is_err(),
                    vec.get("over_cap_rejected").as_bool()
                );
                reg.register(asset, flags_b, 500, 500).unwrap();
                assert_eq!(
                    reg.mint(&asset, 1).is_err(),
                    vec.get("mint_disabled_rejected").as_bool()
                );
                assert_eq!(
                    reg.authorize_transfer(&asset, &acct10, &acct20, 100)
                        .is_err(),
                    vec.get("unlisted_rejected").as_bool()
                );
                reg.allowlist_add(&asset, acct10).unwrap();
                reg.allowlist_add(&asset, acct20).unwrap();
                assert_eq!(
                    reg.authorize_transfer(&asset, &acct10, &acct20, 100)
                        .is_ok(),
                    vec.get("listed_accepted").as_bool()
                );
                reg.set_paused(&asset, true).unwrap();
                assert_eq!(
                    reg.authorize_transfer(&asset, &acct10, &acct20, 100)
                        .is_err(),
                    vec.get("paused_rejected").as_bool()
                );
                reg.set_paused(&asset, false).unwrap();
                assert_eq!(
                    reg.authorize_transfer(&asset, &acct10, &acct20, 100)
                        .is_ok(),
                    vec.get("unpaused_accepted").as_bool()
                );
            }
            "f02_f05_turnstile_pruning_and_drain" => {
                let asset = [1u8; 32];
                let mut t = SubnetAssetTurnstile::<4, 2>::new_with_retention(7, asset, 60, 600);
                let nf = |seq: u64, ts: u64| {
                    TeleportNullifier::derive_timestamped(1, 7, &asset, seq, &[0x11u8; 32], 1, ts)
                };
                let nf_ref = |seq: u64, ts: u64| {
                    TeleportNullifier::derive_refund_timestamped(
                        1,
                        7,
                        &asset,
                        seq,
                        &[0x11u8; 32],
                        1,
                        ts,
                    )
                };
                t.deposit(1_000).unwrap();
                t.initiate_exit(nf(101, 1_000), 1, 1_000).unwrap();
                assert_eq!(
                    t.finalize_exit(nf(101, 1_000), 1_059).is_err(),
                    vec.get("premature_rejected").as_bool()
                );
                t.finalize_exit(nf(101, 1_000), 1_060).unwrap();
                t.initiate_exit(nf(102, 1_000), 1, 1_000).unwrap();
                t.finalize_exit(nf(102, 1_000), 1_060).unwrap();
                assert_eq!(
                    t.deposit(100) == Err(MultiAssetTurnstileError::NullifierTableFull),
                    vec.get("full_deposit_rejected").as_bool()
                );
                assert_eq!(
                    t.initiate_exit(nf(103, 1_100), 10, 1_100)
                        == Err(MultiAssetTurnstileError::NullifierTableFull),
                    vec.get("full_init_rejected").as_bool()
                );
                assert_eq!(
                    t.record_refund_sequenced(0, 100)
                        == Err(MultiAssetTurnstileError::ReplayModeMismatch),
                    vec.get("seq_refund_on_hash_full_rejected").as_bool()
                );
                let pruned = t.prune_expired_nullifiers(1_601);
                assert_eq!(pruned, 2);
                assert_eq!(
                    t.spent_nullifier_count() == 0,
                    vec.get("pruned_empty").as_bool()
                );
                assert_eq!(t.min_accepted_secs(), vec.get("min_accepted_secs").as_u64());
                assert_eq!(
                    t.initiate_exit(nf(101, 1_000), 1, 1_000).is_err(),
                    vec.get("stale_init_rejected").as_bool()
                );
                assert_eq!(
                    t.initiate_exit(nf(101, 1_000), 1, 1_700).is_err(),
                    vec.get("forged_replay_rejected").as_bool()
                );
                assert_eq!(
                    t.record_refund(nf_ref(106, 500), 10, 500).is_err(),
                    vec.get("stale_refund_rejected").as_bool()
                );
                t.freeze_subnet();
                assert_eq!(t.status(), TurnstileStatus::DrainOnly);
                assert_eq!(
                    t.deposit(10) == Err(MultiAssetTurnstileError::SubnetFrozen(7)),
                    vec.get("frozen_deposit_rejected").as_bool()
                );
                assert_eq!(
                    t.initiate_exit(nf(104, 1_700), 10, 1_700)
                        == Err(MultiAssetTurnstileError::SubnetFrozen(7)),
                    vec.get("frozen_init_rejected").as_bool()
                );
                assert_eq!(
                    t.record_refund(nf_ref(105, 1_700), 400, 1_700).is_ok(),
                    vec.get("drain_refund_ok").as_bool()
                );
                assert_eq!(
                    t.record_refund_sequenced(1, 598)
                        == Err(MultiAssetTurnstileError::ReplayModeMismatch),
                    vec.get("drain_seq_on_hash_rejected").as_bool()
                );
                assert_eq!(
                    t.record_refund(nf_ref(107, 1_700), 598, 1_700).is_ok(),
                    vec.get("drain_refund2_ok").as_bool()
                );
                assert_eq!(t.escrowed_balance(), vec.get("final_escrowed").as_u64());
                assert_eq!(t.cum_refunded(), vec.get("final_cum_refunded").as_u64());
                assert_eq!(t.prune_expired_nullifiers(2_301), 2);
                assert_eq!(
                    t.record_refund(nf_ref(108, 2_400), 1, 2_400)
                        == Err(MultiAssetTurnstileError::TurnstileOverdraw),
                    vec.get("drain_overdraw_rejected").as_bool()
                );
                assert!(t.check_invariants());

                let mut ts = SubnetAssetTurnstile::<4, 2>::new_with_retention(7, asset, 60, 600);
                ts.deposit(500).unwrap();
                ts.freeze_subnet();
                assert_eq!(
                    ts.record_refund_sequenced(0, 200).is_ok(),
                    vec.get("unset_drain_seq_ok").as_bool()
                );
                assert_eq!(
                    ts.record_refund(nf_ref(109, 1_700), 100, 1_700)
                        == Err(MultiAssetTurnstileError::ReplayModeMismatch),
                    vec.get("unset_drain_hash_after_seq_rejected").as_bool()
                );
                ts.record_refund_sequenced(1, 300).unwrap();
                assert_eq!(
                    ts.escrowed_balance(),
                    vec.get("unset_drain_final_escrowed").as_u64()
                );
                assert!(ts.check_invariants());
            }
            other => panic!("unknown sovereign_modular case: {}", other),
        }
        verified += 1;
    }

    verified
}

// ============================================================================
// Integration Tests
// ============================================================================

#[test]
fn test_lean_to_rust_conformance_all_7_subsystems() {
    let requested = conformance_count();
    let bundle = generate_lean_conformance_bundle(requested);

    assert_eq!(bundle.get("schema_version").as_u64(), 1);
    assert_eq!(
        bundle.get("lean_toolchain").as_str(),
        "leanprover/lean4:v4.35.0"
    );
    let total_vectors = bundle.get("total_vectors").as_usize();
    assert!(
        total_vectors >= requested,
        "expected >= {} total vectors, got {}",
        requested,
        total_vectors
    );

    let n_field = verify_field127_vectors(bundle.get("field127").as_arr());
    let n_ifma = verify_ifma_vectors(bundle.get("ifma").as_arr());
    let n_supply = verify_supply_and_turnstile_vectors(bundle.get("supply_turnstile").as_arr());
    let n_spdz = verify_spdz_mac_vectors(bundle.get("spdz_mac").as_arr());
    let n_bft = verify_bft_bgw_vectors(bundle.get("bft_bgw").as_arr());
    let (n_rand, super_tsirelson) =
        verify_certified_randomness_vectors(bundle.get("certified_randomness").as_arr());
    let n_ots = verify_commit_gate_ots_vectors(bundle.get("commit_gate_ots").as_arr());
    let n_wave_freeze =
        verify_commit_gate_wave_freeze_vectors(bundle.get("commit_gate_wave_freeze").as_arr());
    let n_sovereign =
        verify_sovereign_modular_vectors(bundle.get("sovereign_modular").as_arr());

    let verified_total = n_field
        + n_ifma
        + n_supply
        + n_spdz
        + n_bft
        + n_rand
        + n_ots
        + n_wave_freeze
        + n_sovereign;
    assert_eq!(verified_total, total_vectors);

    eprintln!(
        "[lean-conformance] VERIFIED {} total vectors (field127={}, ifma={}, supply_turnstile={}, spdz_mac={}, bft_bgw={}, certified_randomness={} [super_tsirelson_rejected_by_rust={}], commit_gate_ots={}, commit_gate_wave_freeze={}, sovereign_modular={})",
        verified_total,
        n_field,
        n_ifma,
        n_supply,
        n_spdz,
        n_bft,
        n_rand,
        super_tsirelson,
        n_ots,
        n_wave_freeze,
        n_sovereign
    );
}

#[test]
fn test_spec_constants_json_parity() {
    let spec_path = manifest_dir().join("formal").join("spec_constants.json");
    let spec = read_spec_constants(&spec_path);
    assert_eq!(spec.get("schema_version").as_u64(), 1);
    assert_eq!(
        spec.get("lean_toolchain").as_str(),
        "leanprover/lean4:v4.35.0"
    );

    // 1. Field constants
    let f = spec.get("field");
    assert_eq!(f.get("PRIME_P_BITS").as_u64(), 127);
    assert_eq!(f.get("PRIME_P").as_u128(), field::PRIME_P);
    assert_eq!(f.get("PRATT_PRIMITIVE_ROOT").as_u64(), 43);
    assert_eq!(f.get("MASK_52").as_u64(), field::ifma_model::MASK_52);
    assert_eq!(f.get("MASK_23").as_u64(), field::ifma_model::MASK_23);

    // 2. Supply constants
    let s = spec.get("supply");
    assert_eq!(s.get("VERN_PER_VRNM").as_u64(), supply::VERN_PER_VRNM);
    assert_eq!(s.get("MAX_SUPPLY").as_u64(), supply::MAX_SUPPLY);
    assert_eq!(
        s.get("INITIAL_EMISSION_REFERENCE").as_u64(),
        supply::INITIAL_EMISSION_REFERENCE
    );
    assert_eq!(
        s.get("EPOCHS_PER_HALVING").as_u64(),
        supply::EPOCHS_PER_HALVING
    );
    assert_eq!(
        s.get("INITIAL_EPOCH_REWARD").as_u64(),
        supply::INITIAL_EPOCH_REWARD
    );
    assert_eq!(
        s.get("TAIL_EMISSION_FLOOR").as_u64(),
        supply::TAIL_EMISSION_FLOOR
    );
    assert_eq!(
        s.get("SMOOTH_DECAY_SHIFT").as_u64(),
        supply::SMOOTH_DECAY_SHIFT as u64
    );
    assert_eq!(s.get("SMOOTH_DECAY_Q60_SCALE").as_u128(), 1u128 << 60);
    assert_eq!(
        s.get("SMOOTH_DECAY_Q60_STEP").as_u128(),
        (1u128 << 60) - ((1u128 << 60) >> supply::SMOOTH_DECAY_SHIFT)
    );
    assert_eq!(
        s.get("SMOOTH_TAIL_REACHED_EPOCH").as_u64(),
        supply::SMOOTH_TAIL_REACHED_EPOCH
    );
    assert_eq!(
        s.get("BPS_DENOMINATOR").as_u64(),
        supply::BPS_DENOMINATOR as u64
    );
    assert_eq!(
        s.get("FEE_BURN_BPS").as_u64(),
        supply::DEFAULT_FEE_BURN_BPS as u64
    );
    assert_eq!(
        s.get("DEFAULT_FEE_BURN_BPS").as_u64(),
        supply::DEFAULT_FEE_BURN_BPS as u64
    );

    // 3. Turnstile constants
    let t = spec.get("turnstile");
    assert_eq!(
        t.get("MAX_ACTIVE_POOLS").as_usize(),
        turnstile::MAX_ACTIVE_POOLS
    );
    assert_eq!(t.get("EPOCH_WITHDRAW_VELOCITY_DIVISOR").as_u64(), 10);

    // 4. OTS constants
    let o = spec.get("ots");
    assert_eq!(o.get("MAX_OTS_JUMP").as_u64(), MAX_OTS_JUMP);
    assert_eq!(o.get("OTS_WINDOW_BITS").as_u64(), 64);

    // 5. BFT / BGW constants
    let b = spec.get("bft_bgw");
    assert_eq!(
        b.get("MIN_BFT_COMMITTEE_SIZE").as_usize(),
        bft_sm::MIN_BFT_COMMITTEE_SIZE
    );
    assert_eq!(b.get("MAX_COMMITTEE").as_usize(), shamir::MAX_COMMITTEE);

    // 6. SPDZ constants
    let sp = spec.get("spdz");
    assert_eq!(
        sp.get("DEFAULT_SPDZ_RANGE_BITS").as_usize(),
        spdz::DEFAULT_SPDZ_RANGE_BITS
    );
    assert_eq!(
        sp.get("MAX_SPDZ_RANGE_BITS").as_usize(),
        spdz::MAX_SPDZ_RANGE_BITS
    );
    assert_eq!(
        sp.get("MAX_SPIN_ITERS").as_u64(),
        spdz::MAX_SPIN_ITERS as u64
    );

    // 7. Circuit constants
    let c = spec.get("circuit");
    assert_eq!(c.get("MAX_CIRCUIT_REGS").as_usize(), circuit::MAX_CIRCUIT_REGS);
    assert_eq!(c.get("MAX_CIRCUIT_OPS").as_usize(), circuit::MAX_CIRCUIT_OPS);
    assert_eq!(c.get("MAX_STATE_KEYS").as_usize(), circuit::MAX_STATE_KEYS);
    assert_eq!(c.get("MAX_RANGE_BITS").as_usize(), circuit::MAX_RANGE_BITS);
    assert_eq!(
        c.get("FEE_PER_TRIPLE_VERN").as_u64(),
        circuit::FEE_PER_TRIPLE_VERN
    );
    assert_eq!(
        c.get("FEE_PER_STATE_WRITE_VERN").as_u64(),
        circuit::FEE_PER_STATE_WRITE_VERN
    );
    assert_eq!(
        c.get("BASE_CIRCUIT_FEE_VERN").as_u64(),
        circuit::BASE_CIRCUIT_FEE_VERN
    );
    assert_eq!(c.get("FEE_PER_OP_VERN").as_u64(), circuit::FEE_PER_OP_VERN);

    // 8. Randomness constants
    let r = spec.get("randomness");
    assert_eq!(r.get("CHSH_CLASSICAL_BOUND").as_u64(), 2);
    assert_eq!(r.get("CHSH_MARGIN_SCALE").as_u64(), 1_000_000);
    assert_eq!(r.get("CHSH_DEFAULT_MARGIN_NUM").as_u64(), 10_000);

    // 9. Reconciled economic constants: unconditionally strict parity with formal/spec_constants.json (MED-01).
    let cg = spec.get("commit_gate");
    assert_eq!(
        turnstile::MIN_EPOCH_WITHDRAW_FLOOR,
        t.get("MIN_EPOCH_WITHDRAW_FLOOR").as_u64(),
        "MIN_EPOCH_WITHDRAW_FLOOR must strictly match formal/spec_constants.json"
    );
    assert_eq!(
        supply::MIN_BASE_FEE_VERN,
        cg.get("MIN_BASE_FEE_VERN").as_u64(),
        "MIN_BASE_FEE_VERN must strictly match formal/spec_constants.json"
    );
    assert_eq!(
        supply::MIN_ACCOUNT_RESERVE_VERN,
        cg.get("ACCOUNT_CREATION_RESERVE_VERN").as_u64(),
        "MIN_ACCOUNT_RESERVE_VERN must strictly match formal/spec_constants.json"
    );

    // 10. SovereignModular v6.0/v6.1 constants (`F-06`)
    let sm = spec.get("sovereign_modular");
    assert_eq!(
        sm.get("CRYPTO_SUITE_PROTOCOL_VERSION").as_u64(),
        crypto_suite::CRYPTO_SUITE_PROTOCOL_VERSION as u64
    );
    assert_eq!(
        sm.get("CRYPTO_SUITE_MODE_BARE").as_u64(),
        crypto_suite::CRYPTO_SUITE_MODE_BARE as u64
    );
    assert_eq!(
        sm.get("CRYPTO_SUITE_MODE_CONTEXT").as_u64(),
        crypto_suite::CRYPTO_SUITE_MODE_CONTEXT as u64
    );
    assert_eq!(
        sm.get("CRYPTO_SUITE_HEADER_BYTES").as_usize(),
        crypto_suite::CRYPTO_SUITE_HEADER_BYTES
    );
    assert_eq!(
        sm.get("CRYPTO_SUITE_CONTEXT_HEADER_BYTES").as_usize(),
        crypto_suite::CRYPTO_SUITE_CONTEXT_HEADER_BYTES
    );
    assert_eq!(
        sm.get("DEFAULT_MAX_PENDING_EXITS").as_usize(),
        multi_asset_turnstile::DEFAULT_MAX_PENDING_EXITS
    );
    assert_eq!(
        sm.get("DEFAULT_MAX_TELEPORT_NULLIFIERS").as_usize(),
        multi_asset_turnstile::DEFAULT_MAX_TELEPORT_NULLIFIERS
    );
    assert_eq!(
        sm.get("DEFAULT_NULLIFIER_RETENTION_SECS").as_u64(),
        multi_asset_turnstile::DEFAULT_NULLIFIER_RETENTION_SECS
    );
    assert_eq!(
        sm.get("DEFAULT_MAX_REGISTERED_ASSETS").as_usize(),
        multi_asset_turnstile::DEFAULT_MAX_REGISTERED_ASSETS
    );
    assert_eq!(
        sm.get("DEFAULT_MAX_ASSET_ALLOWLIST").as_usize(),
        multi_asset_turnstile::DEFAULT_MAX_ASSET_ALLOWLIST
    );
    assert_eq!(
        sm.get("DEFAULT_MAX_SUBNET_TURNSTILES").as_usize(),
        multi_asset_turnstile::DEFAULT_MAX_SUBNET_TURNSTILES
    );
    assert_eq!(
        sm.get("POLICY_FLAG_FIXED_CAP").as_u64(),
        multi_asset_turnstile::AssetPolicyFlags::FIXED_CAP as u64
    );
    assert_eq!(
        sm.get("POLICY_FLAG_MINTABLE").as_u64(),
        multi_asset_turnstile::AssetPolicyFlags::MINTABLE as u64
    );
    assert_eq!(
        sm.get("POLICY_FLAG_BURN_ENABLED").as_u64(),
        multi_asset_turnstile::AssetPolicyFlags::BURN_ENABLED as u64
    );
    assert_eq!(
        sm.get("POLICY_FLAG_ALLOWLIST_ONLY").as_u64(),
        multi_asset_turnstile::AssetPolicyFlags::ALLOWLIST_ONLY as u64
    );
    assert_eq!(
        sm.get("POLICY_FLAG_PAUSABLE").as_u64(),
        multi_asset_turnstile::AssetPolicyFlags::PAUSABLE as u64
    );
    assert_eq!(
        sm.get("POLICY_FLAG_ALL_KNOWN_MASK").as_u64(),
        multi_asset_turnstile::AssetPolicyFlags::ALL_KNOWN_MASK as u64
    );
}
