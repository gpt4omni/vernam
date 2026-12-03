//! Zero-Dependency Multi-Core Continuous Mutation Fuzzer (`vernam-bench/src/fuzzer.rs`).
//!
//! Pure-Rust deterministic SplitMix64 + Xoshiro256** PRNG with structure-aware mutators
//! (bit-flip, byte-flip, arithmetic +/-1..35, interesting integers 0/1/u32::MAX/u64::MAX/PRIME_P,
//! block splice, length truncation/extension, and JSON structural mutations).
//!
//! Targets all 7 critical Vernam parsers, codecs, and state machines with `catch_unwind`
//! panic isolation, hard input size caps, and strict fail-closed / conservation invariants:
//!   1. `wire_vrm3`: VRM3 wire transport frame & CW-MAC verification
//!   2. `consensus_codecs`: BlockHeader, QuorumCertificate, EquivocationProof (EQP2),
//!      UniversalFraudCert, ShardDeltaFraudProof (SDFP/SDFM)
//!   3. `ots_tx_certs`: OtsPublicKey, OtsSignature, TxAuthProof, SignedTx,
//!      AgentCapabilityCert, SessionDelegationHeader, SessionDelegationCert
//!   4. `mpc_vca_vsw`: MpcBytecode (.vca assembly + authenticated binary) and
//!      VSW2 / VSW3 ShieldWithdraw payload decoders
//!   5. `json_http_wire`: wire_json helpers (parse_json_str, parse_json_u64, parse_hex_32,
//!      parse_hex_u128, parse_json_u64_array, load_validator_pubkeys_file), parse_host_port,
//!      and StatelessGatewayState::sync_headers_from_json
//!   6. `finality_lightclient`: FinalityGuard & LightClient adversarial header/QC/equivocation
//!   7. `persist_crash_recovery`: DurableKernel + OtsWalStore crash/truncation/bitflip recovery

use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use vernam_primitives::field::PRIME_P;
use vernam_primitives::proof_tokens::{PqSignerKey, compute_committee_root};

use vernam_rs::address::{Network, VernamAddress};
use vernam_rs::agent_capability::{
    AgentCapabilityCert, CAP_DOMAIN_EXPRESS, CapabilityBreachProof,
    SessionDelegationHeader as AgentSessionHeader,
};
use vernam_rs::glass_break::{
    UniversalFraudCert, UniversalFraudKind, decode_authenticated_evidence, decode_chdq_evidence,
    decode_dcbq_evidence, decode_delegated_spend_request,
};
use vernam_rs::mpc_bytecode::{
    BytecodeMacKey, BytecodeOp, CompiledCircuit, compile_vca, decode_authenticated,
    encode_authenticated,
};
use vernam_rs::ots_session::{
    COMPACT_FAST_TX_BYTES, CompactFastTx, DelegationCapBreachProof, HotSessionOtsTree,
    SessionDelegationCert, SessionDelegationHeader, SessionLane,
};
use vernam_rs::ots_sig::{
    OTS_PUBKEY_BYTES, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, SignedTx,
    SpentLeafRegistry, TxAuthProof, TxDomain, UnsignedTx,
};
use vernam_rs::p2p_node::{P2pTx, parse_host_port};
use vernam_rs::protocol_bridge::{
    SHIELD_WITHDRAW_AUTH_MAGIC, decode_shield_withdraw_auth_payload,
    decode_vsw3_shield_withdraw_payload, encode_shield_withdraw_auth_payload,
};
use vernam_rs::rpc_gateway::{RpcGatewayConfig, StatelessGatewayState};
use vernam_rs::safety_finality::{
    BLOCK_HEADER_BYTES, BlockHeader, EquivocationProof, FinalityGuard, FraudAction, FraudProof,
    GENESIS_HEADER_HASH, HashOtsValidatorKey, LightClient, QuorumCertificate,
    ValidatorAuthRegistry, VotePhase,
};
use vernam_rs::shard_fraud_proof::{
    AccountNetDelta, HomomorphicDeltaNetter, ShardCheckpointHeader, ShardDeltaFraudProof,
    derive_shard_rlc_gamma,
};
use vernam_rs::spdz_mpc::{BlameCertificate, CheaterReason};
use vernam_rs::state_validity::StateFraudProof;
use vernam_rs::vernam_persist::{
    AccountId, DurableKernel, NEST_OTS_HWM_FILE, NEST_OTS_WAL_FILE, OtsWalStore,
};
use vernam_rs::wire_json::{
    load_validator_pubkeys_file, parse_hex_16, parse_hex_32, parse_hex_u128, parse_json_str,
    parse_json_u64, parse_json_u64_array,
};
use vernam_rs::wire_transport::{
    WIRE_HEADER_LEN, WireFrameV3, WireHeader, WireLinkKey, WireMsgKind,
};

/// Hard memory cap on any single mutated input buffer.
pub const MAX_MUTATED_BYTES: usize = 16_384;

/// Number of fuzz target groups.
pub const NUM_FUZZ_TARGETS: usize = 7;

/// Human-readable target labels indexed by `0..NUM_FUZZ_TARGETS`.
pub const TARGET_NAMES: [&str; NUM_FUZZ_TARGETS] = [
    "wire_vrm3",
    "consensus_codecs",
    "ots_tx_certs",
    "mpc_vca_vsw",
    "json_http_wire",
    "finality_lightclient",
    "persist_crash_recovery",
];

// ============================================================================
// Deterministic PRNGs: SplitMix64 + Xoshiro256**
// ============================================================================

#[derive(Clone)]
pub struct SplitMix64(u64);

impl SplitMix64 {
    #[inline]
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

#[derive(Clone)]
pub struct Xoshiro256StarStar {
    s: [u64; 4],
}

impl Xoshiro256StarStar {
    pub fn from_seed(seed: u64) -> Self {
        let mut sm = SplitMix64::new(seed);
        let mut s = [0u64; 4];
        for slot in &mut s {
            *slot = sm.next_u64();
        }
        if s == [0, 0, 0, 0] {
            s[0] = 0x9E37_79B9_7F4A_7C15;
        }
        Self { s }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    #[inline]
    pub fn next_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        (self.next_u64() as usize) % bound
    }

    #[inline]
    pub fn fill_bytes(&mut self, buf: &mut [u8]) {
        let mut i = 0;
        while i + 8 <= buf.len() {
            buf[i..i + 8].copy_from_slice(&self.next_u64().to_le_bytes());
            i += 8;
        }
        if i < buf.len() {
            let tail = self.next_u64().to_le_bytes();
            let rem = buf.len() - i;
            buf[i..].copy_from_slice(&tail[..rem]);
        }
    }

    /// Structure-aware byte mutator covering:
    /// 0: bit-flip (1..4 bits)
    /// 1: byte-flip / byte overwrite (1..4 bytes)
    /// 2: arithmetic +/- 1..35 on u8/u32/u64
    /// 3: interesting integers (0, 1, u32::MAX, u64::MAX, PRIME_P, PRIME_P+1, u128::MAX)
    /// 4: block splice (from `alt_seed` or self)
    /// 5: length truncation
    /// 6: length extension / trailing garbage / mid-buffer insertion
    /// 7: mid-buffer deletion
    /// 8: fresh bounded random stream
    pub fn mutate_bytes(&mut self, seed: &[u8], alt_seed: Option<&[u8]>) -> Vec<u8> {
        let mut out = if seed.len() > MAX_MUTATED_BYTES {
            seed[..MAX_MUTATED_BYTES].to_vec()
        } else {
            seed.to_vec()
        };

        let rounds = 1 + self.next_usize(2);
        for _ in 0..rounds {
            match self.next_usize(9) {
                0 => {
                    // Bit-flip (1..4 bits).
                    if !out.is_empty() {
                        let flips = 1 + self.next_usize(4);
                        for _ in 0..flips {
                            let idx = self.next_usize(out.len());
                            out[idx] ^= 1u8 << (self.next_usize(8) as u8);
                        }
                    }
                }
                1 => {
                    // Byte-flip / overwrite (1..4 bytes).
                    if !out.is_empty() {
                        let count = 1 + self.next_usize(4);
                        for _ in 0..count {
                            let idx = self.next_usize(out.len());
                            if self.next_usize(2) == 0 {
                                out[idx] = !out[idx];
                            } else {
                                out[idx] = (self.next_u64() & 0xFF) as u8;
                            }
                        }
                    }
                }
                2 => {
                    // Arithmetic +/- 1..35 on u8, u32, or u64.
                    if !out.is_empty() {
                        let delta = 1 + self.next_usize(35);
                        let add = self.next_usize(2) == 0;
                        let width = self.next_usize(3);
                        if width == 2 && out.len() >= 8 {
                            let off = self.next_usize(out.len() - 7);
                            let v = u64::from_le_bytes(out[off..off + 8].try_into().unwrap());
                            let nv = if add {
                                v.wrapping_add(delta as u64)
                            } else {
                                v.wrapping_sub(delta as u64)
                            };
                            out[off..off + 8].copy_from_slice(&nv.to_le_bytes());
                        } else if width == 1 && out.len() >= 4 {
                            let off = self.next_usize(out.len() - 3);
                            let v = u32::from_le_bytes(out[off..off + 4].try_into().unwrap());
                            let nv = if add {
                                v.wrapping_add(delta as u32)
                            } else {
                                v.wrapping_sub(delta as u32)
                            };
                            out[off..off + 4].copy_from_slice(&nv.to_le_bytes());
                        } else {
                            let idx = self.next_usize(out.len());
                            out[idx] = if add {
                                out[idx].wrapping_add(delta as u8)
                            } else {
                                out[idx].wrapping_sub(delta as u8)
                            };
                        }
                    }
                }
                3 => {
                    // Interesting integers: 0, 1, u32::MAX, u64::MAX, PRIME_P, PRIME_P+1, u128::MAX.
                    let big_endian = self.next_usize(2) == 0;
                    match self.next_usize(7) {
                        0 => {
                            let bytes = if big_endian {
                                0u32.to_be_bytes()
                            } else {
                                0u32.to_le_bytes()
                            };
                            overwrite_or_extend(&mut out, &bytes, self);
                        }
                        1 => {
                            let bytes = if big_endian {
                                1u64.to_be_bytes()
                            } else {
                                1u64.to_le_bytes()
                            };
                            overwrite_or_extend(&mut out, &bytes, self);
                        }
                        2 => {
                            let bytes = if big_endian {
                                u32::MAX.to_be_bytes()
                            } else {
                                u32::MAX.to_le_bytes()
                            };
                            overwrite_or_extend(&mut out, &bytes, self);
                        }
                        3 => {
                            let bytes = if big_endian {
                                u64::MAX.to_be_bytes()
                            } else {
                                u64::MAX.to_le_bytes()
                            };
                            overwrite_or_extend(&mut out, &bytes, self);
                        }
                        4 => {
                            let bytes = if big_endian {
                                PRIME_P.to_be_bytes()
                            } else {
                                PRIME_P.to_le_bytes()
                            };
                            overwrite_or_extend(&mut out, &bytes, self);
                        }
                        5 => {
                            let bytes = if big_endian {
                                (PRIME_P + 1).to_be_bytes()
                            } else {
                                (PRIME_P + 1).to_le_bytes()
                            };
                            overwrite_or_extend(&mut out, &bytes, self);
                        }
                        _ => {
                            let bytes = if big_endian {
                                u128::MAX.to_be_bytes()
                            } else {
                                u128::MAX.to_le_bytes()
                            };
                            overwrite_or_extend(&mut out, &bytes, self);
                        }
                    }
                }
                4 => {
                    // Block splice from alt_seed (if available) or self.
                    let donor = alt_seed.filter(|a| !a.is_empty()).unwrap_or(&out);
                    if !donor.is_empty() {
                        let d_start = self.next_usize(donor.len());
                        let d_len = (1 + self.next_usize(32)).min(donor.len() - d_start);
                        let slice = donor[d_start..d_start + d_len].to_vec();
                        let dst = self.next_usize(out.len() + 1);
                        if out.len() + slice.len() <= MAX_MUTATED_BYTES {
                            out.splice(dst..dst, slice);
                        }
                    }
                }
                5 => {
                    // Length truncation.
                    if !out.is_empty() {
                        let cut = self.next_usize(out.len());
                        out.truncate(cut);
                    }
                }
                6 => {
                    // Length extension (trailing garbage or mid-buffer insertion).
                    let extra = 1 + self.next_usize(24);
                    if out.len() + extra <= MAX_MUTATED_BYTES {
                        let mut chunk = vec![0u8; extra];
                        self.fill_bytes(&mut chunk);
                        if self.next_usize(2) == 0 {
                            out.extend_from_slice(&chunk);
                        } else {
                            let pos = self.next_usize(out.len() + 1);
                            out.splice(pos..pos, chunk);
                        }
                    }
                }
                7 => {
                    // Mid-buffer deletion.
                    if out.len() > 2 {
                        let pos = self.next_usize(out.len() - 1);
                        let del = (1 + self.next_usize(16)).min(out.len() - pos);
                        out.drain(pos..pos + del);
                    }
                }
                _ => {
                    // Fresh bounded random stream.
                    let len = self.next_usize(384);
                    out.resize(len, 0);
                    self.fill_bytes(&mut out);
                }
            }
        }

        if out.len() > MAX_MUTATED_BYTES {
            out.truncate(MAX_MUTATED_BYTES);
        }
        out
    }

    /// JSON structural mutator: injects deep nesting, huge/negative integers,
    /// malformed escapes, quote/brace corruption, and interesting tokens.
    pub fn mutate_json(&mut self, seed: &[u8]) -> Vec<u8> {
        let mut out = if self.next_usize(3) == 0 {
            self.mutate_bytes(seed, None)
        } else {
            seed.to_vec()
        };

        let token: &[u8] = match self.next_usize(10) {
            0 => b"{{{{{{{{{{{{{{{{",
            1 => b"[[[[[[[[[[[[[[[[",
            2 => b"99999999999999999999999999999999",
            3 => b"-1",
            4 => b"18446744073709551615",
            5 => b"\\\"\\uZZZZ\\uD800",
            6 => b"\"amount\":170141183460469231731687303715884105727,",
            7 => b"null,true,false,",
            8 => b"\"headers\":[{\"height\":18446744073709551615}],",
            _ => b"\xFF\xFE\"unterminated",
        };

        let pos = self.next_usize(out.len() + 1);
        if out.len() + token.len() <= MAX_MUTATED_BYTES {
            out.splice(pos..pos, token.iter().copied());
        }
        out
    }
}

fn overwrite_or_extend(out: &mut Vec<u8>, bytes: &[u8], rng: &mut Xoshiro256StarStar) {
    if out.len() >= bytes.len() {
        let off = rng.next_usize(out.len() - bytes.len() + 1);
        out[off..off + bytes.len()].copy_from_slice(bytes);
    } else if out.len() + bytes.len() <= MAX_MUTATED_BYTES {
        out.extend_from_slice(bytes);
    }
}

// ============================================================================
// Configuration, Crash Artifacts & Report
// ============================================================================

#[derive(Debug, Clone)]
pub struct FuzzConfig {
    pub seconds: u64,
    pub threads: usize,
    pub seed: u64,
    pub corpus_dir: Option<PathBuf>,
}

impl Default for FuzzConfig {
    fn default() -> Self {
        Self {
            seconds: 10,
            threads: 4,
            seed: 0x5652_4E4D_F022_0062,
            corpus_dir: None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct CrashRecord {
    pub target: &'static str,
    pub iter_seed: u64,
    pub reason: String,
    pub crash_file: Option<PathBuf>,
}

#[derive(Debug, Clone)]
pub struct FuzzReport {
    pub total_execs: u64,
    pub per_target: [u64; NUM_FUZZ_TARGETS],
    pub elapsed_secs: f64,
    pub execs_per_sec: f64,
    pub seed: u64,
    pub threads: usize,
    pub crashes: Vec<CrashRecord>,
}

impl FuzzReport {
    pub fn format_summary(&self) -> String {
        let mut s = String::new();
        s.push_str("========================================================================\n");
        s.push_str("  VERNAM (VRNM) v6.2 CONTINUOUS MUTATION FUZZER REPORT\n");
        s.push_str("========================================================================\n");
        s.push_str(&format!(
            "  Seed           : 0x{:016X}\n",
            self.seed
        ));
        s.push_str(&format!(
            "  Threads        : {}\n",
            self.threads
        ));
        s.push_str(&format!(
            "  Duration       : {:.2} s\n",
            self.elapsed_secs
        ));
        s.push_str(&format!(
            "  Total Execs    : {}\n",
            self.total_execs
        ));
        s.push_str(&format!(
            "  Throughput     : {:.0} execs/sec\n",
            self.execs_per_sec
        ));
        s.push_str(&format!(
            "  Crashes        : {}\n",
            self.crashes.len()
        ));
        s.push_str("  Per-Target Executions:\n");
        for i in 0..NUM_FUZZ_TARGETS {
            s.push_str(&format!(
                "    [{}] {:<24}: {}\n",
                i + 1,
                TARGET_NAMES[i],
                self.per_target[i]
            ));
        }
        for c in &self.crashes {
            s.push_str(&format!(
                "  CRASH [{}] seed=0x{:016X}: {} (file={:?})\n",
                c.target, c.iter_seed, c.reason, c.crash_file
            ));
        }
        s.push_str("========================================================================");
        s
    }
}

// ============================================================================
// Golden Seed Corpus (Built Once, Shared Read-Only Across All Worker Threads)
// ============================================================================

struct GoldenSeeds {
    chain_id: u64,
    // 1. VRM3 Wire Transport
    link_key: WireLinkKey,
    vrm3_bytes: Vec<u8>,
    // 2. Consensus & Fraud Codecs
    validator_auth: ValidatorAuthRegistry,
    hdr_bytes: [u8; BLOCK_HEADER_BYTES],
    qc_bytes: Vec<u8>,
    eqp2_bytes: Vec<u8>,
    ucert_bytes: Vec<u8>,
    blame_bytes: Vec<u8>,
    sdfp_bytes: Vec<u8>,
    sdfm_bytes: Vec<u8>,
    // 3. OTS, SignedTx, AgentCapabilityCert, SessionDelegationCert
    ots_pk_bytes: [u8; OTS_PUBKEY_BYTES],
    ots_sig_bytes: Vec<u8>,
    tx_auth_bytes: Vec<u8>,
    signed_tx_bytes: Vec<u8>,
    sess_hdr_bytes: Vec<u8>,
    sess_cert_bytes: Vec<u8>,
    cap_cert: AgentCapabilityCert,
    spent_bytes: Vec<u8>,
    p2p_tx_bytes: [u8; 48],
    // 4. MpcBytecode (.vca) & VSW2 / VSW3
    vca_mac_key: BytecodeMacKey,
    vca_bytes: Vec<u8>,
    vca_text: Vec<u8>,
    vsw2_bytes: Vec<u8>,
    vsw3_bytes: Vec<u8>,
    // 5. JSON / HTTP Wire Corpus
    json_seeds: Vec<Vec<u8>>,
    // 6. FinalityGuard / LightClient Golden Sequence (4-validator committee)
    lc_headers: Vec<BlockHeader>,
    lc_qcs: Vec<QuorumCertificate>,
    lc_conflict_header: BlockHeader,
    lc_equiv_proof: EquivocationProof,
    // Extra user-supplied corpus seeds (from --corpus DIR)
    extra_corpus: Vec<Vec<u8>>,
}

fn make_shard_header(deltas: &[AccountNetDelta], net_delta_count: u32) -> ShardCheckpointHeader {
    let digest = HomomorphicDeltaNetter::compute_deltas_digest(deltas);
    let new_root = HomomorphicDeltaNetter::compute_state_commit(&[0x11; 32], &digest);
    ShardCheckpointHeader {
        shard_id: 0,
        flags: 0,
        tx_count: 100,
        epoch: 7,
        net_delta_count,
        da_k: 8,
        da_n: 12,
        prev_root: [0x11; 32],
        new_root,
        delta_cw_digest: digest,
        rlc_proof_tag: [0x22; 16],
        da_root: [0x33; 32],
        supply_zero_tag: [0x44; 8],
    }
}

impl GoldenSeeds {
    fn build(corpus_dir: Option<&Path>) -> Self {
        let chain_id = Network::Mainnet.chain_id();

        // 1. Wire VRM3 golden frame
        let link_key = WireLinkKey::from_raw(
            0x2233_4455_6677_8899_AABB_CCDD_EEFF_0011u128 & PRIME_P,
            0x1111_2222_3333_4444_5555_6666_7777_8888u128 & PRIME_P,
        )
        .expect("valid golden WireLinkKey");
        let vrm3_frame = WireFrameV3::seal(
            WireMsgKind::PexGossip,
            0,
            1,
            0,
            b"vernam-v62-fuzz-golden-vrm3-payload".to_vec(),
            &link_key,
        )
        .expect("seal golden VRM3");
        let vrm3_bytes = vrm3_frame.encode_to_vec();

        // 2. Consensus & Fraud golden seeds
        let k0 = HashOtsValidatorKey::from_seed_with_height(0, [0x11u8; 32], 4);
        let k1 = HashOtsValidatorKey::from_seed_with_height(1, [0x22u8; 32], 4);
        let k2 = HashOtsValidatorKey::from_seed_with_height(2, [0x33u8; 32], 4);
        let k3 = HashOtsValidatorKey::from_seed_with_height(3, [0x44u8; 32], 4);
        let mut validator_auth = ValidatorAuthRegistry::new();
        validator_auth.register_public_key(k0.public_key());
        validator_auth.register_public_key(k1.public_key());
        validator_auth.register_public_key(k2.public_key());
        validator_auth.register_public_key(k3.public_key());

        let hdr_a = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x12u8; 32],
            state_root: [0x34u8; 32],
            validator_set_root: [0x56u8; 32],
            nullifier_root: [0x78u8; 32],
            total_minted: 5_000_000_000,
            total_burned: 100_000,
            circulating_supply: 4_999_900_000,
            timestamp_secs: 10,
        };
        let hdr_bytes = hdr_a.to_bytes();

        let msg_a = hdr_a.vote_sign_bytes(VotePhase::Commit);
        let qc_1 = QuorumCertificate {
            height: hdr_a.height,
            view: hdr_a.view,
            phase: VotePhase::Commit,
            header_hash: hdr_a.header_hash(),
            signatures: vec![
                k0.sign_message(&msg_a),
                k1.sign_message(&msg_a),
                k2.sign_message(&msg_a),
            ],
        };
        let qc_bytes = qc_1.to_bytes();

        let hdr_2 = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 0,
            view: 0,
            proposer_id: 1,
            prev_header_hash: hdr_a.header_hash(),
            tx_root: [0x22u8; 32],
            state_root: [0x44u8; 32],
            validator_set_root: [0x56u8; 32],
            nullifier_root: [0x79u8; 32],
            total_minted: 5_000_000_000,
            total_burned: 100_000,
            circulating_supply: 4_999_900_000,
            timestamp_secs: 20,
        };
        let msg_2 = hdr_2.vote_sign_bytes(VotePhase::Commit);
        let qc_2 = QuorumCertificate {
            height: hdr_2.height,
            view: hdr_2.view,
            phase: VotePhase::Commit,
            header_hash: hdr_2.header_hash(),
            signatures: vec![
                k0.sign_message(&msg_2),
                k1.sign_message(&msg_2),
                k2.sign_message(&msg_2),
            ],
        };

        let mut hdr_conflict = hdr_a.clone();
        hdr_conflict.state_root = [0xEEu8; 32];
        let msg_conflict = hdr_conflict.vote_sign_bytes(VotePhase::Commit);
        let eqp2 = EquivocationProof {
            validator_id: 0,
            height: hdr_a.height,
            view_a: hdr_a.view,
            view_b: hdr_conflict.view,
            phase: VotePhase::Commit,
            phase_b: Some(VotePhase::Commit),
            header_a: hdr_a.clone(),
            sig_a: k0.sign_message(&msg_a),
            header_b: hdr_conflict.clone(),
            sig_b: k0.sign_message(&msg_conflict),
        };
        let eqp2_bytes = eqp2.to_compact_bytes().expect("encode golden EQP2");

        let blame = BlameCertificate::new(
            42,
            Some(2),
            Some(0),
            CheaterReason::PairwiseItMacMismatch,
            vec![0xAA; 48],
        );
        let blame_bytes = blame.to_compact_fraud_bytes();
        let ucert = UniversalFraudCert::new(
            UniversalFraudKind::SpdzBlame,
            0,
            2,
            10,
            vec![1],
            [0x11u8; 32],
            [0x22u8; 32],
            blame_bytes.clone(),
        )
        .expect("golden UniversalFraudCert");
        let ucert_bytes = ucert.to_bytes().expect("encode golden UniversalFraudCert");

        // SDFP & SDFM golden seeds
        let bad_deltas = vec![
            AccountNetDelta {
                account_id: 1,
                net_delta: -100,
            },
            AccountNetDelta {
                account_id: 2,
                net_delta: 200,
            },
        ];
        let sdfp = ShardDeltaFraudProof {
            bad_header: make_shard_header(&bad_deltas, 2),
            claimed_supply_sum_mod_p: 100,
            sample_deltas: bad_deltas,
            merkle_sum_proof: None,
        };
        let sdfp_bytes = sdfp.try_to_compact_fraud_bytes().expect("encode golden SDFP");

        let mut big_deltas: Vec<AccountNetDelta> = (0..128u32)
            .map(|i| AccountNetDelta {
                account_id: i + 1,
                net_delta: if i % 2 == 0 { 10 } else { -10 },
            })
            .collect();
        big_deltas[127].net_delta += 55;
        let sdfm_hdr = make_shard_header(&big_deltas, 128);
        let sdfm = ShardDeltaFraudProof::build_compact_merkle_fraud_proof(sdfm_hdr, &big_deltas)
            .expect("build golden SDFM");
        let sdfm_bytes = sdfm.try_to_compact_fraud_bytes().expect("encode golden SDFM");

        // 3. OTS, SignedTx, AgentCapabilityCert, SessionDelegationCert golden seeds
        let owner_seed = OtsSecretSeed::from_parts([0x11u8; 32], [0x22u8; 32]);
        let owner_tree =
            OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let ots_pk_bytes = owner_tree.public_key().to_bytes();
        let ots_sig = owner_tree
            .sign_leaf_raw(&owner_seed, 0, TxDomain::Express, chain_id, b"golden-msg")
            .unwrap();
        let ots_sig_bytes = ots_sig.to_bytes();

        let owner_addr = VernamAddress::from_pubkey_bytes(&ots_pk_bytes);
        let unsigned = UnsignedTx {
            version: 1,
            chain_id,
            domain: TxDomain::Express,
            sender: owner_addr,
            recipient: VernamAddress::from_bytes([0xBBu8; 32]),
            amount: 5_000,
            fee: 10,
            nonce: 1,
            expiry_height: 1_000,
            payload_hash: [0u8; 32],
        };
        let tx_sig = owner_tree
            .sign_leaf_raw(
                &owner_seed,
                1,
                TxDomain::Express,
                chain_id,
                &unsigned.canonical_signing_bytes(),
            )
            .unwrap();
        let signed_tx = SignedTx {
            tx: unsigned,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: owner_tree.public_key(),
                sig: tx_sig,
            },
        };
        let tx_auth_bytes = signed_tx.auth.to_bytes();
        let signed_tx_bytes = signed_tx.to_bytes();

        let agent_seed = OtsSecretSeed::from_parts([0x33u8; 32], [0x44u8; 32]);
        let agent_tree =
            OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
        let cap_cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            2,
            agent_tree.public_key(),
            chain_id,
            4,
            1,
            100,
            10_000,
            1_000,
            2_000,
            CAP_DOMAIN_EXPRESS,
            vec![[0xAAu8; 32]],
            1,
        )
        .unwrap();

        let hot = HotSessionOtsTree::from_seed([0xCCu8; 32]);
        let sess_hdr = SessionDelegationHeader::new(
            chain_id,
            0,
            1,
            100,
            50_000,
            500,
            SessionLane::Express,
            owner_addr,
            hot.session_key_root(),
        )
        .unwrap();
        let sess_hdr_bytes = sess_hdr.to_bytes().to_vec();
        let sess_sig = owner_tree
            .sign_leaf_raw(
                &owner_seed,
                3,
                TxDomain::Express,
                chain_id,
                &sess_hdr.signing_bytes(),
            )
            .unwrap();
        let sess_cert = SessionDelegationCert {
            header: sess_hdr,
            owner_pubkey: owner_tree.public_key(),
            owner_sig: sess_sig,
        };
        let sess_cert_bytes = sess_cert.to_bytes();
        let spent_bytes = SpentLeafRegistry::default().to_bytes();
        let p2p_tx_bytes = P2pTx::new_authenticated(
            1,
            2,
            1_000,
            5,
            1,
            0x1234_5678_9ABC_DEF0u128,
            0x0FED_CBA9_8765_4321u128,
        )
        .to_bytes();

        // 4. MpcBytecode (.vca) & VSW2 / VSW3 golden seeds
        let circuit = CompiledCircuit::from_ops(vec![
            BytecodeOp::LoadInput { dst: 0, index: 0 },
            BytecodeOp::LoadInput { dst: 1, index: 1 },
            BytecodeOp::Add {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            BytecodeOp::Mul {
                dst: 3,
                lhs: 0,
                rhs: 2,
            },
            BytecodeOp::RevealOutput { src: 3 },
        ])
        .expect("compile golden circuit");
        let vca_mac_key = BytecodeMacKey::from_raw(
            0x1122_3344_5566_7788_99AA_BBCC_DDEE_0011u128 & PRIME_P,
            0x0102_0304_0506_0708_090A_0B0C_0D0E_0F10u128 & PRIME_P,
        )
        .expect("valid BytecodeMacKey");
        let vca_bytes = encode_authenticated(&circuit, &vca_mac_key).expect("encode golden .vca");
        let vca_text =
            b"LOAD_INPUT r0, 0\nLOAD_INPUT r1, 1\nADD r2, r0, r1\nMUL r3, r0, r2\nREVEAL r3\n"
                .to_vec();

        let withdraw_sigs = vec![k0.sign_message(b"vsw-withdraw"), k1.sign_message(b"vsw-withdraw")];
        let vsw3_bytes = encode_shield_withdraw_auth_payload(&signed_tx, &withdraw_sigs);
        // Build legacy VSW2 seed: magic(4) + stx_len(4) + stx + sig_count(4) + [vid(8) + len(4) + sig]
        let mut vsw2_bytes = Vec::new();
        vsw2_bytes.extend_from_slice(SHIELD_WITHDRAW_AUTH_MAGIC);
        vsw2_bytes.extend_from_slice(&(signed_tx_bytes.len() as u32).to_le_bytes());
        vsw2_bytes.extend_from_slice(&signed_tx_bytes);
        vsw2_bytes.extend_from_slice(&(withdraw_sigs.len() as u32).to_le_bytes());
        for s in &withdraw_sigs {
            vsw2_bytes.extend_from_slice(&s.validator_id.to_le_bytes());
            vsw2_bytes.extend_from_slice(&(s.ots_sig_bytes.len() as u32).to_le_bytes());
            vsw2_bytes.extend_from_slice(&s.ots_sig_bytes);
        }

        // 5. JSON / HTTP Wire corpus seeds
        let json_seeds = vec![
            br#"{"sender":"vrnm1qqqqqqqqqqqq","recipient":"vrnm1pppppppppppp","amount":500,"arr":[1,2,3],"headers":[]}"#.to_vec(),
            br#"{"validators":[{"id":0,"pubkey_hex":"00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff"}]}"#.to_vec(),
            b"127.0.0.1:8080".to_vec(),
            b"00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff".to_vec(),
            format!("{}{}", "{".repeat(128), "}".repeat(128)).into_bytes(),
        ];

        // Load optional external corpus `.bin` files if `--corpus DIR` exists.
        let mut extra_corpus = Vec::new();
        if let Some(dir) = corpus_dir {
            if let Ok(entries) = fs::read_dir(dir) {
                let mut paths: Vec<PathBuf> = entries
                    .filter_map(|e| e.ok().map(|de| de.path()))
                    .filter(|p| p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("bin"))
                    .collect();
                paths.sort();
                for p in paths.into_iter().take(64) {
                    if let Ok(mut data) = fs::read(&p) {
                        if data.len() > MAX_MUTATED_BYTES {
                            data.truncate(MAX_MUTATED_BYTES);
                        }
                        if !data.is_empty() {
                            extra_corpus.push(data);
                        }
                    }
                }
            }
        }

        Self {
            chain_id,
            link_key,
            vrm3_bytes,
            validator_auth,
            hdr_bytes,
            qc_bytes,
            eqp2_bytes,
            ucert_bytes,
            blame_bytes,
            sdfp_bytes,
            sdfm_bytes,
            ots_pk_bytes,
            ots_sig_bytes,
            tx_auth_bytes,
            signed_tx_bytes,
            sess_hdr_bytes,
            sess_cert_bytes,
            cap_cert,
            spent_bytes,
            p2p_tx_bytes,
            vca_mac_key,
            vca_bytes,
            vca_text,
            vsw2_bytes,
            vsw3_bytes,
            json_seeds,
            lc_headers: vec![hdr_a, hdr_2],
            lc_qcs: vec![qc_1, qc_2],
            lc_conflict_header: hdr_conflict,
            lc_equiv_proof: eqp2,
            extra_corpus,
        }
    }
}

// ============================================================================
// Thread-Local Durable Persistence Fixture (Target 7)
// ============================================================================

struct PersistFuzzFixture {
    root: PathBuf,
    golden_dk_dir: PathBuf,
    golden_wal_dir: PathBuf,
    scratch_dk_dir: PathBuf,
    scratch_wal_dir: PathBuf,
    pubkeys_tmp_file: PathBuf,
    dk_seed: [u8; 32],
    wal_seed: [u8; 32],
    expected_genesis_balance: u64,
}

impl PersistFuzzFixture {
    fn new(thread_id: usize, run_seed: u64) -> Result<Self, String> {
        let root = std::env::temp_dir().join(format!(
            "vernam_v62_fuzz_{}_{:08x}_t{thread_id}",
            std::process::id(),
            run_seed & 0xFFFF_FFFF
        ));
        let _ = fs::remove_dir_all(&root);
        let golden_dk_dir = root.join("golden_dk");
        let golden_wal_dir = root.join("golden_wal");
        let scratch_dk_dir = root.join("scratch_dk");
        let scratch_wal_dir = root.join("scratch_wal");
        let pubkeys_tmp_file = root.join("pubkeys_fuzz.json");
        fs::create_dir_all(&golden_dk_dir).map_err(|e| format!("mkdir golden_dk: {e}"))?;
        fs::create_dir_all(&golden_wal_dir).map_err(|e| format!("mkdir golden_wal: {e}"))?;
        fs::create_dir_all(&scratch_dk_dir).map_err(|e| format!("mkdir scratch_dk: {e}"))?;
        fs::create_dir_all(&scratch_wal_dir).map_err(|e| format!("mkdir scratch_wal: {e}"))?;

        let mut pks = [
            PqSignerKey::from_seed([0x11; 32], 4).unwrap().public_key(),
            PqSignerKey::from_seed([0x22; 32], 4).unwrap().public_key(),
            PqSignerKey::from_seed([0x33; 32], 4).unwrap().public_key(),
            PqSignerKey::from_seed([0x44; 32], 4).unwrap().public_key(),
        ];
        pks.sort();
        let dk_comm_root = compute_committee_root(&pks);
        let dk_seed = [0x5Au8; 32];
        let wal_seed = [0xA5u8; 32];
        let expected_genesis_balance = 100_000u64;

        // Initialize golden DurableKernel and drop to flush/release lock.
        {
            let dk = DurableKernel::open_or_genesis(
                &golden_dk_dir,
                1,
                dk_comm_root,
                dk_seed,
                [0u8; 32],
                &[([0x01u8; 32], expected_genesis_balance)],
            )
            .map_err(|e| format!("init golden DurableKernel: {e:?}"))?;
            if dk.balance_of(AccountId(0)) != Some(expected_genesis_balance) {
                return Err("golden DurableKernel balance mismatch".to_string());
            }
        }

        // Initialize golden OtsWalStore, burn 2 leaves (next_leaf_index == 2), and drop.
        {
            let mut wal = OtsWalStore::open(&golden_wal_dir, 1, wal_seed)
                .map_err(|e| format!("init golden OtsWalStore: {e:?}"))?;
            let l0 = wal
                .burn_leaf_and_fsync([0xAAu8; 32], 0)
                .map_err(|e| format!("burn leaf 0: {e:?}"))?;
            let l1 = wal
                .burn_leaf_and_fsync([0xBBu8; 32], 0)
                .map_err(|e| format!("burn leaf 1: {e:?}"))?;
            let _ = l0.consume_for_signing(|i, _, _| i);
            let _ = l1.consume_for_signing(|i, _, _| i);
            if wal.next_leaf_index() != 2 {
                return Err("golden OtsWalStore next_leaf_index != 2".to_string());
            }
        }

        Ok(Self {
            root,
            golden_dk_dir,
            golden_wal_dir,
            scratch_dk_dir,
            scratch_wal_dir,
            pubkeys_tmp_file,
            dk_seed,
            wal_seed,
            expected_genesis_balance,
        })
    }
}

impl Drop for PersistFuzzFixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_clean_dir(src: &Path, dst: &Path) -> Result<Vec<PathBuf>, String> {
    let _ = fs::remove_dir_all(dst);
    fs::create_dir_all(dst).map_err(|e| format!("mkdir scratch: {e}"))?;
    let mut files = Vec::new();
    let entries = fs::read_dir(src).map_err(|e| format!("read_dir: {e}"))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry: {e}"))?;
        let p = entry.path();
        if !p.is_file() {
            continue;
        }
        let Some(name) = p.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name.starts_with('.') && name.ends_with(".lock") {
            continue;
        }
        let target = dst.join(name);
        fs::copy(&p, &target).map_err(|e| format!("copy {name}: {e}"))?;
        files.push(target);
    }
    files.sort();
    Ok(files)
}

// ============================================================================
// 7 Target Execution Functions (Panic-Caught + Invariant-Checked)
// ============================================================================

fn run_caught<F>(f: F) -> Result<(), String>
where
    F: FnOnce() -> Result<(), String>,
{
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(res) => res,
        Err(payload) => {
            let msg = if let Some(s) = payload.downcast_ref::<&str>() {
                (*s).to_string()
            } else if let Some(s) = payload.downcast_ref::<String>() {
                s.clone()
            } else {
                "non-string panic payload".to_string()
            };
            Err(format!("PANIC: {msg}"))
        }
    }
}

fn pick_alt<'a>(seeds: &'a GoldenSeeds, rng: &mut Xoshiro256StarStar) -> Option<&'a [u8]> {
    if !seeds.extra_corpus.is_empty() && rng.next_usize(4) == 0 {
        let idx = rng.next_usize(seeds.extra_corpus.len());
        return Some(seeds.extra_corpus[idx].as_slice());
    }
    match rng.next_usize(6) {
        0 => Some(&seeds.vrm3_bytes),
        1 => Some(&seeds.qc_bytes),
        2 => Some(&seeds.signed_tx_bytes),
        3 => Some(&seeds.vca_bytes),
        4 => Some(&seeds.vsw3_bytes),
        _ => Some(&seeds.sdfm_bytes),
    }
}

/// Target 1: Wire transport VRM3 frame & MAC verification.
fn fuzz_target_wire_vrm3(
    seeds: &GoldenSeeds,
    rng: &mut Xoshiro256StarStar,
) -> Result<(), (Vec<u8>, String)> {
    let alt = pick_alt(seeds, rng);
    let mutated = rng.mutate_bytes(&seeds.vrm3_bytes, alt);

    let res = run_caught(|| {
        // 1a. Mutated/forged VRM3 frame MUST NEVER return Ok when mutated != golden!
        let decoded = WireFrameV3::decode_and_verify(&mutated, &seeds.link_key);
        if mutated != seeds.vrm3_bytes && decoded.is_ok() {
            return Err("INVARIANT BREACH: mutated/forged VRM3 MAC accepted as Ok!".to_string());
        }

        // 1b. WireHeader fixed-length parser with both random bytes and VRM3 magic prefix.
        let mut hdr_raw = [0u8; WIRE_HEADER_LEN];
        let copy_len = mutated.len().min(WIRE_HEADER_LEN);
        hdr_raw[..copy_len].copy_from_slice(&mutated[..copy_len]);
        let _ = WireHeader::from_bytes(&hdr_raw);
        hdr_raw[0..4].copy_from_slice(b"VRM3");
        let _ = WireHeader::from_bytes(&hdr_raw);

        // 1c. Valid-MAC roundtrip check on bounded mutated payload (every 8th call).
        if rng.next_usize(8) == 0 && mutated.len() <= 2048 {
            if let Ok(sealed) = WireFrameV3::seal(
                WireMsgKind::PexGossip,
                0,
                rng.next_u64() as u32,
                0,
                mutated.clone(),
                &seeds.link_key,
            ) {
                let wire = sealed.encode_to_vec();
                let verified = WireFrameV3::decode_and_verify(&wire, &seeds.link_key)
                    .map_err(|e| format!("valid VRM3 roundtrip failed: {e:?}"))?;
                if verified != sealed {
                    return Err("VRM3 roundtrip payload mismatch".to_string());
                }
            }
        }
        Ok(())
    });

    res.map_err(|e| (mutated, e))
}

/// Target 2: BlockHeader / QuorumCertificate / EquivocationProof (EQP2) /
/// UniversalFraudCert / ShardDeltaFraudProof (SDFP & SDFM).
fn fuzz_target_consensus_codecs(
    seeds: &GoldenSeeds,
    rng: &mut Xoshiro256StarStar,
) -> Result<(), (Vec<u8>, String)> {
    let alt = pick_alt(seeds, rng);
    let choice = rng.next_usize(7);
    let base: &[u8] = match choice {
        0 => &seeds.hdr_bytes,
        1 => &seeds.qc_bytes,
        2 => &seeds.eqp2_bytes,
        3 => &seeds.ucert_bytes,
        4 => &seeds.blame_bytes,
        5 => &seeds.sdfm_bytes,
        _ => &seeds.sdfp_bytes,
    };
    let mutated = rng.mutate_bytes(base, alt);

    let res = run_caught(|| {
        match choice {
            0 => {
                if mutated.len() >= BLOCK_HEADER_BYTES {
                    let arr: [u8; BLOCK_HEADER_BYTES] =
                        mutated[..BLOCK_HEADER_BYTES].try_into().unwrap();
                    let h = BlockHeader::from_bytes(&arr);
                    let rt = h.to_bytes();
                    let _ = h.header_hash();
                    let _ = h.full_header_hash();
                    let _ = h.check_supply_invariants();
                    if rt != arr {
                        return Err("BlockHeader from_bytes/to_bytes non-bijective".to_string());
                    }
                }
                let _ = BlockHeader::from_slice(&mutated);
            }
            1 => {
                if let Some(qc) = QuorumCertificate::from_bytes(&mutated) {
                    let _ = qc.to_bytes();
                }
            }
            2 => {
                if let Some(eq) = EquivocationProof::from_compact_bytes(&mutated) {
                    let _ = eq.verify(&seeds.validator_auth);
                }
            }
            3 | 4 => {
                if let Ok(uc) = UniversalFraudCert::from_bytes(&mutated) {
                    let _ = uc.verify(&seeds.validator_auth);
                }
                let _ = decode_delegated_spend_request(&mutated);
                let _ = decode_dcbq_evidence(&mutated);
                let _ = decode_chdq_evidence(&mutated);
                let _ = decode_authenticated_evidence(&mutated, b"SFAQ", 1);
                let _ = StateFraudProof::from_compact_fraud_bytes(&mutated);
                let _ = BlameCertificate::from_compact_fraud_bytes(&mutated);
            }
            _ => {
                let _ = ShardCheckpointHeader::from_bytes(&mutated);
                if let Ok(fp) = ShardDeltaFraudProof::from_compact_fraud_bytes(&mutated) {
                    let gamma = derive_shard_rlc_gamma(&fp.bad_header);
                    let _ = fp.verify_fraud(gamma);
                }
            }
        }
        Ok(())
    });

    res.map_err(|e| (mutated, e))
}

/// Target 3: OtsSignature / SignedTx / AgentCapabilityCert / SessionDelegationCert codecs.
fn fuzz_target_ots_tx_certs(
    seeds: &GoldenSeeds,
    rng: &mut Xoshiro256StarStar,
) -> Result<(), (Vec<u8>, String)> {
    let alt = pick_alt(seeds, rng);
    let choice = rng.next_usize(8);
    let base: &[u8] = match choice {
        0 => &seeds.ots_pk_bytes,
        1 => &seeds.ots_sig_bytes,
        2 => &seeds.signed_tx_bytes,
        3 => &seeds.tx_auth_bytes,
        4 => &seeds.sess_cert_bytes,
        5 => &seeds.spent_bytes,
        6 => &seeds.p2p_tx_bytes,
        _ => &seeds.sess_hdr_bytes,
    };
    let mutated = rng.mutate_bytes(base, alt);

    let res = run_caught(|| {
        match choice {
            0 | 5 => {
                let _ = OtsPublicKey::from_bytes(&mutated);
                let _ = SpentLeafRegistry::from_bytes(&mutated);
            }
            1 => {
                let _ = OtsSignature::from_bytes(&mutated);
            }
            2 => {
                if let Ok(stx) = SignedTx::from_bytes(&mutated) {
                    // Mutated SignedTx with wrong chain_id MUST NEVER pass public verification.
                    if stx.verify_public(seeds.chain_id.wrapping_add(77), 10).is_ok() {
                        return Err(
                            "INVARIANT BREACH: SignedTx verified under wrong chain_id!".to_string()
                        );
                    }
                    if mutated != seeds.signed_tx_bytes
                        && stx.verify_public(seeds.chain_id, 10).is_ok()
                    {
                        if stx.to_bytes() != seeds.signed_tx_bytes {
                            return Err(
                                "INVARIANT BREACH: forged SignedTx passed verify_public!"
                                    .to_string(),
                            );
                        }
                    }
                }
            }
            3 | 6 => {
                let _ = TxAuthProof::from_bytes(&mutated);
                let _ = P2pTx::from_bytes(&mutated);
                if mutated.len() >= COMPACT_FAST_TX_BYTES {
                    let arr: [u8; COMPACT_FAST_TX_BYTES] =
                        mutated[..COMPACT_FAST_TX_BYTES].try_into().unwrap();
                    let tx = CompactFastTx::from_bytes(&arr);
                    let _ = tx.to_bytes();
                }
            }
            4 => {
                let _ = SessionDelegationCert::from_bytes(&mutated);
                let _ = DelegationCapBreachProof::from_compact_fraud_bytes(&mutated);
                let _ = CapabilityBreachProof::from_compact_fraud_bytes(&mutated);
            }
            _ => {
                let _ = SessionDelegationHeader::from_bytes(&mutated);
                let _ = AgentSessionHeader::from_bytes(&mutated);
                // Mutate fields of AgentCapabilityCert and assert verification fails closed.
                let mut mutated_cap = seeds.cap_cert.clone();
                let tweak = (mutated.first().copied().unwrap_or(1) as u64).max(1);
                match mutated.len() % 5 {
                    0 => {
                        mutated_cap.header.max_spend_cap =
                            mutated_cap.header.max_spend_cap.wrapping_add(tweak)
                    }
                    1 => {
                        mutated_cap.header.chain_id =
                            mutated_cap.header.chain_id.wrapping_add(tweak)
                    }
                    2 => mutated_cap.max_per_tx = mutated_cap.max_per_tx.wrapping_add(tweak),
                    3 => mutated_cap.header.epoch_end = 0,
                    _ => {
                        if let Some(first) = mutated_cap.allowed_recipients.first_mut() {
                            first[0] ^= 0xFF;
                        }
                    }
                }
                if mutated_cap
                    .verify_structure_and_signature(seeds.chain_id)
                    .is_ok()
                {
                    return Err(
                        "INVARIANT BREACH: mutated AgentCapabilityCert passed verification!"
                            .to_string(),
                    );
                }
            }
        }
        Ok(())
    });

    res.map_err(|e| (mutated, e))
}

/// Target 4: MpcBytecode / .vca assembly / VSW2 & VSW3 shield-withdraw payload decoders.
fn fuzz_target_mpc_vca_vsw(
    seeds: &GoldenSeeds,
    rng: &mut Xoshiro256StarStar,
) -> Result<(), (Vec<u8>, String)> {
    let alt = pick_alt(seeds, rng);
    let choice = rng.next_usize(5);
    let mutated = match choice {
        0 => rng.mutate_bytes(&seeds.vca_bytes, alt),
        1 => {
            // Re-tagged valid-MAC inner .vca mutation (punches straight into opcode/DAG parser!).
            let payload_len = seeds.vca_bytes.len().saturating_sub(16);
            let mut inner = rng.mutate_bytes(&seeds.vca_bytes[..payload_len], alt);
            if inner.len() > 2048 {
                inner.truncate(2048);
            }
            if let Ok(tag) = seeds.vca_mac_key.compute_tag(&inner) {
                inner.extend_from_slice(&tag);
            }
            inner
        }
        2 => rng.mutate_bytes(&seeds.vca_text, alt),
        3 => rng.mutate_bytes(&seeds.vsw3_bytes, alt),
        _ => rng.mutate_bytes(&seeds.vsw2_bytes, alt),
    };

    let res = run_caught(|| {
        match choice {
            0 => {
                // Forged/mutated .vca MAC MUST NEVER return Ok!
                let decoded = decode_authenticated(&mutated, &seeds.vca_mac_key);
                if mutated != seeds.vca_bytes && decoded.is_ok() {
                    return Err(
                        "INVARIANT BREACH: mutated/forged .vca MAC accepted as Ok!".to_string()
                    );
                }
            }
            1 => {
                let _ = decode_authenticated(&mutated, &seeds.vca_mac_key);
            }
            2 => {
                let src = String::from_utf8_lossy(&mutated);
                let _ = compile_vca(&src);
            }
            3 => {
                let _ = decode_vsw3_shield_withdraw_payload(&mutated);
                let _ = decode_shield_withdraw_auth_payload(&mutated);
            }
            _ => {
                let _ = decode_shield_withdraw_auth_payload(&mutated);
                let _ = decode_vsw3_shield_withdraw_payload(&mutated);
            }
        }
        Ok(())
    });

    res.map_err(|e| (mutated, e))
}

/// Target 5: JSON / HTTP wire helpers & StatelessGatewayState header JSON parser.
fn fuzz_target_json_http_wire(
    seeds: &GoldenSeeds,
    rng: &mut Xoshiro256StarStar,
    gw_state: &mut StatelessGatewayState,
    pubkeys_tmp_file: &Path,
    iter_count: u64,
) -> Result<(), (Vec<u8>, String)> {
    let seed_idx = rng.next_usize(seeds.json_seeds.len());
    let mutated = rng.mutate_json(&seeds.json_seeds[seed_idx]);

    let res = run_caught(|| {
        let s = String::from_utf8_lossy(&mutated);
        let _ = parse_json_str(&s, "sender");
        let _ = parse_json_str(&s, "recipient");
        let _ = parse_json_u64(&s, "amount");
        let _ = parse_json_u64_array(&s, "arr", 32);
        let _ = parse_hex_16(&s);
        let _ = parse_hex_32(&s);
        let _ = parse_hex_u128(&s);
        let _ = parse_host_port(&s);

        let synced = gw_state.sync_headers_from_json(&s);
        if synced != 0 {
            return Err(format!(
                "INVARIANT BREACH: malformed/forged JSON synced {synced} headers into LightClient!"
            ));
        }

        // Exercise `load_validator_pubkeys_file` periodically to test real file-backed JSON parser
        // without turning every microsecond iteration into disk I/O.
        if iter_count % 256 == 0 {
            if fs::write(pubkeys_tmp_file, &mutated).is_ok() {
                let _ = load_validator_pubkeys_file(pubkeys_tmp_file);
            }
        }
        Ok(())
    });

    res.map_err(|e| (mutated, e))
}

/// Target 6: FinalityGuard & LightClient adversarial header/QC/equivocation sequences.
fn fuzz_target_finality_lightclient(
    seeds: &GoldenSeeds,
    rng: &mut Xoshiro256StarStar,
) -> Result<(), (Vec<u8>, String)> {
    // Encode the adversarial action schedule into a reproducible byte tape.
    let steps = 4 + rng.next_usize(8);
    let mut tape = vec![0u8; steps * 4];
    rng.fill_bytes(&mut tape);

    let res = run_caught(|| {
        let mut lc = LightClient::new(4).map_err(|e| format!("LightClient::new: {e:?}"))?;
        let mut fg = FinalityGuard::new(4, 64).map_err(|e| format!("FinalityGuard::new: {e:?}"))?;
        fg.set_active_committee((0..4u64).collect());

        let mut max_tip = 0u64;
        for chunk in tape.chunks_exact(4) {
            let op = chunk[0] % 7;
            let arg = chunk[1];
            let was_frozen = lc.is_safety_frozen();

            match op {
                0 => {
                    // Valid header 1 + QC 1 (only advances if height == 0 and not frozen).
                    let h = &seeds.lc_headers[0];
                    let qc = &seeds.lc_qcs[0];
                    let r = lc.verify_and_accept_header(h, qc, &seeds.validator_auth);
                    let _ = fg.check_and_lock_header(h, qc, &seeds.validator_auth);
                    if was_frozen && r.is_ok() {
                        return Err(
                            "INVARIANT BREACH: frozen LightClient accepted header 1!".to_string()
                        );
                    }
                }
                1 => {
                    // Valid header 2 + QC 2 (valid only after header 1, unless frozen).
                    let h = &seeds.lc_headers[1];
                    let qc = &seeds.lc_qcs[1];
                    let r = lc.verify_and_accept_header(h, qc, &seeds.validator_auth);
                    let _ = fg.check_and_lock_header(h, qc, &seeds.validator_auth);
                    if was_frozen && r.is_ok() {
                        return Err(
                            "INVARIANT BREACH: frozen LightClient accepted header 2!".to_string()
                        );
                    }
                }
                2 => {
                    // Forged/mutated header against valid QC 1 -> MUST reject!
                    let mut bad_hdr = seeds.lc_headers[0].clone();
                    bad_hdr.state_root[0] ^= arg.max(1);
                    if lc
                        .verify_and_accept_header(&bad_hdr, &seeds.lc_qcs[0], &seeds.validator_auth)
                        .is_ok()
                    {
                        return Err(
                            "INVARIANT BREACH: LightClient accepted mutated header with mismatched QC!"
                                .to_string(),
                        );
                    }
                }
                3 => {
                    // Valid header with mutated QC signature -> MUST reject when not already locked!
                    let mut bad_qc = seeds.lc_qcs[0].clone();
                    if let Some(sig) = bad_qc.signatures.first_mut() {
                        if let Some(b) = sig.ots_sig_bytes.first_mut() {
                            *b ^= arg.max(1);
                        }
                    }
                    let already_locked = lc.guard().locked_header(1).is_some();
                    let res = lc.verify_and_accept_header(
                        &seeds.lc_headers[0],
                        &bad_qc,
                        &seeds.validator_auth,
                    );
                    if !already_locked && res.is_ok() {
                        return Err(
                            "INVARIANT BREACH: LightClient locked unlocked header with corrupted QC signature!"
                                .to_string(),
                        );
                    }
                    // Also test corrupted QC against an always-unlocked future height -> MUST ALWAYS reject!
                    let mut future_hdr = seeds.lc_headers[1].clone();
                    future_hdr.height = 99;
                    let mut bad_future_qc = bad_qc;
                    bad_future_qc.height = 99;
                    bad_future_qc.header_hash = future_hdr.header_hash();
                    if lc
                        .verify_and_accept_header(&future_hdr, &bad_future_qc, &seeds.validator_auth)
                        .is_ok()
                    {
                        return Err(
                            "INVARIANT BREACH: LightClient accepted future header with corrupted QC!"
                                .to_string(),
                        );
                    }
                }
                4 => {
                    // Conflicting header at height 1 with insufficient/forged QC -> MUST reject!
                    let mut bad_qc = seeds.lc_qcs[0].clone();
                    bad_qc.header_hash = seeds.lc_conflict_header.header_hash();
                    if lc
                        .verify_and_accept_header(
                            &seeds.lc_conflict_header,
                            &bad_qc,
                            &seeds.validator_auth,
                        )
                        .is_ok()
                    {
                        return Err(
                            "INVARIANT BREACH: LightClient accepted conflicting header with forged QC!"
                                .to_string(),
                        );
                    }
                }
                5 => {
                    // Submit real EquivocationProof (single validator equivocation).
                    let proof = FraudProof::Equivocation(seeds.lc_equiv_proof.clone());
                    let _ = lc.apply_fraud_proof(proof.clone(), &seeds.validator_auth);
                    let _ = fg.submit_fraud_proof(proof, &seeds.validator_auth);
                }
                _ => {
                    // Submit mutated EquivocationProof -> MUST NEVER slash or freeze!
                    // (For an already-slashed validator_id, M-06 fast-returns AlreadyProcessed;
                    // for any unslashed validator_id 1..=3, full verification MUST return Err.)
                    let mut bad_eq = seeds.lc_equiv_proof.clone();
                    bad_eq.header_b.state_root[0] ^= arg.max(1);
                    if (arg & 1) == 0 {
                        bad_eq.validator_id = ((arg as u64) % 3) + 1;
                    }
                    let proof = FraudProof::Equivocation(bad_eq);
                    match lc.apply_fraud_proof(proof, &seeds.validator_auth) {
                        Err(_) => {}
                        Ok(FraudAction::AlreadyProcessed) if (arg & 1) == 1 => {}
                        Ok(other) => {
                            return Err(format!(
                                "INVARIANT BREACH: LightClient accepted forged EquivocationProof with action {other:?}!"
                            ));
                        }
                    }
                }
            }

            let cur_tip = lc.tip_height();
            if cur_tip < max_tip {
                return Err(format!(
                    "INVARIANT BREACH: LightClient tip regressed from {max_tip} to {cur_tip}!"
                ));
            }
            max_tip = cur_tip;
        }
        Ok(())
    });

    res.map_err(|e| (tape, e))
}

/// Target 7: DurableKernel + OtsWalStore crash/truncation/bitflip recovery invariants.
fn fuzz_target_persist_crash_recovery(
    fixture: &PersistFuzzFixture,
    rng: &mut Xoshiro256StarStar,
) -> Result<(), (Vec<u8>, String)> {
    let test_wal = rng.next_usize(2) == 0;
    let fault_mode = rng.next_usize(5); // 0=truncate, 1=bitflip, 2=trailing-garbage, 3=delete, 4=random-overwrite
    let fault_seed = rng.next_u64();

    let mut crash_blob = Vec::new();
    let res = run_caught(|| {
        if test_wal {
            let files = copy_clean_dir(&fixture.golden_wal_dir, &fixture.scratch_wal_dir)?;
            let target_file = if rng.next_usize(2) == 0 {
                fixture.scratch_wal_dir.join(NEST_OTS_WAL_FILE)
            } else {
                fixture.scratch_wal_dir.join(NEST_OTS_HWM_FILE)
            };
            if !target_file.exists() && !files.is_empty() {
                return Err("expected golden OtsWalStore files missing".to_string());
            }
            let orig = fs::read(&target_file).map_err(|e| format!("read wal file: {e}"))?;
            let mutated = inject_disk_fault(&orig, fault_mode, fault_seed);
            crash_blob = mutated.clone();
            if fault_mode == 3 {
                let _ = fs::remove_file(&target_file);
            } else {
                fs::write(&target_file, &mutated).map_err(|e| format!("write wal fault: {e}"))?;
            }

            // Reopen OtsWalStore: MUST fail closed OR preserve monotonic next_leaf_index >= 2!
            if let Ok(wal) = OtsWalStore::open_existing(
                &fixture.scratch_wal_dir,
                1,
                fixture.wal_seed,
            ) {
                if wal.next_leaf_index() < 2 {
                    return Err(format!(
                        "INVARIANT BREACH: OtsWalStore rolled back next_leaf_index to {} < 2!",
                        wal.next_leaf_index()
                    ));
                }
            }
        } else {
            let files = copy_clean_dir(&fixture.golden_dk_dir, &fixture.scratch_dk_dir)?;
            if files.is_empty() {
                return Err("expected golden DurableKernel files missing".to_string());
            }
            let idx = rng.next_usize(files.len());
            let target_file = &files[idx];
            let orig = fs::read(target_file).map_err(|e| format!("read dk file: {e}"))?;
            let mutated = inject_disk_fault(&orig, fault_mode, fault_seed);
            crash_blob = mutated.clone();
            if fault_mode == 3 {
                let _ = fs::remove_file(target_file);
            } else {
                fs::write(target_file, &mutated).map_err(|e| format!("write dk fault: {e}"))?;
            }

            // Reopen DurableKernel: MUST fail closed OR preserve exact intact supply/balance conservation!
            if let Ok(dk) = DurableKernel::open_existing(
                &fixture.scratch_dk_dir,
                1,
                fixture.dk_seed,
                [0x42u8; 32],
            ) {
                dk.header()
                    .verify_invariants()
                    .map_err(|e| format!("INVARIANT BREACH: corrupt header passed open_existing: {e:?}"))?;
                if dk.balance_of(AccountId(0)) != Some(fixture.expected_genesis_balance) {
                    return Err(format!(
                        "INVARIANT BREACH: DurableKernel balance drifted after disk fault: {:?}",
                        dk.balance_of(AccountId(0))
                    ));
                }
                if dk.active_accounts() != 1 {
                    return Err(format!(
                        "INVARIANT BREACH: DurableKernel active_accounts drifted to {}",
                        dk.active_accounts()
                    ));
                }
            }
        }
        Ok(())
    });

    res.map_err(|e| (crash_blob, e))
}

fn inject_disk_fault(orig: &[u8], fault_mode: usize, fault_seed: u64) -> Vec<u8> {
    let mut rng = Xoshiro256StarStar::from_seed(fault_seed);
    let mut out = orig.to_vec();
    match fault_mode {
        0 => {
            // Truncation at random offset strictly shorter than orig.
            if !out.is_empty() {
                let cut = rng.next_usize(out.len());
                out.truncate(cut);
            }
        }
        1 => {
            // Single or double bit-flip.
            if !out.is_empty() {
                let idx = rng.next_usize(out.len());
                out[idx] ^= 1u8 << (rng.next_usize(8) as u8);
            }
        }
        2 => {
            // Trailing garbage bytes.
            let extra = 1 + rng.next_usize(16);
            let start = out.len();
            out.resize(start + extra, 0);
            rng.fill_bytes(&mut out[start..]);
        }
        3 => {
            // File deletion (handled by caller).
            out.clear();
        }
        _ => {
            // Overwrite a random slice with interesting integer or random bytes.
            out = rng.mutate_bytes(&out, None);
        }
    }
    out
}

fn save_crash_artifact(
    corpus_dir: Option<&Path>,
    target: &str,
    iter_seed: u64,
    input: &[u8],
) -> Option<PathBuf> {
    let dir = corpus_dir
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("fuzz-corpus"));
    if fs::create_dir_all(&dir).is_err() {
        return None;
    }
    let filename = format!("crash-{target}-{iter_seed:016x}.bin");
    let path = dir.join(filename);
    if fs::write(&path, input).is_ok() {
        Some(path)
    } else {
        None
    }
}

// ============================================================================
// Multi-Core Continuous Runner
// ============================================================================

pub fn run_continuous_fuzzer(cfg: &FuzzConfig) -> Result<FuzzReport, String> {
    let threads = cfg.threads.max(1);
    let duration = Duration::from_secs(cfg.seconds.max(1));
    let seeds = Arc::new(GoldenSeeds::build(cfg.corpus_dir.as_deref()));
    let stop_flag = Arc::new(AtomicBool::new(false));
    let per_target_counts: Arc<[AtomicU64; NUM_FUZZ_TARGETS]> = Arc::new([
        AtomicU64::new(0),
        AtomicU64::new(0),
        AtomicU64::new(0),
        AtomicU64::new(0),
        AtomicU64::new(0),
        AtomicU64::new(0),
        AtomicU64::new(0),
    ]);

    let start = Instant::now();
    let deadline = start + duration;
    let corpus_dir = cfg.corpus_dir.clone();
    let base_seed = cfg.seed;

    let mut handles = Vec::with_capacity(threads);
    for tid in 0..threads {
        let seeds = Arc::clone(&seeds);
        let stop_flag = Arc::clone(&stop_flag);
        let counts = Arc::clone(&per_target_counts);
        let corpus_dir = corpus_dir.clone();
        let thread_seed = SplitMix64::new(
            base_seed ^ ((tid as u64).wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
        )
        .next_u64();

        let handle = thread::Builder::new()
            .name(format!("vernam-fuzz-{tid}"))
            .spawn(move || -> Result<Option<CrashRecord>, String> {
                let mut rng = Xoshiro256StarStar::from_seed(thread_seed);
                let gw_cfg = RpcGatewayConfig::default();
                let mut gw_state = StatelessGatewayState::new(&gw_cfg)
                    .map_err(|e| format!("StatelessGatewayState::new: {e}"))?;
                let fixture = PersistFuzzFixture::new(tid, thread_seed)?;

                let mut local_counts = [0u64; NUM_FUZZ_TARGETS];
                let mut iter: u64 = 0;

                // Always guarantee at least 1 execution of every target (including persist_crash_recovery)
                // even in short smoke runs.
                while !stop_flag.load(Ordering::Relaxed) {
                    if iter >= 16 && (iter & 0x3F) == 0 && Instant::now() >= deadline {
                        break;
                    }

                    let iter_seed = rng.next_u64();
                    let target_idx = if iter < NUM_FUZZ_TARGETS as u64 {
                        iter as usize
                    } else if iter % 512 == 0 {
                        // Disk-backed crash recovery target paced so it executes hundreds of real
                        // fsync/corruption trials per run without stalling in-memory throughput.
                        6
                    } else if iter % 64 == 0 {
                        // Multi-step WOTS+ FinalityGuard & LightClient state-machine sequences.
                        5
                    } else {
                        (iter as usize) % 5
                    };

                    let step_res = match target_idx {
                        0 => fuzz_target_wire_vrm3(&seeds, &mut rng),
                        1 => fuzz_target_consensus_codecs(&seeds, &mut rng),
                        2 => fuzz_target_ots_tx_certs(&seeds, &mut rng),
                        3 => fuzz_target_mpc_vca_vsw(&seeds, &mut rng),
                        4 => fuzz_target_json_http_wire(
                            &seeds,
                            &mut rng,
                            &mut gw_state,
                            &fixture.pubkeys_tmp_file,
                            iter,
                        ),
                        5 => fuzz_target_finality_lightclient(&seeds, &mut rng),
                        _ => fuzz_target_persist_crash_recovery(&fixture, &mut rng),
                    };

                    local_counts[target_idx] += 1;
                    iter += 1;

                    if let Err((crashing_input, reason)) = step_res {
                        stop_flag.store(true, Ordering::Release);
                        let crash_file = save_crash_artifact(
                            corpus_dir.as_deref(),
                            TARGET_NAMES[target_idx],
                            iter_seed,
                            &crashing_input,
                        );
                        for i in 0..NUM_FUZZ_TARGETS {
                            counts[i].fetch_add(local_counts[i], Ordering::Relaxed);
                        }
                        return Ok(Some(CrashRecord {
                            target: TARGET_NAMES[target_idx],
                            iter_seed,
                            reason,
                            crash_file,
                        }));
                    }
                }

                for i in 0..NUM_FUZZ_TARGETS {
                    counts[i].fetch_add(local_counts[i], Ordering::Relaxed);
                }
                Ok(None)
            })
            .map_err(|e| format!("spawn fuzzer thread {tid}: {e}"))?;
        handles.push(handle);
    }

    let mut crashes = Vec::new();
    for handle in handles {
        let worker_res = handle
            .join()
            .map_err(|_| "fuzzer worker thread panicked unexpectedly".to_string())??;
        if let Some(crash) = worker_res {
            crashes.push(crash);
        }
    }

    let elapsed_secs = start.elapsed().as_secs_f64().max(1e-6);
    let mut per_target = [0u64; NUM_FUZZ_TARGETS];
    let mut total_execs = 0u64;
    for i in 0..NUM_FUZZ_TARGETS {
        per_target[i] = per_target_counts[i].load(Ordering::Acquire);
        total_execs += per_target[i];
    }

    Ok(FuzzReport {
        total_execs,
        per_target,
        elapsed_secs,
        execs_per_sec: (total_execs as f64) / elapsed_secs,
        seed: cfg.seed,
        threads,
        crashes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_continuous_fuzzer_smoke_zero_panics() {
        let cfg = FuzzConfig {
            seconds: 2,
            threads: 4,
            seed: 0x5652_4E4D_0000_0062,
            corpus_dir: None,
        };
        let report = run_continuous_fuzzer(&cfg).expect("continuous fuzzer smoke run");
        assert!(
            report.crashes.is_empty(),
            "continuous fuzzer detected crashes:\n{}",
            report.format_summary()
        );
        assert!(
            report.total_execs >= 1_000,
            "expected >= 1,000 smoke executions in 2s, got {}",
            report.total_execs
        );
        for i in 0..NUM_FUZZ_TARGETS {
            assert!(
                report.per_target[i] > 0,
                "target {} executed 0 times!",
                TARGET_NAMES[i]
            );
        }
    }
}
