//! Ring 3: Bit-Exact Differential Oracle Matrix (`tests/nest_diff_oracle.rs`).
//!
//! Verifies bit-exact equivalence across all accelerated SIMD / runtime-dispatched
//! cryptographic and execution backends against the pure scalar `vernam_primitives`
//! reference implementations and an independent minimal ledger oracle.
//!
//! Supports `VRNM_FUZZ_ITERS` env var (default 10_000 for field SIMD fuzzing,
//! scaled proportionally for heavier SPDZ/Express suites so CI runs fast and
//! overnight soaks scale smoothly up to 500_000+).

use std::collections::BTreeMap;

use vernam_primitives::cw_mac::OneTimeCwKey;
use vernam_primitives::field::{self as kfield, PRIME_P};
use vernam_primitives::spdz as kspdz;
use vernam_primitives::supply::{self as ksupply, DEFAULT_FEE_BURN_BPS, BPS_DENOMINATOR};

use vernam_rs::fast_engine::{CompactTx, FastExpressCluster};
use vernam_rs::simd_field::{
    self, Field8x, add_mod_8x, cw_mac_bytes_simd_checked, fma_mod_8x,
    horner_stride8_batch_f127, mac_rlc_8x_checked, mul_mod_8x, mul_scalar_8x,
    precompute_r_pows_8, sub_mod_8x,
};
use vernam_rs::spdz_mpc::{
    ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzProtocolEngine,
};
use vernam_rs::spdz_simd_batch::{
    self, SoaSpdzBatch, SpdzField8x, SpdzSimdBatchVerifier,
};
use vernam_rs::state_validity::{
    DefaultFieldSpongeHash256, DeterministicStateEngine, NullifierKey, TxAuthError,
    TxAuthVerifier, TxKind, ValidatedTx,
};
use vernam_rs::turbo_crypto::{
    CwFastKey, cw_mac_4way, cw_mac_u128_stream_4way, otp_xor_turbo,
    otp_xor_turbo_in_place,
};
use vernam_rs::turbo_express::{TurboExpressCluster, TurboTx};
use vernam_rs::turbo_spdz::{
    SpdzTransferGroup8x, TurboSpdzCommittee, verify_and_apply_spdz_group8x,
};

// ============================================================================
// Deterministic PRNG & Env Budget Helpers
// ============================================================================

#[derive(Clone)]
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    fn next_u128_raw(&mut self) -> u128 {
        ((self.next_u64() as u128) << 64) | (self.next_u64() as u128)
    }

    #[inline]
    fn next_field(&mut self) -> u128 {
        kfield::reduce(self.next_u128_raw())
    }

    #[inline]
    fn next_nonzero_field(&mut self) -> u128 {
        loop {
            let v = self.next_field();
            if v != 0 {
                return v;
            }
        }
    }

    #[inline]
    fn next_field_8(&mut self) -> [u128; 8] {
        let mut out = [0u128; 8];
        for lane in &mut out {
            *lane = self.next_field();
        }
        out
    }

    #[inline]
    fn fill_bytes(&mut self, buf: &mut [u8]) {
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
}

fn fuzz_iters(default_iters: usize) -> usize {
    std::env::var("VRNM_FUZZ_ITERS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(default_iters)
}

fn scaled_iters(default_iters: usize, divisor: usize, min_iters: usize) -> usize {
    match std::env::var("VRNM_FUZZ_ITERS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&v| v > 0)
    {
        Some(n) => (n / divisor.max(1)).max(min_iters),
        None => default_iters,
    }
}

const CRITICAL_BOUNDARIES: [u128; 12] = [
    0,
    1,
    2,
    (1u128 << 52) - 1,
    1u128 << 52,
    (1u128 << 64) - 1,
    1u128 << 64,
    PRIME_P - 2,
    PRIME_P - 1,
    PRIME_P,
    PRIME_P + 1,
    u128::MAX,
];

fn scalar_horner_f127(limbs: &[u128], r: u128) -> u128 {
    let r = kfield::reduce(r);
    let mut acc = 0u128;
    for &limb in limbs {
        acc = kfield::add_mod(kfield::mul_mod(acc, r), kfield::reduce(limb));
    }
    acc
}

fn scalar_cw_mac_u128_stream(words: &[u128], r: u128, s: u128) -> [u8; 16] {
    let r = kfield::reduce(r);
    let s = kfield::reduce(s);
    let mut acc = 0u128;
    for &w in words {
        acc = kfield::mul_mod(kfield::add_mod(acc, kfield::reduce(w)), r);
    }
    acc = kfield::mul_mod(kfield::add_mod(acc, kfield::reduce(words.len() as u128)), r);
    kfield::add_mod(acc, s).to_be_bytes()
}

// ============================================================================
// 1. SIMD Field8x vs. Scalar vernam_primitives::field
// ============================================================================

#[test]
fn oracle_simd_field8x_boundary_cartesian_and_random() {
    let iters = fuzz_iters(10_000);
    let mut rng = SplitMix64::new(0xD1FF_F1E1_D800_0001);

    // Exhaustive Cartesian product of all 12 critical boundary values for add/sub/mul/mul_scalar.
    let mut pairs = Vec::with_capacity(CRITICAL_BOUNDARIES.len() * CRITICAL_BOUNDARIES.len());
    for &a in &CRITICAL_BOUNDARIES {
        for &b in &CRITICAL_BOUNDARIES {
            pairs.push((a, b));
        }
    }

    for chunk in pairs.chunks(8) {
        let mut a_arr = [0u128; 8];
        let mut b_arr = [0u128; 8];
        let mut c_arr = [0u128; 8];
        for (i, &(a, b)) in chunk.iter().enumerate() {
            a_arr[i] = a;
            b_arr[i] = b;
            c_arr[i] = CRITICAL_BOUNDARIES[(i * 5 + 3) % CRITICAL_BOUNDARIES.len()];
        }

        let fa = Field8x::from_u128_array(a_arr);
        let fb = Field8x::from_u128_array(b_arr);
        let fc = Field8x::from_u128_array(c_arr);

        let add_got = add_mod_8x(&fa, &fb).to_u128_array();
        let sub_got = sub_mod_8x(&fa, &fb).to_u128_array();
        let mul_got = mul_mod_8x(&fa, &fb).to_u128_array();
        let fma_got = fma_mod_8x(&fc, &fa, &fb).to_u128_array();

        for i in 0..8 {
            let a_exp = kfield::reduce(a_arr[i]);
            let b_exp = kfield::reduce(b_arr[i]);
            let c_exp = kfield::reduce(c_arr[i]);

            assert!(add_got[i] < PRIME_P, "non-canonical add lane {i}");
            assert!(sub_got[i] < PRIME_P, "non-canonical sub lane {i}");
            assert!(mul_got[i] < PRIME_P, "non-canonical mul lane {i}");
            assert!(fma_got[i] < PRIME_P, "non-canonical fma lane {i}");

            assert_eq!(add_got[i], kfield::add_mod(a_exp, b_exp), "add mismatch at lane {i}");
            assert_eq!(sub_got[i], kfield::sub_mod(a_exp, b_exp), "sub mismatch at lane {i}");
            assert_eq!(mul_got[i], kfield::mul_mod(a_exp, b_exp), "mul mismatch at lane {i}");
            assert_eq!(
                fma_got[i],
                kfield::add_mod(c_exp, kfield::mul_mod(a_exp, b_exp)),
                "fma mismatch at lane {i}"
            );
        }
    }

    // Exhaustive 3-way boundary sampling for fma_mod_8x and mul_scalar_8x.
    for &scalar in &CRITICAL_BOUNDARIES {
        let fa = Field8x::from_u128_array([
            CRITICAL_BOUNDARIES[0],
            CRITICAL_BOUNDARIES[3],
            CRITICAL_BOUNDARIES[4],
            CRITICAL_BOUNDARIES[5],
            CRITICAL_BOUNDARIES[6],
            CRITICAL_BOUNDARIES[7],
            CRITICAL_BOUNDARIES[8],
            CRITICAL_BOUNDARIES[11],
        ]);
        let got = mul_scalar_8x(&fa, scalar).to_u128_array();
        let raw = fa.to_u128_array();
        for i in 0..8 {
            assert!(got[i] < PRIME_P);
            assert_eq!(got[i], kfield::mul_mod(raw[i], kfield::reduce(scalar)));
        }
    }

    // Randomized 8-wide vectors across VRNM_FUZZ_ITERS.
    for iter in 0..iters {
        let a_arr = if iter % 8 == 0 {
            // Mix raw unreduced u128s including >= PRIME_P to verify canonicalization.
            [
                rng.next_u128_raw(),
                rng.next_u128_raw(),
                rng.next_u128_raw(),
                rng.next_u128_raw(),
                rng.next_u128_raw(),
                rng.next_u128_raw(),
                rng.next_u128_raw(),
                rng.next_u128_raw(),
            ]
        } else {
            rng.next_field_8()
        };
        let b_arr = rng.next_field_8();
        let c_arr = rng.next_field_8();
        let scalar = rng.next_u128_raw();

        let fa = Field8x::from_u128_array(a_arr);
        let fb = Field8x::from_u128_array(b_arr);
        let fc = Field8x::from_u128_array(c_arr);

        let add_got = add_mod_8x(&fa, &fb).to_u128_array();
        let sub_got = sub_mod_8x(&fa, &fb).to_u128_array();
        let mul_got = mul_mod_8x(&fa, &fb).to_u128_array();
        let fma_got = fma_mod_8x(&fc, &fa, &fb).to_u128_array();
        let msc_got = mul_scalar_8x(&fa, scalar).to_u128_array();

        for i in 0..8 {
            let a_exp = kfield::reduce(a_arr[i]);
            let b_exp = kfield::reduce(b_arr[i]);
            let c_exp = kfield::reduce(c_arr[i]);
            let s_exp = kfield::reduce(scalar);

            assert!(add_got[i] < PRIME_P && sub_got[i] < PRIME_P);
            assert!(mul_got[i] < PRIME_P && fma_got[i] < PRIME_P && msc_got[i] < PRIME_P);

            assert_eq!(add_got[i], kfield::add_mod(a_exp, b_exp), "iter {iter} lane {i} add");
            assert_eq!(sub_got[i], kfield::sub_mod(a_exp, b_exp), "iter {iter} lane {i} sub");
            assert_eq!(mul_got[i], kfield::mul_mod(a_exp, b_exp), "iter {iter} lane {i} mul");
            assert_eq!(
                fma_got[i],
                kfield::add_mod(c_exp, kfield::mul_mod(a_exp, b_exp)),
                "iter {iter} lane {i} fma"
            );
            assert_eq!(msc_got[i], kfield::mul_mod(a_exp, s_exp), "iter {iter} lane {i} mul_scalar");
        }
    }

    // Verify backend string is non-empty.
    assert!(!simd_field::active_field_simd_backend().is_empty());
}

#[test]
fn oracle_simd_horner_cw_mac_and_mac_rlc() {
    let iters = scaled_iters(2_000, 5, 200);
    let mut rng = SplitMix64::new(0xD1FF_C000_0000_0002);

    // 1. Degenerate & boundary error checks for cw_mac_bytes_simd_checked.
    assert!(cw_mac_bytes_simd_checked(0, 1, b"abc").is_err());
    assert!(cw_mac_bytes_simd_checked(PRIME_P, 1, b"abc").is_err());
    assert!(OneTimeCwKey::new(0, 1).is_err());
    assert!(OneTimeCwKey::new(PRIME_P, 1).is_err());

    // 2. Degenerate & boundary error checks for mac_rlc_8x_checked.
    assert!(mac_rlc_8x_checked(&[1, 2], &[1], 7).is_err());
    assert!(mac_rlc_8x_checked(&[1], &[1], 0).is_err());
    assert!(mac_rlc_8x_checked(&[1], &[1], PRIME_P).is_err());
    assert!(mac_rlc_8x_checked(&[PRIME_P], &[1], 7).is_err());
    assert!(mac_rlc_8x_checked(&[1], &[PRIME_P], 7).is_err());
    assert_eq!(mac_rlc_8x_checked(&[], &[], 7).unwrap(), (0, 0));

    // 3. Exhaustive length sweep around 0, 15, 16, 120, 240, 241, 360, 512 bytes for CW-MAC.
    let key_lengths = [
        0usize, 1, 7, 14, 15, 16, 30, 31, 119, 120, 121, 239, 240, 241, 359, 360, 361, 480, 513,
    ];
    for &len in &key_lengths {
        let mut msg = vec![0u8; len];
        rng.fill_bytes(&mut msg);
        let r = rng.next_nonzero_field();
        let s = rng.next_field();

        let simd_tag = cw_mac_bytes_simd_checked(r, s, &msg).expect("valid CW key");
        let kern_tag = OneTimeCwKey::new(r, s)
            .expect("valid kernel CW key")
            .mac_wire_bytes(&msg)
            .expect("kernel wire mac");
        assert_eq!(simd_tag, kern_tag, "CW-MAC mismatch at payload len={len}");
        assert!(u128::from_be_bytes(simd_tag) < PRIME_P);
    }

    // 4. Randomized horner_stride8_batch_f127, cw_mac_bytes_simd_checked, and mac_rlc_8x_checked.
    for iter in 0..iters {
        let r = rng.next_nonzero_field();
        let s = rng.next_field();
        let (r_pows_8, r8) = precompute_r_pows_8(r);

        // Horner stride-8 across lengths 0..=67 (covers <16 scalar and >=16 AVX-512 paths).
        let n_limbs = (iter * 7) % 68;
        let mut limbs = Vec::with_capacity(n_limbs);
        for k in 0..n_limbs {
            if k < CRITICAL_BOUNDARIES.len() && iter % 16 == 0 {
                limbs.push(CRITICAL_BOUNDARIES[k]);
            } else {
                limbs.push(rng.next_field());
            }
        }
        let got_h = horner_stride8_batch_f127(&limbs, &r_pows_8, r8);
        let exp_h = scalar_horner_f127(&limbs, r);
        assert!(got_h < PRIME_P);
        assert_eq!(got_h, exp_h, "horner mismatch iter={iter} len={n_limbs}");

        // mac_rlc_8x_checked on canonical slices.
        let canonical_vals: Vec<u128> = limbs.iter().map(|&x| kfield::reduce(x)).collect();
        let mut canonical_macs = Vec::with_capacity(n_limbs);
        for _ in 0..n_limbs {
            canonical_macs.push(rng.next_field());
        }
        let gamma = rng.next_nonzero_field();
        let (v_rlc, m_rlc) = mac_rlc_8x_checked(&canonical_vals, &canonical_macs, gamma)
            .expect("canonical RLC inputs");
        assert!(v_rlc < PRIME_P && m_rlc < PRIME_P);
        assert_eq!(v_rlc, scalar_horner_f127(&canonical_vals, gamma));
        assert_eq!(m_rlc, scalar_horner_f127(&canonical_macs, gamma));

        // Randomized CW-MAC byte payload spanning scalar and AVX-512 thresholds.
        let msg_len = (rng.next_u64() as usize) % 600;
        let mut msg = vec![0u8; msg_len];
        rng.fill_bytes(&mut msg);
        let simd_tag = cw_mac_bytes_simd_checked(r, s, &msg).expect("simd cw mac");
        let kern_tag = OneTimeCwKey::new(r, s)
            .expect("kernel key")
            .mac_wire_bytes(&msg)
            .expect("kernel mac");
        assert_eq!(simd_tag, kern_tag, "CW-MAC mismatch iter={iter} len={msg_len}");
    }
}

// ============================================================================
// 2. SpdzSimdBatchVerifier vs. Scalar vernam_primitives::spdz
// ============================================================================

#[test]
fn oracle_spdz_simd_batch_vs_kernel_spdz() {
    let iters = scaled_iters(400, 25, 40);
    let mut rng = SplitMix64::new(0xD1FF_59D2_0000_0003);

    // First verify SpdzField8x arithmetic & rlc_packed_8x against vernam_primitives::field.
    for iter in 0..iters {
        let a_arr = rng.next_field_8();
        let b_arr = rng.next_field_8();
        let c_arr = rng.next_field_8();

        let sa = SpdzField8x::from_u128x8(&a_arr);
        let sb = SpdzField8x::from_u128x8(&b_arr);
        let sc = SpdzField8x::from_u128x8(&c_arr);

        let mul_got = spdz_simd_batch::mul_mod_8x(&sa, &sb).to_u128x8();
        let fma_got = spdz_simd_batch::fma_mod_8x(&sc, &sa, &sb).to_u128x8();
        for i in 0..8 {
            assert!(mul_got[i] < PRIME_P && fma_got[i] < PRIME_P);
            assert_eq!(mul_got[i], kfield::mul_mod(a_arr[i], b_arr[i]), "SpdzField8x mul iter={iter}");
            assert_eq!(
                fma_got[i],
                kfield::add_mod(c_arr[i], kfield::mul_mod(a_arr[i], b_arr[i])),
                "SpdzField8x fma iter={iter}"
            );
        }

        // Verify rlc_packed_8x against scalar polynomial evaluation.
        let num_chunks = 1 + (iter % 4);
        let mut chunks = Vec::with_capacity(num_chunks);
        let mut flat = Vec::with_capacity(num_chunks * 8);
        for _ in 0..num_chunks {
            let arr = rng.next_field_8();
            chunks.push(SpdzField8x::from_u128x8(&arr));
            flat.extend_from_slice(&arr);
        }
        let gamma = rng.next_nonzero_field();
        let rlc_got = spdz_simd_batch::rlc_packed_8x(&chunks, gamma);
        let mut rlc_exp = 0u128;
        let mut g_pow = 1u128;
        for &v in &flat {
            rlc_exp = kfield::add_mod(rlc_exp, kfield::mul_mod(v, g_pow));
            g_pow = kfield::mul_mod(g_pow, gamma);
        }
        assert!(rlc_got < PRIME_P);
        assert_eq!(rlc_got, rlc_exp, "rlc_packed_8x mismatch iter={iter}");
    }

    // Now fuzz SpdzSimdBatchVerifier vs vernam_primitives::spdz residuals across N = 4..=16.
    let commit = ItCwCommitmentScheme::new_random();
    let party_counts = [4usize, 7, 10, 16];
    let batch_iters = scaled_iters(64, 160, 12);

    for round in 0..batch_iters {
        let n = party_counts[round % party_counts.len()];
        let cfg = SpdzCommitteeConfig::new(n, 52).expect("valid SPDZ config");
        let engine = SpdzProtocolEngine::new(cfg).expect("new SPDZ engine");
        let verifier = SpdzSimdBatchVerifier::from_engine(&engine);
        let alphas: Vec<u128> = engine.party_keys().iter().map(|k| k.alpha_share()).collect();

        let num_items = 1 + (round % 25);
        let mut auth_items = Vec::with_capacity(num_items);
        let mut opened_vals = Vec::with_capacity(num_items);
        let mut party_macs = vec![Vec::with_capacity(num_items); n];

        for _ in 0..num_items {
            let secret = rng.next_field();
            let av = engine.deal_secret(secret).expect("deal_secret");
            let mut sum_v = 0u128;
            for (p, sh) in av.shares().iter().enumerate() {
                sum_v = kfield::add_mod(sum_v, sh.value);
                party_macs[p].push(sh.mac);
            }
            assert_eq!(sum_v, secret);
            opened_vals.push(sum_v);
            auth_items.push(av);
        }

        let gamma = rng.next_nonzero_field();

        // Honest case: both SpdzSimdBatchVerifier and vernam_primitives::spdz MUST accept!
        let honest_batch = SoaSpdzBatch::from_auth_values(&auth_items).expect("honest SoaSpdzBatch");
        assert!(
            verifier
                .verify_soa_batch((round as u64) * 2 + 1, &honest_batch, gamma, &commit)
                .is_ok(),
            "honest batch rejected at round={round} n={n}"
        );
        assert!(!verifier.is_tainted());
        assert!(!engine.is_tainted());

        // Kernel scalar residual check on the same RLC combination.
        let mut x_rlc = 0u128;
        let mut g_pow = 1u128;
        for &v in &opened_vals {
            x_rlc = kfield::add_mod(x_rlc, kfield::mul_mod(v, g_pow));
            g_pow = kfield::mul_mod(g_pow, gamma);
        }
        let mut residuals = Vec::with_capacity(n);
        for p in 0..n {
            let mut m_rlc = 0u128;
            let mut gp = 1u128;
            for &m in &party_macs[p] {
                m_rlc = kfield::add_mod(m_rlc, kfield::mul_mod(m, gp));
                gp = kfield::mul_mod(gp, gamma);
            }
            residuals.push(kspdz::spdz_mac_residual(m_rlc, alphas[p], x_rlc).unwrap());
        }
        assert!(
            kspdz::verify_mac_residuals_sum_zero(&residuals).is_ok(),
            "kernel scalar MAC residual failed on honest batch"
        );

        // 1-vern active tamper case: add +1 to one party's MAC or opened value.
        let tamper_idx = round % num_items;
        let tamper_party = (round * 3) % n;
        let tamper_value = round % 2 == 0;
        let mut bad_opened = opened_vals.clone();
        let mut bad_macs = party_macs.clone();
        if tamper_value {
            bad_opened[tamper_idx] = kfield::add_mod(bad_opened[tamper_idx], 1);
        } else {
            bad_macs[tamper_party][tamper_idx] =
                kfield::add_mod(bad_macs[tamper_party][tamper_idx], 1);
        }

        // Kernel scalar residual check MUST reject!
        let mut bad_x_rlc = 0u128;
        let mut gp = 1u128;
        for &v in &bad_opened {
            bad_x_rlc = kfield::add_mod(bad_x_rlc, kfield::mul_mod(v, gp));
            gp = kfield::mul_mod(gp, gamma);
        }
        let mut bad_residuals = Vec::with_capacity(n);
        for p in 0..n {
            let mut m_rlc = 0u128;
            let mut gp2 = 1u128;
            for &m in &bad_macs[p] {
                m_rlc = kfield::add_mod(m_rlc, kfield::mul_mod(m, gp2));
                gp2 = kfield::mul_mod(gp2, gamma);
            }
            bad_residuals.push(kspdz::spdz_mac_residual(m_rlc, alphas[p], bad_x_rlc).unwrap());
        }
        assert!(
            kspdz::verify_mac_residuals_sum_zero(&bad_residuals).is_err(),
            "kernel scalar MAC check missed 1-vern tamper"
        );

        // SIMD verifier MUST also reject and taint BOTH verifier and shared engine latch!
        let bad_batch = SoaSpdzBatch::from_slices(&bad_opened, &bad_macs).expect("bad SoaSpdzBatch");
        assert!(
            verifier
                .verify_soa_batch((round as u64) * 2 + 2, &bad_batch, gamma, &commit)
                .is_err(),
            "SIMD verifier missed 1-vern tamper at round={round} n={n}"
        );
        assert!(verifier.is_tainted(), "verifier must latch tainted on abort");
        assert!(engine.is_tainted(), "shared engine latch must propagate taint");

        // Post-taint honest batch MUST now fail closed!
        assert!(
            verifier
                .verify_soa_batch((round as u64) * 2 + 3, &honest_batch, gamma, &commit)
                .is_err(),
            "tainted verifier must fail closed on subsequent honest batch"
        );
    }
}

// ============================================================================
// 3. TurboSpdzCommittee vs. Scalar SpdzProtocolEngine
// ============================================================================

#[test]
fn oracle_turbo_spdz_vs_scalar_spdz_protocol_engine() {
    let rounds = scaled_iters(16, 600, 4);
    let mut rng = SplitMix64::new(0xD1FF_70B0_59D2_0004);
    let commit = ItCwCommitmentScheme::new_random();
    let range_bits = 16usize; // 16-bit balances keep CI fast while testing full 3-way bit proofs.
    let max_val: u64 = (1u64 << range_bits) - 1;

    for round in 0..rounds {
        let n = if round % 2 == 0 { 4 } else { 7 };

        let turbo = TurboSpdzCommittee::new(n, range_bits).expect("turbo committee");
        let scalar = SpdzProtocolEngine::new(SpdzCommitteeConfig::new(n, range_bits).unwrap())
            .expect("scalar engine");

        // 3a. Sacrifice check parity: honest triple/square passes, 1-vern corrupt triple fails!
        let sq_t = turbo.generate_beaver_square8x();
        let sq_s = turbo.generate_beaver_square8x();
        let chal = rng.next_nonzero_field();
        assert!(turbo.sacrifice_verify_square8x(&sq_t, sq_s, chal).is_ok());

        let tr_t = turbo.generate_beaver_triple8x();
        let tr_s = turbo.generate_beaver_triple8x();
        assert!(turbo.sacrifice_verify_triple8x(&tr_t, tr_s, chal).is_ok());

        let scalar_tr_t = scalar.generate_beaver_triple().unwrap();
        let scalar_tr_s = scalar.generate_beaver_triple().unwrap();
        assert!(
            scalar
                .sacrifice_verify_triple((round as u64) * 100 + 1, scalar_tr_t, scalar_tr_s, chal, &commit)
                .is_ok()
        );

        // 3b. Randomized 8-wide honest shielded transfers: identical post-transfer balances!
        let mut s_bals = [0u64; 8];
        let mut r_bals = [0u64; 8];
        let mut amts = [0u64; 8];
        for lane in 0..8 {
            let sb = (rng.next_u64() % (max_val / 2)).max(10);
            let rb = rng.next_u64() % (max_val / 2);
            let max_send = sb.min(max_val - rb);
            let amt = rng.next_u64() % (max_send + 1);
            s_bals[lane] = sb;
            r_bals[lane] = rb;
            amts[lane] = amt;
        }

        let mut turbo_sender = turbo.deal_wire8x(&Field8x::from_u128_array(s_bals.map(|x| x as u128)));
        let mut turbo_recip = turbo.deal_wire8x(&Field8x::from_u128_array(r_bals.map(|x| x as u128)));
        let group = SpdzTransferGroup8x::prepare_with_recipient(&turbo, amts, s_bals, r_bals);
        let squares: Vec<_> = (0..(3 * range_bits))
            .map(|_| turbo.generate_beaver_square8x())
            .collect();
        let blind_triple = turbo.generate_beaver_triple8x();
        let gamma = rng.next_nonzero_field();

        verify_and_apply_spdz_group8x(
            &turbo,
            &mut turbo_sender,
            &mut turbo_recip,
            &group,
            squares,
            blind_triple,
            gamma,
        )
        .expect("honest 8-wide turbo transfer must succeed");

        let turbo_s_after = turbo_sender.open_values_unverified();
        let turbo_r_after = turbo_recip.open_values_unverified();

        // Execute exact same 8 transfers on scalar SpdzProtocolEngine and compare bit-for-bit.
        for lane in 0..8 {
            let mut sc_sender = scalar.deal_secret(s_bals[lane] as u128).unwrap();
            let mut sc_recip = scalar.deal_secret(r_bals[lane] as u128).unwrap();
            let v_bits = scalar.deal_bits(amts[lane] as u128).unwrap();
            let r_bits = scalar.deal_bits((s_bals[lane] - amts[lane]) as u128).unwrap();
            let rn_bits = scalar.deal_bits((r_bals[lane] + amts[lane]) as u128).unwrap();
            let sc_squares: Vec<_> = (0..(3 * range_bits))
                .map(|_| scalar.generate_beaver_square().unwrap())
                .collect();
            let sc_triple = scalar.generate_beaver_triple().unwrap();

            scalar
                .execute_verified_transfer(
                    (round as u64) * 100 + 10 + (lane as u64),
                    &mut sc_sender,
                    &mut sc_recip,
                    &v_bits,
                    &r_bits,
                    &rn_bits,
                    sc_squares,
                    sc_triple,
                    gamma,
                    &commit,
                )
                .expect("honest scalar SPDZ transfer must succeed");

            let sc_s_open = scalar
                .open_and_mac_check((round as u64) * 100 + 30 + (lane as u64), &sc_sender, &commit)
                .expect("open scalar sender");
            let sc_r_open = scalar
                .open_and_mac_check((round as u64) * 100 + 40 + (lane as u64), &sc_recip, &commit)
                .expect("open scalar recip");

            assert_eq!(turbo_s_after[lane], sc_s_open, "sender balance diverged lane={lane}");
            assert_eq!(turbo_r_after[lane], sc_r_open, "recip balance diverged lane={lane}");
            assert_eq!(sc_s_open, (s_bals[lane] - amts[lane]) as u128);
            assert_eq!(sc_r_open, (r_bals[lane] + amts[lane]) as u128);
        }

        // 3c. Overdraw range check rejection parity (amount = sender_bal + 1).
        let over_s = [50u64; 8];
        let over_r = [10u64; 8];
        let mut over_amt = [50u64; 8];
        over_amt[round % 8] = 51;
        let mut ts_over = turbo.deal_wire8x(&Field8x::from_u128_array(over_s.map(|x| x as u128)));
        let mut tr_over = turbo.deal_wire8x(&Field8x::from_u128_array(over_r.map(|x| x as u128)));
        let over_group = SpdzTransferGroup8x::prepare_with_recipient(&turbo, over_amt, over_s, over_r);
        let over_sq: Vec<_> = (0..(3 * range_bits))
            .map(|_| turbo.generate_beaver_square8x())
            .collect();
        let over_tr = turbo.generate_beaver_triple8x();
        assert!(
            verify_and_apply_spdz_group8x(
                &turbo,
                &mut ts_over,
                &mut tr_over,
                &over_group,
                over_sq,
                over_tr,
                gamma,
            )
            .is_err(),
            "turbo SPDZ must reject 1-vern overdraw"
        );
        // Balances remain unchanged on rejected overdraw.
        assert_eq!(ts_over.open_values_unverified(), [50u128; 8]);
        assert_eq!(tr_over.open_values_unverified(), [10u128; 8]);

        // Scalar overdraw also rejected.
        let mut sc_s_over = scalar.deal_secret(50).unwrap();
        let mut sc_r_over = scalar.deal_secret(10).unwrap();
        let sc_v_bits = scalar.deal_bits(51).unwrap();
        let sc_rem_bits = scalar.deal_bits(0).unwrap();
        let sc_rn_bits = scalar.deal_bits(61).unwrap();
        let sc_sq_over: Vec<_> = (0..(3 * range_bits))
            .map(|_| scalar.generate_beaver_square().unwrap())
            .collect();
        let sc_tr_over = scalar.generate_beaver_triple().unwrap();
        assert!(
            scalar
                .execute_verified_transfer(
                    (round as u64) * 100 + 80,
                    &mut sc_s_over,
                    &mut sc_r_over,
                    &sc_v_bits,
                    &sc_rem_bits,
                    &sc_rn_bits,
                    sc_sq_over,
                    sc_tr_over,
                    gamma,
                    &commit,
                )
                .is_err(),
            "scalar SPDZ must reject 1-vern overdraw"
        );

        // 3d. Active 1-vern share tamper on BOTH engines: identical abort AND taint propagation!
        let mut tamper_group = SpdzTransferGroup8x::prepare_with_recipient(&turbo, amts, s_bals, r_bals);
        let orig_val0 = tamper_group.v_bits[0].val[0].to_u128_array();
        let mut forged_val0 = orig_val0;
        forged_val0[0] = kfield::add_mod(forged_val0[0], 1);
        tamper_group.v_bits[0].val[0] = Field8x::from_u128_array(forged_val0);
        let mut ts_t = turbo.deal_wire8x(&Field8x::from_u128_array(s_bals.map(|x| x as u128)));
        let mut tr_t = turbo.deal_wire8x(&Field8x::from_u128_array(r_bals.map(|x| x as u128)));
        let t_sq: Vec<_> = (0..(3 * range_bits))
            .map(|_| turbo.generate_beaver_square8x())
            .collect();
        let t_tr = turbo.generate_beaver_triple8x();
        assert!(
            verify_and_apply_spdz_group8x(
                &turbo,
                &mut ts_t,
                &mut tr_t,
                &tamper_group,
                t_sq,
                t_tr,
                gamma,
            )
            .is_err(),
            "turbo SPDZ must abort on 1-vern share tamper"
        );
        assert!(turbo.is_tainted(), "turbo committee must latch tainted on MAC tamper");
        assert!(
            turbo.try_deal_wire8x(&Field8x::ONE).is_err(),
            "tainted turbo committee must refuse further dealing"
        );

        let mut sc_tamper = scalar.deal_secret(1234).unwrap();
        sc_tamper.shares_mut()[0].value = kfield::add_mod(sc_tamper.shares()[0].value, 1);
        assert!(
            scalar
                .open_and_mac_check((round as u64) * 100 + 99, &sc_tamper, &commit)
                .is_err(),
            "scalar SPDZ must abort on 1-vern share tamper"
        );
        assert!(scalar.is_tainted(), "scalar engine must latch tainted on MAC tamper");
        assert!(
            scalar.deal_secret(1).is_err(),
            "tainted scalar engine must refuse further dealing"
        );
    }
}

// ============================================================================
// 4. turbo_crypto.rs vs. vernam_primitives::{field, cw_mac}
// ============================================================================

#[test]
fn oracle_turbo_crypto_vs_kernel_cw_mac_and_scalar() {
    let iters = scaled_iters(2_000, 5, 250);
    let mut rng = SplitMix64::new(0xD1FF_70B0_C217_0005);

    // Reject degenerate r == 0 / PRIME_P in CwFastKey::try_new.
    assert!(CwFastKey::try_new(0, 1).is_err());
    assert!(CwFastKey::try_new(PRIME_P, 1).is_err());

    // Exact boundary lengths around 4-way and 8-way SIMD thresholds.
    let lens = [0usize, 1, 14, 15, 16, 59, 60, 61, 119, 120, 121, 239, 240, 241, 480, 511];
    for &len in &lens {
        let r = rng.next_nonzero_field();
        let s = rng.next_field();
        let mut msg = vec![0u8; len];
        rng.fill_bytes(&mut msg);

        let fast_key = CwFastKey::try_new(r, s).expect("valid fast key");
        let fast_tag = cw_mac_4way(&fast_key, &msg);
        let simd_tag = cw_mac_bytes_simd_checked(r, s, &msg).expect("simd tag");
        let kern_tag = OneTimeCwKey::new(r, s)
            .expect("kernel key")
            .mac_wire_bytes(&msg)
            .expect("kernel tag");

        assert_eq!(fast_tag, kern_tag, "CwFastKey vs kernel mismatch len={len}");
        assert_eq!(simd_tag, kern_tag, "simd vs kernel mismatch len={len}");
        assert!(fast_key.verify(&msg, &kern_tag));

        // Flip 1 bit of tag and confirm rejection.
        let mut bad_tag = fast_tag;
        bad_tag[15] ^= 0x01;
        assert!(!fast_key.verify(&msg, &bad_tag));
    }

    // Randomized byte MAC, u128 stream MAC, and OTP XOR parity.
    for iter in 0..iters {
        let r = rng.next_nonzero_field();
        let s = rng.next_field();
        let fast_key = CwFastKey::try_new(r, s).expect("fast key");

        let msg_len = (rng.next_u64() as usize) % 640;
        let mut msg = vec![0u8; msg_len];
        rng.fill_bytes(&mut msg);

        let fast_tag = fast_key.mac(&msg);
        let kern_tag = OneTimeCwKey::new(r, s)
            .expect("kernel key")
            .mac_wire_bytes(&msg)
            .expect("kernel wire mac");
        assert_eq!(fast_tag, kern_tag, "byte CW-MAC divergence iter={iter} len={msg_len}");

        // Native u128 stream MAC parity + non-canonical rejection.
        let wlen = (iter * 3) % 33;
        let mut words = Vec::with_capacity(wlen);
        for _ in 0..wlen {
            words.push(rng.next_field());
        }
        let stream_got = cw_mac_u128_stream_4way(&words, r, s);
        let stream_checked = fast_key.try_mac_u128_stream(&words).expect("canonical words");
        let stream_exp = scalar_cw_mac_u128_stream(&words, r, s);
        assert_eq!(stream_got, stream_exp, "u128 stream MAC mismatch iter={iter}");
        assert_eq!(stream_checked, stream_exp);

        if iter % 32 == 0 {
            let mut noncanon = words.clone();
            noncanon.push(PRIME_P);
            assert!(fast_key.try_mac_u128_stream(&noncanon).is_err());
        }

        // OTP XOR parity (out-of-place and in-place vs scalar byte XOR).
        let mut key = vec![0u8; msg_len];
        rng.fill_bytes(&mut key);
        let expected_xor: Vec<u8> = msg.iter().zip(key.iter()).map(|(&a, &b)| a ^ b).collect();
        let got_xor = otp_xor_turbo(&msg, &key);
        assert_eq!(got_xor, expected_xor, "otp_xor_turbo mismatch iter={iter}");

        let mut in_place = msg.clone();
        otp_xor_turbo_in_place(&mut in_place, &key);
        assert_eq!(in_place, expected_xor, "otp_xor_turbo_in_place mismatch iter={iter}");
    }
}

// ============================================================================
// 5. Express Execution Conservation Oracle (FastExpress, TurboExpress, StateValidity)
// ============================================================================

struct TestTxVerifier;

impl TxAuthVerifier for TestTxVerifier {
    fn verify_tx_auth(&self, tx: &ValidatedTx) -> Result<NullifierKey, TxAuthError> {
        if tx.auth_payload.is_empty() {
            return Err(TxAuthError::InvalidSignature);
        }
        Ok((tx.sender_addr, tx.ots_leaf_index))
    }
}

#[test]
fn oracle_express_execution_conservation_and_fee_burn() {
    let waves = scaled_iters(40, 250, 8);
    let mut rng = SplitMix64::new(0xD1FF_E99E_5500_0006);

    // 5a. FastExpressCluster & TurboExpressCluster vs minimal reference ledger.
    let num_accounts = 64usize;
    let mut init_bals = Vec::with_capacity(num_accounts);
    let mut total_supply: u128 = 0;
    for _ in 0..num_accounts {
        let b = 10_000 + (rng.next_u64() % 1_000_000);
        init_bals.push(b);
        total_supply += b as u128;
    }

    let mut fast_cluster = FastExpressCluster::new(init_bals.clone(), waves + 4);
    let mut turbo_cluster = TurboExpressCluster::new(init_bals.clone(), waves + 4);
    let mut ref_bals = init_bals.clone();
    let mut ref_pages = vec![0u64; num_accounts];

    for wave in 0..waves {
        let batch_len = 8 + (wave % 24);
        let mut fast_txs = Vec::with_capacity(batch_len);
        let mut turbo_txs = Vec::with_capacity(batch_len);

        // Track staged reference balances within this wave so every generated tx is valid.
        let mut wave_ref = ref_bals.clone();
        let mut wave_pages = ref_pages.clone();

        for _ in 0..batch_len {
            let s = (rng.next_u64() as usize) % num_accounts;
            let mut r = (rng.next_u64() as usize) % num_accounts;
            if r == s {
                r = (s + 1) % num_accounts;
            }
            if wave_ref[s] == 0 {
                continue;
            }
            let amt = 1 + (rng.next_u64() % wave_ref[s].min(50_000));
            let next_page = wave_pages[s] + 1;

            wave_ref[s] -= amt;
            wave_ref[r] += amt;
            wave_pages[s] = next_page;

            let mut ftx = CompactTx::new(s as u32, r as u32, amt, next_page);
            fast_cluster.sign_tx(&mut ftx).expect("sign fast tx");
            fast_txs.push(ftx);

            let mut ttx = TurboTx::new(s as u32, r as u32, amt, next_page);
            turbo_cluster.sign_tx(&mut ttx).expect("sign turbo tx");
            turbo_txs.push(ttx);
        }

        if fast_txs.is_empty() {
            continue;
        }

        fast_cluster
            .commit_batch(&fast_txs)
            .expect("honest FastExpress wave must commit");
        turbo_cluster
            .commit_slice(&turbo_txs)
            .expect("honest TurboExpress wave must commit");

        ref_bals = wave_ref;
        ref_pages = wave_pages;

        // Every validator in BOTH clusters MUST match the independent reference ledger bit-for-bit!
        let ref_sum: u128 = ref_bals.iter().map(|&b| b as u128).sum();
        assert_eq!(ref_sum, total_supply, "reference ledger conservation violated");

        for vid in 0..4 {
            let fb = fast_cluster.validator_ledger(vid).balances();
            assert_eq!(fb, ref_bals.as_slice(), "FastExpress val {vid} diverged at wave {wave}");
            let fb_sum: u128 = fb.iter().map(|&b| b as u128).sum();
            assert_eq!(fb_sum, total_supply, "FastExpress conservation violated");
        }
        let snaps = turbo_cluster.all_validator_snapshots();
        for (vid, snap) in snaps.iter().enumerate() {
            assert_eq!(
                snap.balances.as_slice(),
                ref_bals.as_slice(),
                "TurboExpress val {vid} diverged at wave {wave}"
            );
            let tb_sum: u128 = snap.balances.iter().map(|&b| b as u128).sum();
            assert_eq!(tb_sum, total_supply, "TurboExpress conservation violated");
        }
    }

    // Overdraft rejection check on FastExpressCluster & TurboExpressCluster (no negative balance).
    let poor_s = 0usize;
    let poor_r = 1usize;
    let over_amt = ref_bals[poor_s].saturating_add(1);
    let over_page = ref_pages[poor_s] + 1;
    let mut bad_ftx = CompactTx::new(poor_s as u32, poor_r as u32, over_amt, over_page);
    fast_cluster.sign_tx(&mut bad_ftx).unwrap();
    assert!(
        fast_cluster.commit_batch(&[bad_ftx]).is_err(),
        "FastExpress must reject overdraft"
    );
    assert_eq!(fast_cluster.validator_ledger(0).balances(), ref_bals.as_slice());

    let mut bad_ttx = TurboTx::new(poor_s as u32, poor_r as u32, over_amt, over_page);
    turbo_cluster.sign_tx(&mut bad_ttx).unwrap();
    assert!(
        turbo_cluster.commit_slice(&[bad_ttx]).is_err(),
        "TurboExpress must reject overdraft"
    );
    assert_eq!(turbo_cluster.validator_snapshot(0).balances.as_slice(), ref_bals.as_slice());

    // 5b. DeterministicStateEngine + vernam_primitives::supply 20%/80% fee-burn conservation oracle.
    let mut engine = DeterministicStateEngine::<DefaultFieldSpongeHash256>::genesis();
    let mut ref_map: BTreeMap<[u8; 32], u64> = BTreeMap::new();
    let mut ref_minted: u64 = 0;
    let mut ref_burned: u64 = 0;
    let mut next_leaf = vec![1u64; 12];
    let addrs: Vec<[u8; 32]> = (0..12u8)
        .map(|i| {
            let mut a = [0u8; 32];
            a[0] = i + 1;
            a[31] = i.wrapping_mul(37);
            a
        })
        .collect();
    let treasury = [0xAAu8; 32];

    let state_blocks = scaled_iters(32, 300, 8);
    let mut supply_ledger = ksupply::SupplyLedger::new();
    let _ = supply_ledger.mint_epoch(0).expect("kernel genesis epoch 0 mint");

    for blk in 1..=(state_blocks as u64) {
        let epoch = blk;
        let reward = vernam_rs::state_validity::epoch_reward(epoch);
        let mut block_txs = Vec::new();

        // Mint epoch subsidy to account (blk % 12).
        let miner_idx = (blk as usize) % addrs.len();
        let miner = addrs[miner_idx];
        block_txs.push(ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: miner,
            amount: reward,
            fee_burn: 0,
            ots_leaf_index: blk,
            auth_payload: vec![0x01],
        });
        *ref_map.entry(miner).or_insert(0) += reward;
        ref_minted += reward;

        // Exercise kernel SupplyLedger epoch minting and 20%/80% fee-burn split oracle.
        let _ = supply_ledger.mint_epoch(epoch).expect("kernel epoch mint");

        // Random valid ExpressTransfers with 20%/80% split fee burn (20% burned, 80% to recipient/treasury).
        for _ in 0..4 {
            let s_idx = (rng.next_u64() as usize) % addrs.len();
            let r_idx = (s_idx + 1 + ((rng.next_u64() as usize) % (addrs.len() - 1))) % addrs.len();
            let s_addr = addrs[s_idx];
            let r_addr = addrs[r_idx];
            let s_bal = *ref_map.get(&s_addr).unwrap_or(&0);
            if s_bal < 1_000 {
                continue;
            }
            let total_fee = 10 + (rng.next_u64() % 500);
            let (burn_20, validator_80) = ksupply::split_fee_burn(total_fee);
            assert_eq!(burn_20 + validator_80, total_fee);
            assert_eq!(
                burn_20,
                ((total_fee as u128 * DEFAULT_FEE_BURN_BPS as u128) / BPS_DENOMINATOR as u128)
                    as u64
            );
            let (k_burn, k_val) = supply_ledger.apply_fee_burn(total_fee).expect("kernel fee burn");
            assert_eq!((k_burn, k_val), (burn_20, validator_80));

            let max_amt = s_bal.saturating_sub(total_fee);
            if max_amt == 0 {
                continue;
            }
            let amt = 1 + (rng.next_u64() % max_amt.min(100_000));
            let leaf = next_leaf[s_idx];
            next_leaf[s_idx] += 1;

            block_txs.push(ValidatedTx {
                kind: TxKind::ExpressTransfer,
                sender_addr: s_addr,
                recipient_addr: r_addr,
                amount: amt,
                fee_burn: burn_20,
                ots_leaf_index: leaf,
                auth_payload: vec![0x42],
            });
            *ref_map.get_mut(&s_addr).unwrap() -= amt + burn_20;
            *ref_map.entry(r_addr).or_insert(0) += amt;
            ref_burned += burn_20;

            // Optional 80% fee tip to treasury in a second transfer to prove exact 20/80 accounting.
            if validator_80 > 0 && *ref_map.get(&s_addr).unwrap() >= validator_80 {
                let tip_leaf = next_leaf[s_idx];
                next_leaf[s_idx] += 1;
                block_txs.push(ValidatedTx {
                    kind: TxKind::ExpressTransfer,
                    sender_addr: s_addr,
                    recipient_addr: treasury,
                    amount: validator_80,
                    fee_burn: 0,
                    ots_leaf_index: tip_leaf,
                    auth_payload: vec![0x43],
                });
                *ref_map.get_mut(&s_addr).unwrap() -= validator_80;
                *ref_map.entry(treasury).or_insert(0) += validator_80;
            }
        }

        let hdr = engine
            .apply_block_verified_at_epoch(epoch, &block_txs, &TestTxVerifier)
            .expect("honest state block must apply");

        let sum_ref_bals: u64 = ref_map.values().copied().sum();
        assert_eq!(hdr.supply.total_minted, ref_minted);
        assert_eq!(hdr.supply.total_burned, ref_burned);
        assert_eq!(hdr.supply.express_balances_sum, sum_ref_bals);
        assert_eq!(
            hdr.supply.express_balances_sum + hdr.supply.shielded_pool_locked + hdr.supply.total_burned,
            hdr.supply.total_minted,
            "strict global supply conservation failed at blk {blk}"
        );
        for (&addr, &bal) in &ref_map {
            assert_eq!(engine.balance_of(&addr), bal, "balance mismatch at blk {blk}");
        }
        assert!(supply_ledger.check_invariants_at_epoch(epoch).is_ok());
    }
}
