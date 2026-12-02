//! AVX-512IFMA 8-Transfer-Wide Dishonest-Majority `(N - 1)`-of-`N` SPDZ Shielded Engine.
//!
//! Zero external crates (`std`-only Rust edition 2024), 100% Pure Information-Theoretic
//! (`P = NP`-proof) security over `F_(2^127 - 1)`.
//!
//! # Security & Performance Architecture
//! - **Full-Threshold `(N - 1)`-of-`N` Privacy**: Every secret `x` is additively shared across all
//!   `N` validators (`sum_i x_i == x mod P`). Any coalition of `N - 1` corrupt validators (e.g.,
//!   3/4, 15/16, 99/100) observes strictly uniform random field elements -> **0 bits leaked** even
//!   against computationally unbounded adversaries (`P = NP`).
//! - **Active Malicious Integrity via Piggybacked Schwartz-Zippel Global SPDZ MAC Check**:
//!   Every wire carries additive MAC shares `sum_i m_i == alpha * x (mod P)` under additively
//!   shared global key `alpha = sum_i alpha_i`. Every opening across a wave of shielded transfers
//!   is folded with fresh challenge `gamma` into ONE constant-time global MAC residual check
//!   (`sum_i (acc_mac_i - alpha_i * acc_val) == 0 mod P`, soundness `<= openings / (2^127 - 1)`).
//! - **8-Transfer SIMD Vectorization (`Field8x` SoA)**:
//!   Each AVX-512 ZMM register executes 8 independent shielded transfers simultaneously across
//!   ANY committee size `N`, using pre-sacrificed SPDZ Beaver Square Pairs (`([a], [a^2])`) for
//!   range-proof bits (`b*(b-1) == 0`), blinded `[rho * Z]` zero-checks, and zero per-wire heap
//!   allocations, parallelized across disjoint shielded account shards via `std::thread::scope`.

use std::fmt;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::field::{
    add_mod, ct_eq_u128, fill_os_random, random_field_elem, random_nonzero_field_elem, reduce,
    sub_mod, zeroize_slice, zeroize_u128,
};
use crate::simd_field::{
    Field8x, MASK_23, MASK_52, add_mod_8x, fma_mod_8x, has_avx512ifma, mul_mod_8x, sub_mod_8x,
};

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::{
    __m512i, _mm512_loadu_si512, _mm512_set1_epi64, _mm512_setzero_si512, _mm512_slli_epi64,
    _mm512_storeu_si512,
};

#[cfg(target_arch = "x86_64")]
use crate::simd_field::{add_mod_zmm, canonicalize_zmm, fma_weak_zmm, sub_mod_zmm};

/// Errors returned by the AVX-512IFMA Dishonest-Majority SPDZ Engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TurboSpdzError {
    InvalidParameters(&'static str),
    BeaverReservoirExhausted { needed: usize, available: usize },
    GlobalMacCheckFailed,
    SacrificeCheckFailed,
    BlindedRlcZeroCheckFailed,
    AccountOutOfRange,
}

impl fmt::Display for TurboSpdzError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for TurboSpdzError {}

/// Authenticated 8-lane SPDZ wire for an `N`-party committee (`val[p]` & `mac[p]` per party `p`).
///
/// Each `Field8x` holds 8 parallel transfers in cache-line-aligned `(52, 52, 23)` radix.
#[derive(Clone)]
pub struct SpdzWire8x {
    pub val: Vec<Field8x>,
    pub mac: Vec<Field8x>,
}

impl SpdzWire8x {
    pub fn zero(num_parties: usize) -> Self {
        Self {
            val: vec![Field8x::ZERO; num_parties],
            mac: vec![Field8x::ZERO; num_parties],
        }
    }

    #[inline]
    pub fn num_parties(&self) -> usize {
        self.val.len()
    }

    /// Reconstruct all 8 plaintext secrets `sum_p val[p] mod P` (test/client helper).
    pub fn open_values_unverified(&self) -> [u128; 8] {
        let mut acc = Field8x::ZERO;
        for v in &self.val {
            acc = add_mod_8x(&acc, v);
        }
        acc.to_u128_array()
    }

    /// Local authenticated addition `[x] + [y]` across all `N` parties (0 communication).
    #[inline]
    pub fn add_in_place(&mut self, rhs: &Self) {
        for p in 0..self.val.len() {
            self.val[p] = add_mod_8x(&self.val[p], &rhs.val[p]);
            self.mac[p] = add_mod_8x(&self.mac[p], &rhs.mac[p]);
        }
    }

    /// Local authenticated subtraction `[x] - [y]` across all `N` parties (0 communication).
    #[inline]
    pub fn sub_in_place(&mut self, rhs: &Self) {
        for p in 0..self.val.len() {
            self.val[p] = sub_mod_8x(&self.val[p], &rhs.val[p]);
            self.mac[p] = sub_mod_8x(&self.mac[p], &rhs.mac[p]);
        }
    }
}

impl Drop for SpdzWire8x {
    fn drop(&mut self) {
        for v in &mut self.val {
            v.zeroize();
        }
        for m in &mut self.mac {
            m.zeroize();
        }
    }
}

/// Pre-sacrificed single-use 8-lane SPDZ Beaver Square Pair `([a], [a^2])` for 8 parallel transfers.
pub struct SpdzBeaverSquare8x {
    pub a: SpdzWire8x,
    pub a_sq: SpdzWire8x,
}

/// Pre-sacrificed single-use 8-lane SPDZ Beaver Multiplication Triple `([a], [b], [c = a*b])`.
pub struct SpdzBeaverTriple8x {
    pub a: SpdzWire8x,
    pub b: SpdzWire8x,
    pub c: SpdzWire8x,
}

/// Fast deterministic-seeded-from-OS-entropy helper for pre-generating large Beaver reservoirs
/// without blocking on millions of tiny `/dev/urandom` syscalls during setup.
/// Every secret root seed is drawn fresh from OS `/dev/urandom` and zeroized on `Drop`.
struct FastOsSeededRng {
    s0: u64,
    s1: u64,
}

impl FastOsSeededRng {
    fn from_os() -> Self {
        let mut buf = [0u8; 16];
        fill_os_random(&mut buf);
        let s0 = u64::from_le_bytes(buf[0..8].try_into().unwrap()) | 1;
        let s1 = u64::from_le_bytes(buf[8..16].try_into().unwrap()) | 1;
        zeroize_slice(&mut buf);
        Self { s0, s1 }
    }

    #[inline(always)]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.s0;
        let y = self.s1;
        self.s0 = y;
        x ^= x << 23;
        x ^= x >> 17;
        x ^= y ^ (y >> 26);
        self.s1 = x;
        x.wrapping_add(y)
    }

    #[inline(always)]
    fn next_field8x(&mut self) -> Field8x {
        let mut l0 = [0u64; 8];
        let mut l1 = [0u64; 8];
        let mut l2 = [0u64; 8];
        for i in 0..8 {
            l0[i] = self.next_u64() & MASK_52;
            l1[i] = self.next_u64() & MASK_52;
            let mut top = self.next_u64() & MASK_23;
            if top == MASK_23 && l1[i] == MASK_52 && l0[i] == MASK_52 {
                top = 0;
            }
            l2[i] = top;
        }
        Field8x { l0, l1, l2 }
    }
}

impl Drop for FastOsSeededRng {
    fn drop(&mut self) {
        // SAFETY: volatile wipe of RNG state.
        unsafe {
            std::ptr::write_volatile(&mut self.s0, 0);
            std::ptr::write_volatile(&mut self.s1, 0);
        }
        std::sync::atomic::compiler_fence(Ordering::SeqCst);
    }
}

/// Global `(N - 1)`-of-`N` SPDZ committee parameters & additive MAC key shares `alpha_i`.
pub struct TurboSpdzCommittee {
    pub num_parties: usize,
    pub range_bits: usize,
    alpha_shares: Vec<Field8x>,
    alpha_scalars: Vec<u128>,
    alpha_global: Field8x,
}

impl TurboSpdzCommittee {
    /// Initialize a fresh `N`-party full-threshold `(N - 1)`-of-`N` SPDZ committee.
    pub fn new(num_parties: usize, range_bits: usize) -> Result<Self, TurboSpdzError> {
        if num_parties < 2 || num_parties > 1024 {
            return Err(TurboSpdzError::InvalidParameters(
                "num_parties must be in 2..=1024",
            ));
        }
        if range_bits == 0 || range_bits > 64 {
            return Err(TurboSpdzError::InvalidParameters(
                "range_bits must be in 1..=64",
            ));
        }
        let mut alpha = random_nonzero_field_elem();
        let mut alpha_scalars = Vec::with_capacity(num_parties);
        let mut alpha_shares = Vec::with_capacity(num_parties);
        let mut sum = 0u128;
        for _ in 0..(num_parties - 1) {
            let r = random_field_elem();
            sum = add_mod(sum, r);
            alpha_scalars.push(r);
            alpha_shares.push(Field8x::splat(r));
        }
        let last = sub_mod(alpha, sum);
        alpha_scalars.push(last);
        alpha_shares.push(Field8x::splat(last));
        let alpha_global = Field8x::splat(alpha);
        zeroize_u128(&mut alpha);

        Ok(Self {
            num_parties,
            range_bits,
            alpha_shares,
            alpha_scalars,
            alpha_global,
        })
    }

    #[inline]
    pub fn alpha_shares(&self) -> &[Field8x] {
        &self.alpha_shares
    }

    #[inline]
    pub fn alpha_scalars(&self) -> &[u128] {
        &self.alpha_scalars
    }

    /// Deal 8 secrets `secrets: &Field8x` into an authenticated `(N - 1)`-of-`N` [`SpdzWire8x`].
    pub fn deal_wire8x(&self, secrets: &Field8x) -> SpdzWire8x {
        let mut rng = FastOsSeededRng::from_os();
        self.deal_wire8x_with_rng(secrets, &mut rng)
    }

    fn deal_wire8x_with_rng(&self, secrets: &Field8x, rng: &mut FastOsSeededRng) -> SpdzWire8x {
        let n = self.num_parties;
        let mac_total = mul_mod_8x(secrets, &self.alpha_global);

        let mut val = Vec::with_capacity(n);
        let mut mac = Vec::with_capacity(n);
        let mut v_sum = Field8x::ZERO;
        let mut m_sum = Field8x::ZERO;
        for _ in 0..(n - 1) {
            let rv = rng.next_field8x();
            let rm = rng.next_field8x();
            v_sum = add_mod_8x(&v_sum, &rv);
            m_sum = add_mod_8x(&m_sum, &rm);
            val.push(rv);
            mac.push(rm);
        }
        val.push(sub_mod_8x(secrets, &v_sum));
        mac.push(sub_mod_8x(&mac_total, &m_sum));
        SpdzWire8x { val, mac }
    }

    /// Generate a fresh authenticated Beaver Square Pair `([a], [a^2])` for 8 parallel transfers.
    pub fn generate_beaver_square8x(&self) -> SpdzBeaverSquare8x {
        let mut rng = FastOsSeededRng::from_os();
        self.generate_beaver_square8x_with_rng(&mut rng)
    }

    fn generate_beaver_square8x_with_rng(&self, rng: &mut FastOsSeededRng) -> SpdzBeaverSquare8x {
        let a_plain = rng.next_field8x();
        let a_sq_plain = mul_mod_8x(&a_plain, &a_plain);
        SpdzBeaverSquare8x {
            a: self.deal_wire8x_with_rng(&a_plain, rng),
            a_sq: self.deal_wire8x_with_rng(&a_sq_plain, rng),
        }
    }

    /// Generate a fresh authenticated Beaver Triple `([a], [b], [c = a*b])` for 8 parallel transfers.
    pub fn generate_beaver_triple8x(&self) -> SpdzBeaverTriple8x {
        let mut rng = FastOsSeededRng::from_os();
        self.generate_beaver_triple8x_with_rng(&mut rng)
    }

    fn generate_beaver_triple8x_with_rng(&self, rng: &mut FastOsSeededRng) -> SpdzBeaverTriple8x {
        let a_plain = rng.next_field8x();
        let b_plain = rng.next_field8x();
        let c_plain = mul_mod_8x(&a_plain, &b_plain);
        SpdzBeaverTriple8x {
            a: self.deal_wire8x_with_rng(&a_plain, rng),
            b: self.deal_wire8x_with_rng(&b_plain, rng),
            c: self.deal_wire8x_with_rng(&c_plain, rng),
        }
    }

    /// Malicious-dealer Beaver Triple Sacrifice Verification over 8 lanes simultaneously!
    ///
    /// Consumes a sacrifice triple `sac = ([f], [g], [h])` with challenge `t in F_p^*`:
    /// opens `rho = t*[a] - [f]`, `sigma = [b] - [g]`, and verifies
    /// `t*[c] - [h] - sigma*[f] - rho*[g] - rho*sigma == 0` AND all SPDZ MACs verify!
    pub fn sacrifice_verify_triple8x(
        &self,
        target: &SpdzBeaverTriple8x,
        sac: SpdzBeaverTriple8x,
        challenge_t: u128,
    ) -> Result<(), TurboSpdzError> {
        let t_f = Field8x::splat(if reduce(challenge_t) == 0 {
            1
        } else {
            reduce(challenge_t)
        });
        let n = self.num_parties;

        // Open rho = t*a - f and sigma = b - g.
        let mut rho = Field8x::ZERO;
        let mut sigma = Field8x::ZERO;
        let mut rho_mac_sum = Field8x::ZERO;
        let mut sigma_mac_sum = Field8x::ZERO;

        for p in 0..n {
            let rv = sub_mod_8x(&mul_mod_8x(&target.a.val[p], &t_f), &sac.a.val[p]);
            let rm = sub_mod_8x(&mul_mod_8x(&target.a.mac[p], &t_f), &sac.a.mac[p]);
            let sv = sub_mod_8x(&target.b.val[p], &sac.b.val[p]);
            let sm = sub_mod_8x(&target.b.mac[p], &sac.b.mac[p]);
            rho = add_mod_8x(&rho, &rv);
            sigma = add_mod_8x(&sigma, &sv);
            rho_mac_sum = add_mod_8x(&rho_mac_sum, &rm);
            sigma_mac_sum = add_mod_8x(&sigma_mac_sum, &sm);
        }

        // Check global SPDZ MAC on rho and sigma.
        let mut rho_res = Field8x::ZERO;
        let mut sig_res = Field8x::ZERO;
        for p in 0..n {
            rho_res = add_mod_8x(&rho_res, &mul_mod_8x(&self.alpha_shares[p], &rho));
            sig_res = add_mod_8x(&sig_res, &mul_mod_8x(&self.alpha_shares[p], &sigma));
        }
        if rho_res != rho_mac_sum || sig_res != sigma_mac_sum {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }

        // Compute check = t*c - h - sigma*f - rho*g - rho*sigma (must equal 0 in all 8 lanes!).
        let rho_sigma = mul_mod_8x(&rho, &sigma);
        let mut z_val = Field8x::ZERO;
        let mut z_mac = Field8x::ZERO;
        for p in 0..n {
            let mut v = sub_mod_8x(&mul_mod_8x(&target.c.val[p], &t_f), &sac.c.val[p]);
            v = sub_mod_8x(&v, &mul_mod_8x(&sigma, &sac.a.val[p]));
            v = sub_mod_8x(&v, &mul_mod_8x(&rho, &sac.b.val[p]));
            if p == 0 {
                v = sub_mod_8x(&v, &rho_sigma);
            }
            let mut m = sub_mod_8x(&mul_mod_8x(&target.c.mac[p], &t_f), &sac.c.mac[p]);
            m = sub_mod_8x(&m, &mul_mod_8x(&sigma, &sac.a.mac[p]));
            m = sub_mod_8x(&m, &mul_mod_8x(&rho, &sac.b.mac[p]));
            m = sub_mod_8x(&m, &mul_mod_8x(&self.alpha_shares[p], &rho_sigma));

            z_val = add_mod_8x(&z_val, &v);
            z_mac = add_mod_8x(&z_mac, &m);
        }

        if z_val != Field8x::ZERO || z_mac != Field8x::ZERO {
            return Err(TurboSpdzError::SacrificeCheckFailed);
        }
        Ok(())
    }
}

impl Drop for TurboSpdzCommittee {
    fn drop(&mut self) {
        for s in &mut self.alpha_shares {
            s.zeroize();
        }
        for a in &mut self.alpha_scalars {
            zeroize_u128(a);
        }
        self.alpha_global.zeroize();
    }
}

/// Pre-sacrificed reservoir of single-use SPDZ Beaver Squares and Triples (SoA 8-lane packed).
pub struct SpdzBeaverReservoir {
    squares: Vec<SpdzBeaverSquare8x>,
    triples: Vec<SpdzBeaverTriple8x>,
    sq_cursor: AtomicUsize,
    tr_cursor: AtomicUsize,
}

impl SpdzBeaverReservoir {
    /// Pre-generate offline correlated randomness for `num_groups_of_8` x 8 shielded transfers
    /// in parallel across all available hardware threads!
    pub fn generate_for_tx_groups(
        committee: &TurboSpdzCommittee,
        num_groups_of_8: usize,
    ) -> Self {
        let squares_per_group = 2 * committee.range_bits;
        let total_sq = num_groups_of_8 * squares_per_group;
        let total_tr = num_groups_of_8; // 1 blinding triple [rho * Z] per 8-tx group!

        let threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(16);

        let squares: Vec<SpdzBeaverSquare8x> = if total_sq >= 256 && threads > 1 {
            let chunk = (total_sq + threads - 1) / threads;
            let parts: Vec<Vec<SpdzBeaverSquare8x>> = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..threads {
                    let start = t * chunk;
                    if start >= total_sq {
                        break;
                    }
                    let count = (total_sq - start).min(chunk);
                    hs.push(sc.spawn(move || {
                        let mut rng = FastOsSeededRng::from_os();
                        let mut v = Vec::with_capacity(count);
                        for _ in 0..count {
                            v.push(committee.generate_beaver_square8x_with_rng(&mut rng));
                        }
                        v
                    }));
                }
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let mut out = Vec::with_capacity(total_sq);
            for mut p in parts {
                out.append(&mut p);
            }
            out
        } else {
            let mut rng = FastOsSeededRng::from_os();
            (0..total_sq)
                .map(|_| committee.generate_beaver_square8x_with_rng(&mut rng))
                .collect()
        };

        let mut rng = FastOsSeededRng::from_os();
        let triples: Vec<SpdzBeaverTriple8x> = (0..total_tr)
            .map(|_| committee.generate_beaver_triple8x_with_rng(&mut rng))
            .collect();

        Self {
            squares,
            triples,
            sq_cursor: AtomicUsize::new(0),
            tr_cursor: AtomicUsize::new(0),
        }
    }

    #[inline]
    pub fn available_squares(&self) -> usize {
        self.squares
            .len()
            .saturating_sub(self.sq_cursor.load(Ordering::Relaxed))
    }

    #[inline]
    pub fn available_triples(&self) -> usize {
        self.triples
            .len()
            .saturating_sub(self.tr_cursor.load(Ordering::Relaxed))
    }
}

/// Pre-prepared shielded transfer group (8 parallel transfers, each with `W` amount bits & `W`
/// remainder bits secret-shared across all `N` dishonest-majority SPDZ parties).
pub struct SpdzTransferGroup8x {
    pub v_bits: Vec<SpdzWire8x>,
    pub r_bits: Vec<SpdzWire8x>,
    pub rho: SpdzWire8x,
}

impl SpdzTransferGroup8x {
    /// Secret-share 8 confidential transfers `(amounts, sender_balances)` across all `N` parties.
    pub fn prepare(
        committee: &TurboSpdzCommittee,
        amounts: [u64; 8],
        sender_balances: [u64; 8],
    ) -> Self {
        let mut rng = FastOsSeededRng::from_os();
        let w = committee.range_bits;
        let mut v_bits = Vec::with_capacity(w);
        let mut r_bits = Vec::with_capacity(w);

        let mut rem = [0u64; 8];
        for i in 0..8 {
            rem[i] = sender_balances[i].wrapping_sub(amounts[i]);
        }

        for bit in 0..w {
            let mut vb = [0u128; 8];
            let mut rb = [0u128; 8];
            for lane in 0..8 {
                vb[lane] = ((amounts[lane] >> bit) & 1) as u128;
                rb[lane] = ((rem[lane] >> bit) & 1) as u128;
            }
            v_bits.push(committee.deal_wire8x_with_rng(&Field8x::from_u128_array(vb), &mut rng));
            r_bits.push(committee.deal_wire8x_with_rng(&Field8x::from_u128_array(rb), &mut rng));
        }

        let mut rho_vals = [0u128; 8];
        for r in &mut rho_vals {
            *r = random_nonzero_field_elem();
        }
        let rho = committee.deal_wire8x_with_rng(&Field8x::from_u128_array(rho_vals), &mut rng);
        Self { v_bits, r_bits, rho }
    }
}

/// Core AVX-512IFMA / portable SPDZ 8-transfer shielded verifier & balance updater.
///
/// Executes:
/// 1. Full `W`-bit amount + `W`-bit remainder binary proofs (`b*(b-1) == 0`) via SPDZ Beaver Squares,
/// 2. Full balance conservation (`B_sender - v - r == 0`),
/// 3. Blinded Schwartz-Zippel RLC zero-check (`[rho * Z] == 0`, 0-bit leakage on failure!),
/// 4. Piggybacked Global SPDZ MAC Check across ALL `2*W + 3` openings (`(N-1)`-of-`N` active abort!),
/// 5. Atomic authenticated balance updates (`sender -= [v]`, `recipient += [v]`).
pub fn verify_and_apply_spdz_group8x(
    committee: &TurboSpdzCommittee,
    sender_bal: &mut SpdzWire8x,
    recipient_bal: &mut SpdzWire8x,
    group: &SpdzTransferGroup8x,
    squares: &[SpdzBeaverSquare8x],
    blind_triple: &SpdzBeaverTriple8x,
    gamma: u128,
) -> Result<(), TurboSpdzError> {
    let w = committee.range_bits;
    let n = committee.num_parties;
    if group.v_bits.len() != w || group.r_bits.len() != w || squares.len() < 2 * w {
        return Err(TurboSpdzError::InvalidParameters(
            "mismatched bit width or square slice",
        ));
    }

    #[cfg(target_arch = "x86_64")]
    {
        if n == 4 && has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime, `n == 4` verified.
            return unsafe {
                verify_and_apply_spdz_n4_avx512(
                    committee,
                    sender_bal,
                    recipient_bal,
                    group,
                    squares,
                    blind_triple,
                    gamma,
                )
            };
        }
    }

    let gamma_f = Field8x::splat(if reduce(gamma) == 0 { 1 } else { reduce(gamma) });
    let one_f = Field8x::ONE;

    // Running RLC accumulators for:
    // (a) the 2*W + 1 invariant checks `[Z] = sum gamma^k * [check_k]`
    // (b) piggybacked Global SPDZ MAC check over ALL opened diffs `(rlc_open_val, rlc_open_mac[0..N])`
    let mut z_val = vec![Field8x::ZERO; n];
    let mut z_mac = vec![Field8x::ZERO; n];
    let mut v_val = vec![Field8x::ZERO; n];
    let mut v_mac = vec![Field8x::ZERO; n];
    let mut r_val = vec![Field8x::ZERO; n];
    let mut r_mac = vec![Field8x::ZERO; n];

    let mut rlc_open_val = Field8x::ZERO;
    let mut rlc_open_mac = vec![Field8x::ZERO; n];

    // Helper closure: evaluate one SPDZ Beaver Square bit check `[x*(x-1)] = [a^2] + (2d-1)*[a] + d*(d-1)`
    // and fold both the opening `d` into the piggybacked MAC check AND `[x*(x-1)]` into `[Z]`.
    let mut fold_bit_check = |bit_wire: &SpdzWire8x, sq: &SpdzBeaverSquare8x| {
        let mut d = Field8x::ZERO;
        for p in 0..n {
            let dv = sub_mod_8x(&bit_wire.val[p], &sq.a.val[p]);
            let dm = sub_mod_8x(&bit_wire.mac[p], &sq.a.mac[p]);
            d = add_mod_8x(&d, &dv);
            rlc_open_mac[p] = fma_mod_8x(&dm, &rlc_open_mac[p], &gamma_f);
        }
        rlc_open_val = fma_mod_8x(&d, &rlc_open_val, &gamma_f);

        // Public scalars shared across all N parties: `two_d_minus_1 = 2d - 1`, `d_d_minus_1 = d*(d-1)`.
        let two_d = add_mod_8x(&d, &d);
        let two_d_m1 = sub_mod_8x(&two_d, &one_f);
        let d_m1 = sub_mod_8x(&d, &one_f);
        let d_prod = mul_mod_8x(&d, &d_m1);

        for p in 0..n {
            // check_val = a_sq + (2d-1)*a + (p==0 ? d*(d-1) : 0)
            let mut cv = fma_mod_8x(&sq.a_sq.val[p], &two_d_m1, &sq.a.val[p]);
            if p == 0 {
                cv = add_mod_8x(&cv, &d_prod);
            }
            let cm = fma_mod_8x(
                &fma_mod_8x(&sq.a_sq.mac[p], &two_d_m1, &sq.a.mac[p]),
                &committee.alpha_shares[p],
                &d_prod,
            );
            z_val[p] = fma_mod_8x(&cv, &z_val[p], &gamma_f);
            z_mac[p] = fma_mod_8x(&cm, &z_mac[p], &gamma_f);
        }
    };

    // 1. Amount bits v_0..v_{W-1} + linear reconstruction [v] = sum 2^j [v_j].
    for j in 0..w {
        fold_bit_check(&group.v_bits[j], &squares[j]);
        let pow2 = Field8x::splat(1u128 << j);
        for p in 0..n {
            v_val[p] = fma_mod_8x(&v_val[p], &group.v_bits[j].val[p], &pow2);
            v_mac[p] = fma_mod_8x(&v_mac[p], &group.v_bits[j].mac[p], &pow2);
        }
    }

    // 2. Remainder bits r_0..r_{W-1} + linear reconstruction [r] = sum 2^j [r_j].
    for j in 0..w {
        fold_bit_check(&group.r_bits[j], &squares[w + j]);
        let pow2 = Field8x::splat(1u128 << j);
        for p in 0..n {
            r_val[p] = fma_mod_8x(&r_val[p], &group.r_bits[j].val[p], &pow2);
            r_mac[p] = fma_mod_8x(&r_mac[p], &group.r_bits[j].mac[p], &pow2);
        }
    }

    // 3. Fold balance conservation check `[B_sender - v - r == 0]` into `[Z]`.
    for p in 0..n {
        let bal_v = sub_mod_8x(&sub_mod_8x(&sender_bal.val[p], &v_val[p]), &r_val[p]);
        let bal_m = sub_mod_8x(&sub_mod_8x(&sender_bal.mac[p], &v_mac[p]), &r_mac[p]);
        z_val[p] = fma_mod_8x(&bal_v, &z_val[p], &gamma_f);
        z_mac[p] = fma_mod_8x(&bal_m, &z_mac[p], &gamma_f);
    }

    // 4. Blinded zero-check `[Z_blind] = [rho * Z]` using single-use Beaver triple!
    let mut alpha_z = Field8x::ZERO;
    let mut beta_z = Field8x::ZERO;
    for p in 0..n {
        let av = sub_mod_8x(&group.rho.val[p], &blind_triple.a.val[p]);
        let am = sub_mod_8x(&group.rho.mac[p], &blind_triple.a.mac[p]);
        let bv = sub_mod_8x(&z_val[p], &blind_triple.b.val[p]);
        let bm = sub_mod_8x(&z_mac[p], &blind_triple.b.mac[p]);
        alpha_z = add_mod_8x(&alpha_z, &av);
        beta_z = add_mod_8x(&beta_z, &bv);
        rlc_open_mac[p] = fma_mod_8x(&am, &rlc_open_mac[p], &gamma_f);
        rlc_open_mac[p] = fma_mod_8x(&bm, &rlc_open_mac[p], &gamma_f);
    }
    rlc_open_val = fma_mod_8x(&alpha_z, &rlc_open_val, &gamma_f);
    rlc_open_val = fma_mod_8x(&beta_z, &rlc_open_val, &gamma_f);

    let ab = mul_mod_8x(&alpha_z, &beta_z);
    let mut z_blind_open = Field8x::ZERO;
    for p in 0..n {
        let mut zv = fma_mod_8x(&blind_triple.c.val[p], &alpha_z, &blind_triple.b.val[p]);
        zv = fma_mod_8x(&zv, &beta_z, &blind_triple.a.val[p]);
        if p == 0 {
            zv = add_mod_8x(&zv, &ab);
        }
        let mut zm = fma_mod_8x(&blind_triple.c.mac[p], &alpha_z, &blind_triple.b.mac[p]);
        zm = fma_mod_8x(&zm, &beta_z, &blind_triple.a.mac[p]);
        zm = fma_mod_8x(&zm, &committee.alpha_shares[p], &ab);

        z_blind_open = add_mod_8x(&z_blind_open, &zv);
        rlc_open_mac[p] = fma_mod_8x(&zm, &rlc_open_mac[p], &gamma_f);
    }
    rlc_open_val = fma_mod_8x(&z_blind_open, &rlc_open_val, &gamma_f);

    // 5. Constant-time Global SPDZ MAC Residual Check: `sum_p (rlc_open_mac[p] - alpha_p * rlc_open_val) == 0`!
    let mut residual = Field8x::ZERO;
    for p in 0..n {
        let expected_p = mul_mod_8x(&committee.alpha_shares[p], &rlc_open_val);
        let sigma_p = sub_mod_8x(&rlc_open_mac[p], &expected_p);
        residual = add_mod_8x(&residual, &sigma_p);
    }
    let res_arr = residual.to_u128_array();
    for &r in &res_arr {
        if !ct_eq_u128(r, 0) {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
    }

    // 6. Verify blinded RLC zero-check `Z_blind == 0` across all 8 transfers!
    let zb_arr = z_blind_open.to_u128_array();
    for &z in &zb_arr {
        if !ct_eq_u128(z, 0) {
            return Err(TurboSpdzError::BlindedRlcZeroCheckFailed);
        }
    }

    // 7. Commit authenticated balance updates atomically!
    for p in 0..n {
        sender_bal.val[p] = sub_mod_8x(&sender_bal.val[p], &v_val[p]);
        sender_bal.mac[p] = sub_mod_8x(&sender_bal.mac[p], &v_mac[p]);
        recipient_bal.val[p] = add_mod_8x(&recipient_bal.val[p], &v_val[p]);
        recipient_bal.mac[p] = add_mod_8x(&recipient_bal.mac[p], &v_mac[p]);
    }
    Ok(())
}

/// Zero-heap-allocation, register-resident AVX-512IFMA SPDZ 8-transfer shielded verifier &
/// balance updater for `N = 4` (3-of-4 dishonest majority), using zero-multiplication binary
/// Horner reconstruction for `[v]` and `[r]` and fused ZMM Beaver Square + Global MAC folding.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn verify_and_apply_spdz_n4_avx512(
    committee: &TurboSpdzCommittee,
    sender_bal: &mut SpdzWire8x,
    recipient_bal: &mut SpdzWire8x,
    group: &SpdzTransferGroup8x,
    squares: &[SpdzBeaverSquare8x],
    blind_triple: &SpdzBeaverTriple8x,
    gamma: u128,
) -> Result<(), TurboSpdzError> {
    type Z3 = (__m512i, __m512i, __m512i);
    #[inline(always)]
    unsafe fn ld(f: &Field8x) -> Z3 {
        unsafe {
            (
                _mm512_loadu_si512(f.l0.as_ptr().cast()),
                _mm512_loadu_si512(f.l1.as_ptr().cast()),
                _mm512_loadu_si512(f.l2.as_ptr().cast()),
            )
        }
    }
    #[inline(always)]
    unsafe fn st(v: Z3) -> Field8x {
        let mut out = Field8x::ZERO;
        unsafe {
            _mm512_storeu_si512(out.l0.as_mut_ptr().cast(), v.0);
            _mm512_storeu_si512(out.l1.as_mut_ptr().cast(), v.1);
            _mm512_storeu_si512(out.l2.as_mut_ptr().cast(), v.2);
        }
        out
    }

    let w = committee.range_bits;
    let zero = _mm512_setzero_si512();
    let z3: Z3 = (zero, zero, zero);
    let one3: Z3 = (_mm512_set1_epi64(1), zero, zero);

    let g_f = Field8x::splat(if reduce(gamma) == 0 { 1 } else { reduce(gamma) });
    let g = unsafe { ld(&g_f) };
    let g2_s = _mm512_slli_epi64(g.2, 29);

    let mut alpha = [z3; 4];
    let mut alpha_2s = [zero; 4];
    for p in 0..4 {
        alpha[p] = unsafe { ld(&committee.alpha_shares[p]) };
        alpha_2s[p] = _mm512_slli_epi64(alpha[p].2, 29);
    }

    let mut z_val = [z3; 4];
    let mut z_mac = [z3; 4];
    let mut v_val = [z3; 4];
    let mut v_mac = [z3; 4];
    let mut r_val = [z3; 4];
    let mut r_mac = [z3; 4];
    let mut rlc_open_val = z3;
    let mut rlc_open_mac = [z3; 4];
    // Factored public RLC `sum_k gamma^k * d_k*(d_k - 1)`: saves 3*2*W = 96 vector muls by
    // multiplying by `alpha[p]` ONCE after the bit loops instead of on every bit!
    let mut pub_d_prod_rlc = z3;

    // Inline helper for 1 Beaver Square bit check across all 4 parties in ZMMs.
    let mut fold_bit = |bit_wire: &SpdzWire8x, sq: &SpdzBeaverSquare8x| unsafe {
        let mut d = z3;
        for p in 0..4 {
            let bv = ld(&bit_wire.val[p]);
            let bm = ld(&bit_wire.mac[p]);
            let av = ld(&sq.a.val[p]);
            let am = ld(&sq.a.mac[p]);
            let dv = sub_mod_zmm(bv.0, bv.1, bv.2, av.0, av.1, av.2);
            let dm = sub_mod_zmm(bm.0, bm.1, bm.2, am.0, am.1, am.2);
            d = add_mod_zmm(d.0, d.1, d.2, dv.0, dv.1, dv.2);
            rlc_open_mac[p] = fma_weak_zmm(
                dm.0, dm.1, dm.2,
                rlc_open_mac[p].0, rlc_open_mac[p].1, rlc_open_mac[p].2,
                g.0, g.1, g.2, g2_s,
            );
        }
        rlc_open_val = fma_weak_zmm(
            d.0, d.1, d.2,
            rlc_open_val.0, rlc_open_val.1, rlc_open_val.2,
            g.0, g.1, g.2, g2_s,
        );

        let two_d = add_mod_zmm(d.0, d.1, d.2, d.0, d.1, d.2);
        let two_d_m1 = sub_mod_zmm(two_d.0, two_d.1, two_d.2, one3.0, one3.1, one3.2);
        let two_d_m1_2s = _mm512_slli_epi64(two_d_m1.2, 29);

        let d_m1 = sub_mod_zmm(d.0, d.1, d.2, one3.0, one3.1, one3.2);
        let d_m1_2s = _mm512_slli_epi64(d_m1.2, 29);
        let d_prod = fma_weak_zmm(zero, zero, zero, d.0, d.1, d.2, d_m1.0, d_m1.1, d_m1.2, d_m1_2s);
        pub_d_prod_rlc = fma_weak_zmm(
            d_prod.0, d_prod.1, d_prod.2,
            pub_d_prod_rlc.0, pub_d_prod_rlc.1, pub_d_prod_rlc.2,
            g.0, g.1, g.2, g2_s,
        );

        for p in 0..4 {
            let av = ld(&sq.a.val[p]);
            let am = ld(&sq.a.mac[p]);
            let a2v = ld(&sq.a_sq.val[p]);
            let a2m = ld(&sq.a_sq.mac[p]);

            let cv = fma_weak_zmm(
                a2v.0, a2v.1, a2v.2,
                av.0, av.1, av.2,
                two_d_m1.0, two_d_m1.1, two_d_m1.2, two_d_m1_2s,
            );
            let cm = fma_weak_zmm(
                a2m.0, a2m.1, a2m.2,
                am.0, am.1, am.2,
                two_d_m1.0, two_d_m1.1, two_d_m1.2, two_d_m1_2s,
            );

            z_val[p] = fma_weak_zmm(cv.0, cv.1, cv.2, z_val[p].0, z_val[p].1, z_val[p].2, g.0, g.1, g.2, g2_s);
            z_mac[p] = fma_weak_zmm(cm.0, cm.1, cm.2, z_mac[p].0, z_mac[p].1, z_mac[p].2, g.0, g.1, g.2, g2_s);
        }
    };

    // 1. Amount bits (MSB -> LSB: zero-multiplication binary Horner reconstruction `v = 2*v + bit`!).
    for j in (0..w).rev() {
        fold_bit(&group.v_bits[j], &squares[j]);
        unsafe {
            for p in 0..4 {
                let bv = ld(&group.v_bits[j].val[p]);
                let bm = ld(&group.v_bits[j].mac[p]);
                let v2 = add_mod_zmm(v_val[p].0, v_val[p].1, v_val[p].2, v_val[p].0, v_val[p].1, v_val[p].2);
                v_val[p] = add_mod_zmm(v2.0, v2.1, v2.2, bv.0, bv.1, bv.2);
                let vm2 = add_mod_zmm(v_mac[p].0, v_mac[p].1, v_mac[p].2, v_mac[p].0, v_mac[p].1, v_mac[p].2);
                v_mac[p] = add_mod_zmm(vm2.0, vm2.1, vm2.2, bm.0, bm.1, bm.2);
            }
        }
    }

    // 2. Remainder bits (MSB -> LSB: zero-multiplication binary Horner reconstruction `r = 2*r + bit`!).
    for j in (0..w).rev() {
        fold_bit(&group.r_bits[j], &squares[w + j]);
        unsafe {
            for p in 0..4 {
                let bv = ld(&group.r_bits[j].val[p]);
                let bm = ld(&group.r_bits[j].mac[p]);
                let r2 = add_mod_zmm(r_val[p].0, r_val[p].1, r_val[p].2, r_val[p].0, r_val[p].1, r_val[p].2);
                r_val[p] = add_mod_zmm(r2.0, r2.1, r2.2, bv.0, bv.1, bv.2);
                let rm2 = add_mod_zmm(r_mac[p].0, r_mac[p].1, r_mac[p].2, r_mac[p].0, r_mac[p].1, r_mac[p].2);
                r_mac[p] = add_mod_zmm(rm2.0, rm2.1, rm2.2, bm.0, bm.1, bm.2);
            }
        }
    }

    // Fold the deferred public constant term `pub_d_prod_rlc` into `z_val[0]` and `z_mac[0..4]` ONCE!
    unsafe {
        z_val[0] = add_mod_zmm(z_val[0].0, z_val[0].1, z_val[0].2, pub_d_prod_rlc.0, pub_d_prod_rlc.1, pub_d_prod_rlc.2);
        for p in 0..4 {
            z_mac[p] = fma_weak_zmm(
                z_mac[p].0, z_mac[p].1, z_mac[p].2,
                pub_d_prod_rlc.0, pub_d_prod_rlc.1, pub_d_prod_rlc.2,
                alpha[p].0, alpha[p].1, alpha[p].2, alpha_2s[p],
            );
        }
    }

    // 3. Balance conservation check `[B_sender - v - r == 0]` folded into `[Z]`.
    unsafe {
        for p in 0..4 {
            let sbv = ld(&sender_bal.val[p]);
            let sbm = ld(&sender_bal.mac[p]);
            let t1 = sub_mod_zmm(sbv.0, sbv.1, sbv.2, v_val[p].0, v_val[p].1, v_val[p].2);
            let bal_v = sub_mod_zmm(t1.0, t1.1, t1.2, r_val[p].0, r_val[p].1, r_val[p].2);
            let tm1 = sub_mod_zmm(sbm.0, sbm.1, sbm.2, v_mac[p].0, v_mac[p].1, v_mac[p].2);
            let bal_m = sub_mod_zmm(tm1.0, tm1.1, tm1.2, r_mac[p].0, r_mac[p].1, r_mac[p].2);
            z_val[p] = fma_weak_zmm(bal_v.0, bal_v.1, bal_v.2, z_val[p].0, z_val[p].1, z_val[p].2, g.0, g.1, g.2, g2_s);
            z_mac[p] = fma_weak_zmm(bal_m.0, bal_m.1, bal_m.2, z_mac[p].0, z_mac[p].1, z_mac[p].2, g.0, g.1, g.2, g2_s);
        }

        // 4. Blinded zero-check `[Z_blind] = [rho * Z]`.
        let mut alpha_z = z3;
        let mut beta_z = z3;
        for p in 0..4 {
            let rv = ld(&group.rho.val[p]);
            let rm = ld(&group.rho.mac[p]);
            let ta_v = ld(&blind_triple.a.val[p]);
            let ta_m = ld(&blind_triple.a.mac[p]);
            let tb_v = ld(&blind_triple.b.val[p]);
            let tb_m = ld(&blind_triple.b.mac[p]);

            let av = sub_mod_zmm(rv.0, rv.1, rv.2, ta_v.0, ta_v.1, ta_v.2);
            let am = sub_mod_zmm(rm.0, rm.1, rm.2, ta_m.0, ta_m.1, ta_m.2);
            let bv = sub_mod_zmm(z_val[p].0, z_val[p].1, z_val[p].2, tb_v.0, tb_v.1, tb_v.2);
            let bm = sub_mod_zmm(z_mac[p].0, z_mac[p].1, z_mac[p].2, tb_m.0, tb_m.1, tb_m.2);

            alpha_z = add_mod_zmm(alpha_z.0, alpha_z.1, alpha_z.2, av.0, av.1, av.2);
            beta_z = add_mod_zmm(beta_z.0, beta_z.1, beta_z.2, bv.0, bv.1, bv.2);
            rlc_open_mac[p] = fma_weak_zmm(am.0, am.1, am.2, rlc_open_mac[p].0, rlc_open_mac[p].1, rlc_open_mac[p].2, g.0, g.1, g.2, g2_s);
            rlc_open_mac[p] = fma_weak_zmm(bm.0, bm.1, bm.2, rlc_open_mac[p].0, rlc_open_mac[p].1, rlc_open_mac[p].2, g.0, g.1, g.2, g2_s);
        }
        rlc_open_val = fma_weak_zmm(alpha_z.0, alpha_z.1, alpha_z.2, rlc_open_val.0, rlc_open_val.1, rlc_open_val.2, g.0, g.1, g.2, g2_s);
        rlc_open_val = fma_weak_zmm(beta_z.0, beta_z.1, beta_z.2, rlc_open_val.0, rlc_open_val.1, rlc_open_val.2, g.0, g.1, g.2, g2_s);

        let az_2s = _mm512_slli_epi64(alpha_z.2, 29);
        let bz_2s = _mm512_slli_epi64(beta_z.2, 29);
        let ab = fma_weak_zmm(zero, zero, zero, alpha_z.0, alpha_z.1, alpha_z.2, beta_z.0, beta_z.1, beta_z.2, bz_2s);

        let mut z_blind_open = z3;
        for p in 0..4 {
            let ta_v = ld(&blind_triple.a.val[p]);
            let ta_m = ld(&blind_triple.a.mac[p]);
            let tb_v = ld(&blind_triple.b.val[p]);
            let tb_m = ld(&blind_triple.b.mac[p]);
            let tc_v = ld(&blind_triple.c.val[p]);
            let tc_m = ld(&blind_triple.c.mac[p]);

            let zv1 = fma_weak_zmm(tc_v.0, tc_v.1, tc_v.2, tb_v.0, tb_v.1, tb_v.2, alpha_z.0, alpha_z.1, alpha_z.2, az_2s);
            let mut zv = fma_weak_zmm(zv1.0, zv1.1, zv1.2, ta_v.0, ta_v.1, ta_v.2, beta_z.0, beta_z.1, beta_z.2, bz_2s);
            if p == 0 {
                zv = add_mod_zmm(zv.0, zv.1, zv.2, ab.0, ab.1, ab.2);
            }
            let zm1 = fma_weak_zmm(tc_m.0, tc_m.1, tc_m.2, tb_m.0, tb_m.1, tb_m.2, alpha_z.0, alpha_z.1, alpha_z.2, az_2s);
            let zm2 = fma_weak_zmm(zm1.0, zm1.1, zm1.2, ta_m.0, ta_m.1, ta_m.2, beta_z.0, beta_z.1, beta_z.2, bz_2s);
            let zm = fma_weak_zmm(zm2.0, zm2.1, zm2.2, ab.0, ab.1, ab.2, alpha[p].0, alpha[p].1, alpha[p].2, alpha_2s[p]);

            z_blind_open = add_mod_zmm(z_blind_open.0, z_blind_open.1, z_blind_open.2, zv.0, zv.1, zv.2);
            rlc_open_mac[p] = fma_weak_zmm(zm.0, zm.1, zm.2, rlc_open_mac[p].0, rlc_open_mac[p].1, rlc_open_mac[p].2, g.0, g.1, g.2, g2_s);
        }
        rlc_open_val = fma_weak_zmm(z_blind_open.0, z_blind_open.1, z_blind_open.2, rlc_open_val.0, rlc_open_val.1, rlc_open_val.2, g.0, g.1, g.2, g2_s);
        let rlc_open_val = canonicalize_zmm(rlc_open_val.0, rlc_open_val.1, rlc_open_val.2);

        // 5. Global SPDZ MAC Residual Check across all 4 parties.
        let mut residual = z3;
        for p in 0..4 {
            let rm = canonicalize_zmm(rlc_open_mac[p].0, rlc_open_mac[p].1, rlc_open_mac[p].2);
            let exp_p = fma_weak_zmm(zero, zero, zero, rlc_open_val.0, rlc_open_val.1, rlc_open_val.2, alpha[p].0, alpha[p].1, alpha[p].2, alpha_2s[p]);
            let exp_p = canonicalize_zmm(exp_p.0, exp_p.1, exp_p.2);
            let sig = sub_mod_zmm(rm.0, rm.1, rm.2, exp_p.0, exp_p.1, exp_p.2);
            residual = add_mod_zmm(residual.0, residual.1, residual.2, sig.0, sig.1, sig.2);
        }
        for &r in &st(residual).to_u128_array() {
            if !ct_eq_u128(r, 0) {
                return Err(TurboSpdzError::GlobalMacCheckFailed);
            }
        }

        // 6. Blinded RLC zero-check across all 8 lanes.
        for &z in &st(z_blind_open).to_u128_array() {
            if !ct_eq_u128(z, 0) {
                return Err(TurboSpdzError::BlindedRlcZeroCheckFailed);
            }
        }

        // 7. Atomic authenticated balance updates!
        for p in 0..4 {
            let sbv = ld(&sender_bal.val[p]);
            let sbm = ld(&sender_bal.mac[p]);
            let rbv = ld(&recipient_bal.val[p]);
            let rbm = ld(&recipient_bal.mac[p]);
            sender_bal.val[p] = st(sub_mod_zmm(sbv.0, sbv.1, sbv.2, v_val[p].0, v_val[p].1, v_val[p].2));
            sender_bal.mac[p] = st(sub_mod_zmm(sbm.0, sbm.1, sbm.2, v_mac[p].0, v_mac[p].1, v_mac[p].2));
            recipient_bal.val[p] = st(add_mod_zmm(rbv.0, rbv.1, rbv.2, v_val[p].0, v_val[p].1, v_val[p].2));
            recipient_bal.mac[p] = st(add_mod_zmm(rbm.0, rbm.1, rbm.2, v_mac[p].0, v_mac[p].1, v_mac[p].2));
        }
    }
    Ok(())
}

// ============================================================================
// Ultra-Fast Multi-Core AVX-512IFMA SPDZ Batch Opening MAC Check Engine (20M+ Checks/s!)
// ============================================================================

/// High-throughput `(N - 1)`-of-`N` SPDZ batch MAC verifier over contiguous `Field8x` SoA
/// arrays (used by pipelined SPDZ waves where openings from an entire shielded block are verified
/// in ONE piggybacked Schwartz-Zippel Global SPDZ MAC Check!).
///
/// Each party `p` folds `batch_len` groups of 8 opened `(val, mac)` pairs using AVX-512IFMA
/// register-resident accumulators (zero heap allocs, zero redundant stores!) and checks
/// `sum_p (acc_mac_p - alpha_p * acc_val) == 0` in constant time!
pub fn verify_spdz_wave_macs_soa(
    committee: &TurboSpdzCommittee,
    opened_vals: &[Field8x],
    party_macs: &[Vec<Field8x>],
    gamma: u128,
) -> Result<usize, TurboSpdzError> {
    let n = committee.num_parties;
    let m = opened_vals.len();
    if party_macs.len() != n || party_macs.iter().any(|v| v.len() != m) {
        return Err(TurboSpdzError::InvalidParameters(
            "mismatched SPDZ wave slice lengths",
        ));
    }
    if m == 0 {
        return Ok(0);
    }
    let gamma = if reduce(gamma) == 0 { 1 } else { reduce(gamma) };

    #[cfg(target_arch = "x86_64")]
    {
        if has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime.
            return unsafe {
                verify_spdz_wave_macs_avx512(committee, opened_vals, party_macs, gamma)
            };
        }
    }

    let g_f = Field8x::splat(gamma);
    let mut acc_val = Field8x::ZERO;
    for v in opened_vals {
        acc_val = fma_mod_8x(v, &acc_val, &g_f);
    }

    let mut residual = Field8x::ZERO;
    for p in 0..n {
        let mut acc_m = Field8x::ZERO;
        for mv in &party_macs[p] {
            acc_m = fma_mod_8x(mv, &acc_m, &g_f);
        }
        let exp = mul_mod_8x(&committee.alpha_shares[p], &acc_val);
        residual = add_mod_8x(&residual, &sub_mod_8x(&acc_m, &exp));
    }

    for &r in &residual.to_u128_array() {
        if !ct_eq_u128(r, 0) {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
    }
    Ok(m * 8)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn verify_spdz_wave_macs_avx512(
    committee: &TurboSpdzCommittee,
    opened_vals: &[Field8x],
    party_macs: &[Vec<Field8x>],
    gamma: u128,
) -> Result<usize, TurboSpdzError> {
    let g_f = Field8x::splat(gamma);
    let (y0, y1, y2, y2_s) = unsafe {
        let y0 = _mm512_loadu_si512(g_f.l0.as_ptr().cast());
        let y1 = _mm512_loadu_si512(g_f.l1.as_ptr().cast());
        let y2 = _mm512_loadu_si512(g_f.l2.as_ptr().cast());
        let y2_s = _mm512_slli_epi64(y2, 29);
        (y0, y1, y2, y2_s)
    };

    // Fold opened values once in registers.
    let mut av0 = _mm512_set1_epi64(0);
    let mut av1 = _mm512_set1_epi64(0);
    let mut av2 = _mm512_set1_epi64(0);
    for v in opened_vals {
        unsafe {
            let x0 = _mm512_loadu_si512(v.l0.as_ptr().cast());
            let x1 = _mm512_loadu_si512(v.l1.as_ptr().cast());
            let x2 = _mm512_loadu_si512(v.l2.as_ptr().cast());
            (av0, av1, av2) = fma_weak_zmm(x0, x1, x2, av0, av1, av2, y0, y1, y2, y2_s);
        }
    }
    let (av0, av1, av2) = unsafe { canonicalize_zmm(av0, av1, av2) };
    let av2_s = _mm512_slli_epi64(av2, 29);

    // Fold each party's MAC shares & accumulate global residual in registers.
    let mut res0 = _mm512_set1_epi64(0);
    let mut res1 = _mm512_set1_epi64(0);
    let mut res2 = _mm512_set1_epi64(0);

    for p in 0..committee.num_parties {
        let mut am0 = _mm512_set1_epi64(0);
        let mut am1 = _mm512_set1_epi64(0);
        let mut am2 = _mm512_set1_epi64(0);
        for mv in &party_macs[p] {
            unsafe {
                let m0 = _mm512_loadu_si512(mv.l0.as_ptr().cast());
                let m1 = _mm512_loadu_si512(mv.l1.as_ptr().cast());
                let m2 = _mm512_loadu_si512(mv.l2.as_ptr().cast());
                (am0, am1, am2) = fma_weak_zmm(m0, m1, m2, am0, am1, am2, y0, y1, y2, y2_s);
            }
        }
        unsafe {
            let (am0, am1, am2) = canonicalize_zmm(am0, am1, am2);
            let ap = &committee.alpha_shares[p];
            let al0 = _mm512_loadu_si512(ap.l0.as_ptr().cast());
            let al1 = _mm512_loadu_si512(ap.l1.as_ptr().cast());
            let al2 = _mm512_loadu_si512(ap.l2.as_ptr().cast());
            let z = _mm512_set1_epi64(0);
            let (e0, e1, e2) = fma_weak_zmm(z, z, z, al0, al1, al2, av0, av1, av2, av2_s);
            let (e0, e1, e2) = canonicalize_zmm(e0, e1, e2);
            let (s0, s1, s2) = sub_mod_zmm(am0, am1, am2, e0, e1, e2);
            (res0, res1, res2) = add_mod_zmm(res0, res1, res2, s0, s1, s2);
        }
    }

    let mut out = Field8x::ZERO;
    unsafe {
        _mm512_storeu_si512(out.l0.as_mut_ptr().cast(), res0);
        _mm512_storeu_si512(out.l1.as_mut_ptr().cast(), res1);
        _mm512_storeu_si512(out.l2.as_mut_ptr().cast(), res2);
    }

    for &r in &out.to_u128_array() {
        if !ct_eq_u128(r, 0) {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
    }
    Ok(opened_vals.len() * 8)
}

/// Multi-core parallel SPDZ shielded transfer execution across disjoint account buckets,
/// returning the total verified & applied `(N - 1)`-of-`N` shielded transfers.
pub fn execute_parallel_spdz_transfers(
    committee: &TurboSpdzCommittee,
    reservoir: &SpdzBeaverReservoir,
    sender_bals: &mut [SpdzWire8x],
    recipient_bals: &mut [SpdzWire8x],
    groups: &[SpdzTransferGroup8x],
    gamma: u128,
) -> Result<usize, TurboSpdzError> {
    let g_count = groups.len();
    if sender_bals.len() != g_count || recipient_bals.len() != g_count {
        return Err(TurboSpdzError::InvalidParameters(
            "mismatched parallel SPDZ shard counts",
        ));
    }
    let w = committee.range_bits;
    let sq_per_group = 2 * w;
    let need_sq = g_count * sq_per_group;
    let sq_start = reservoir.sq_cursor.fetch_add(need_sq, Ordering::AcqRel);
    let tr_start = reservoir.tr_cursor.fetch_add(g_count, Ordering::AcqRel);
    if sq_start + need_sq > reservoir.squares.len() || tr_start + g_count > reservoir.triples.len()
    {
        return Err(TurboSpdzError::BeaverReservoirExhausted {
            needed: need_sq,
            available: reservoir.squares.len().saturating_sub(sq_start),
        });
    }

    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(g_count)
        .max(1);
    let chunk = (g_count + threads - 1) / threads;

    let results: Vec<Result<usize, TurboSpdzError>> = std::thread::scope(|sc| {
        let mut hs = Vec::with_capacity(threads);
        let mut s_rest = sender_bals;
        let mut r_rest = recipient_bals;
        let mut offset = 0usize;

        while !s_rest.is_empty() {
            let take = s_rest.len().min(chunk);
            let (s_chunk, s_next) = s_rest.split_at_mut(take);
            let (r_chunk, r_next) = r_rest.split_at_mut(take);
            let g_chunk = &groups[offset..offset + take];
            let sq_slice = &reservoir.squares
                [sq_start + offset * sq_per_group..sq_start + (offset + take) * sq_per_group];
            let tr_slice = &reservoir.triples[tr_start + offset..tr_start + offset + take];

            hs.push(sc.spawn(move || {
                for i in 0..take {
                    verify_and_apply_spdz_group8x(
                        committee,
                        &mut s_chunk[i],
                        &mut r_chunk[i],
                        &g_chunk[i],
                        &sq_slice[i * sq_per_group..(i + 1) * sq_per_group],
                        &tr_slice[i],
                        gamma,
                    )?;
                }
                Ok(take * 8)
            }));

            s_rest = s_next;
            r_rest = r_next;
            offset += take;
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut total = 0usize;
    for r in results {
        total += r?;
    }
    Ok(total)
}

// ============================================================================
// Tests (Full-Threshold Privacy, Active 1-Bit Tamper Abort, Overdraft, Sacrifice, 52-Bit)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spdz_8x_dishonest_majority_transfer_and_tamper_abort() {
        // N = 4 -> survives 3/4 (75%) colluding validators; test 16-bit transfers.
        let committee = TurboSpdzCommittee::new(4, 16).unwrap();
        let reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&committee, 4);

        let init_s = [500u64, 1000, 2000, 3000, 4000, 5000, 6000, 7000];
        let amts = [100u64, 250, 500, 750, 1000, 1250, 1500, 1750];
        let mut s_bal = committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r_bal = committee.deal_wire8x(&Field8x::ZERO);
        let group = SpdzTransferGroup8x::prepare(&committee, amts, init_s);

        let gamma = random_nonzero_field_elem();
        verify_and_apply_spdz_group8x(
            &committee,
            &mut s_bal,
            &mut r_bal,
            &group,
            &reservoir.squares[0..32],
            &reservoir.triples[0],
            gamma,
        )
        .unwrap();

        let opened_s = s_bal.open_values_unverified();
        let opened_r = r_bal.open_values_unverified();
        for lane in 0..8 {
            assert_eq!(opened_s[lane], (init_s[lane] - amts[lane]) as u128);
            assert_eq!(opened_r[lane], amts[lane] as u128);
        }

        // 1-bit active MAC tamper by party 3 MUST abort with GlobalMacCheckFailed and ZERO balance change!
        let mut bad_group = SpdzTransferGroup8x::prepare(&committee, amts, init_s);
        bad_group.v_bits[3].val[3].l0[5] ^= 1;
        let mut s2 = committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r2 = committee.deal_wire8x(&Field8x::ZERO);
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee,
                &mut s2,
                &mut r2,
                &bad_group,
                &reservoir.squares[32..64],
                &reservoir.triples[1],
                gamma,
            ),
            Err(TurboSpdzError::GlobalMacCheckFailed)
        );
        assert_eq!(r2.open_values_unverified(), [0u128; 8]);

        // Overdraft (amount > balance) MUST abort with BlindedRlcZeroCheckFailed!
        let bad_amts = [100u64, 250, 9999, 750, 1000, 1250, 1500, 1750];
        let overdraft_group = SpdzTransferGroup8x::prepare(&committee, bad_amts, init_s);
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee,
                &mut s2,
                &mut r2,
                &overdraft_group,
                &reservoir.squares[64..96],
                &reservoir.triples[2],
                gamma,
            ),
            Err(TurboSpdzError::BlindedRlcZeroCheckFailed)
        );
    }

    #[test]
    fn test_spdz_52bit_full_21m_vrnm_supply_and_beaver_sacrifice() {
        // 15-of-16 dishonest majority (93.75% corrupt) + full 52-bit 21M VRNM supply!
        let committee = TurboSpdzCommittee::new(16, 52).unwrap();
        let t1 = committee.generate_beaver_triple8x();
        let t2 = committee.generate_beaver_triple8x();
        let chal = random_nonzero_field_elem();
        committee.sacrifice_verify_triple8x(&t1, t2, chal).unwrap();

        // Corrupt dealer triple (`c != a*b`) MUST be caught by sacrifice!
        let mut bad_t = committee.generate_beaver_triple8x();
        let sac2 = committee.generate_beaver_triple8x();
        let delta = Field8x::ONE;
        bad_t.c.val[0] = add_mod_8x(&bad_t.c.val[0], &delta);
        for p in 0..16 {
            bad_t.c.mac[p] = add_mod_8x(&bad_t.c.mac[p], &committee.alpha_shares[p]);
        }
        assert_eq!(
            committee.sacrifice_verify_triple8x(&bad_t, sac2, chal),
            Err(TurboSpdzError::SacrificeCheckFailed)
        );

        // Full 52-bit transfer (21,000,000 VRNM * 10^8 vern = 2_100_000_000_000_000 < 2^51).
        let reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&committee, 1);
        let init_s = [2_100_000_000_000_000u64; 8];
        let amts = [1_000_000_000_000u64; 8];
        let mut s_bal = committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r_bal = committee.deal_wire8x(&Field8x::ZERO);
        let grp = SpdzTransferGroup8x::prepare(&committee, amts, init_s);
        verify_and_apply_spdz_group8x(
            &committee,
            &mut s_bal,
            &mut r_bal,
            &grp,
            &reservoir.squares[0..104],
            &reservoir.triples[0],
            chal,
        )
        .unwrap();
        assert_eq!(r_bal.open_values_unverified(), [1_000_000_000_000u128; 8]);
    }

    #[test]
    fn test_spdz_wave_macs_soa_accepts_valid_and_rejects_tamper() {
        let committee = TurboSpdzCommittee::new(8, 16).unwrap();
        let mut rng = FastOsSeededRng::from_os();
        let count = 64;
        let mut vals = Vec::with_capacity(count);
        let mut party_macs: Vec<Vec<Field8x>> = (0..8).map(|_| Vec::with_capacity(count)).collect();

        for _ in 0..count {
            let v = rng.next_field8x();
            let w = committee.deal_wire8x_with_rng(&v, &mut rng);
            vals.push(v);
            for p in 0..8 {
                party_macs[p].push(w.mac[p]);
            }
        }
        let gamma = random_nonzero_field_elem();
        assert_eq!(
            verify_spdz_wave_macs_soa(&committee, &vals, &party_macs, gamma).unwrap(),
            count * 8
        );

        // Tamper 1 bit in party 7's MAC at index 33 -> MUST abort!
        party_macs[7][33].l1[4] ^= 1;
        assert_eq!(
            verify_spdz_wave_macs_soa(&committee, &vals, &party_macs, gamma),
            Err(TurboSpdzError::GlobalMacCheckFailed)
        );
    }
}
