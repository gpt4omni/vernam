//! Ring 4 Certified Randomness Primitives (`#![no_std]`, `#![forbid(unsafe_code)]`,
//! ZERO floating-point math):
//! - Exact integer cross-multiplied rational Bell/CHSH verifier (`verify_chsh_rational`)
//! - Permissionless 2-tier `CertifiedEntropyBudget` (Commodity VPS Tier 1 + optional CHSH Tier 2)
//! - Chor-Goldreich / Dodis bilinear-Toeplitz 2-source extractor over `F_(2^127 - 1)`
//!   (default `d = 64, L = 17` and configurable slices)
//! - 1-of-M uniform-survival multi-source entropy mixer.

use crate::field::{PublicField, SecretField, add_mod, mul_mod, reduce};

/// Default bilinear-Toeplitz input dimension `d = 64` field elements for source `u`.
pub const BILINEAR_TOEPLITZ_D: usize = 64;

/// Default bilinear-Toeplitz output length `L = 17` extracted field elements.
pub const BILINEAR_TOEPLITZ_L: usize = 17;

/// Default bilinear-Toeplitz full-rank non-cyclic source `v` length `d + L - 1 = 80`.
pub const BILINEAR_TOEPLITZ_V_LEN: usize = BILINEAR_TOEPLITZ_D + BILINEAR_TOEPLITZ_L - 1;

/// Bounded retry count on transient NIST SP 800-90B health-check alerts (`HIGH-04`).
pub const MAX_ENTROPY_RETRIES: u8 = 3;

/// Conservative integer linear lower-bound tangent slope (`360` millibits per unit of
/// `|S| - threshold`), strictly below the exact convex Pironio-Acin derivative at `S = 2`:
/// `H'_min(2) = 1 / (4 ln 2) ~= 360.674` millibits (`MED-01`).
pub const CHSH_CONSERVATIVE_SLOPE_MILLIBITS: u128 = 360;

/// Minimum finite-size trial count required per Bell/CHSH setting (`4 * 100 = 400` trials total)
/// so degenerate single-trial transcripts cannot certify randomness (`MED-01`).
pub const CHSH_MIN_TRIALS_PER_SETTING: u64 = 100;

/// Errors returned by certified randomness and extractor primitives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RandomnessError {
    /// One of the 4 CHSH measurement settings had zero trials (`n_xy == 0`) or `eq > n`.
    InvalidChshCounts,
    /// CHSH value failed to strictly exceed the requested rational violation threshold.
    ChshViolationBelowThreshold,
    /// CHSH value exceeded the quantum Tsirelson bound (`S^2 > 8`), indicating tampered counts.
    ChshExceedsTsirelsonBound,
    /// Arithmetic overflow during exact integer rational reduction.
    ArithmeticOverflow,
    /// Invalid source/seed/output slice lengths for bilinear-Toeplitz extraction.
    InvalidExtractorDimensions,
    /// Zero healthy private entropy sources remain after bounded retry degradation.
    NoHealthyEntropySources,
    /// Multi-source mixer received an empty source set or mismatched slice lengths.
    EmptySources,
}

/// Measurement trial counts `(total_trials, equal_outcomes)` for one Bell/CHSH setting `(x, y)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChshSettingCounts {
    pub trials: u64,
    pub equal_outcomes: u64,
}

/// Complete 4-setting Bell/CHSH raw count transcript for `(0,0), (0,1), (1,0), (1,1)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChshTranscript {
    pub s00: ChshSettingCounts,
    pub s01: ChshSettingCounts,
    pub s10: ChshSettingCounts,
    pub s11: ChshSettingCounts,
}

/// Exact integer-only rational verification result for a Bell/CHSH transcript.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedChshReceipt {
    /// Reduced numerator of `|S| = |E_00 + E_01 + E_10 - E_11|`.
    pub s_abs_num: u128,
    /// Reduced positive denominator of `|S|`.
    pub s_den: u128,
    /// Total trials across all 4 settings.
    pub total_trials: u64,
    /// Conservative integer lower bound on certified min-entropy per trial in milli-bits
    /// (e.g. `1_000` = 1.000 bit/trial).
    pub certified_millibits_per_trial: u32,
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

const fn add_rat_i128(n1: i128, d1: i128, n2: i128, d2: i128) -> Result<(i128, i128), RandomnessError> {
    let g = gcd_u128(d1.unsigned_abs(), d2.unsigned_abs()) as i128;
    let d1_red = d1 / g;
    let d2_red = d2 / g;
    let Some(lhs) = n1.checked_mul(d2_red) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let Some(rhs) = n2.checked_mul(d1_red) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let Some(num) = lhs.checked_add(rhs) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let Some(den) = d1_red.checked_mul(d2) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let g2 = gcd_u128(num.unsigned_abs(), den.unsigned_abs()) as i128;
    if g2 == 0 {
        Ok((0, 1))
    } else {
        Ok((num / g2, den / g2))
    }
}

const fn setting_corr_rat(c: ChshSettingCounts) -> Result<(i128, i128), RandomnessError> {
    if c.trials < CHSH_MIN_TRIALS_PER_SETTING || c.equal_outcomes > c.trials {
        return Err(RandomnessError::InvalidChshCounts);
    }
    // E_xy = (2 * eq - n) / n
    let num = 2i128 * (c.equal_outcomes as i128) - (c.trials as i128);
    let den = c.trials as i128;
    let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs()) as i128;
    Ok((num / g, den / g))
}

/// Pure integer cross-multiplied rational Bell/CHSH verifier (ZERO floating-point math!).
///
/// Computes exact `S = E_00 + E_01 + E_10 - E_11` as a reduced rational `s_abs_num / s_den`,
/// checks:
/// 1. Finite-size minimum trials per setting (`trials >= CHSH_MIN_TRIALS_PER_SETTING`).
/// 2. `|S| > threshold_num / threshold_den` (with `threshold >= 2/1` classical bound + statistical
///    confidence margin), via cross-multiplication `s_abs_num * threshold_den > threshold_num * s_den`.
/// 3. Tsirelson physical bound `|S|^2 <= 8` (`s_abs_num^2 <= 8 * s_den^2`).
/// 4. Derives a sound integer min-entropy lower bound in milli-bits per trial using the
///    conservative tangent slope `360 < 1 / (4 ln 2) ~= 360.674` millibits per unit of
///    `(|S| - threshold) <= (|S| - 2)`, strictly below the convex Pironio-Acin curve
///    `H_min(S) = 1 - log2(1 + sqrt(2 - S^2 / 4))` everywhere on `(2, 2*sqrt(2)]` (`MED-01`).
pub const fn verify_chsh_rational(
    transcript: &ChshTranscript,
    threshold_num: u128,
    threshold_den: u128,
) -> Result<VerifiedChshReceipt, RandomnessError> {
    if threshold_den == 0 {
        return Err(RandomnessError::ChshViolationBelowThreshold);
    }
    let Some(two_threshold_den) = threshold_den.checked_mul(2) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    if threshold_num < two_threshold_den {
        return Err(RandomnessError::ChshViolationBelowThreshold);
    }

    let (n00, d00) = match setting_corr_rat(transcript.s00) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (n01, d01) = match setting_corr_rat(transcript.s01) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (n10, d10) = match setting_corr_rat(transcript.s10) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (n11, d11) = match setting_corr_rat(transcript.s11) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let (na, da) = match add_rat_i128(n00, d00, n01, d01) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (nb, db) = match add_rat_i128(n10, d10, -n11, d11) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (ns, ds) = match add_rat_i128(na, da, nb, db) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let s_abs_num = ns.unsigned_abs();
    let s_den = ds.unsigned_abs();

    // Cross-multiplied strict inequality: |S| > threshold_num / threshold_den
    let Some(lhs) = s_abs_num.checked_mul(threshold_den) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let Some(rhs) = threshold_num.checked_mul(s_den) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    if lhs <= rhs {
        return Err(RandomnessError::ChshViolationBelowThreshold);
    }

    // Tsirelson bound check: S^2 <= 8 -> s_abs_num^2 <= 8 * s_den^2
    let Some(s_num_sq) = s_abs_num.checked_mul(s_abs_num) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let Some(s_den_sq) = s_den.checked_mul(s_den) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let Some(tsirelson_rhs) = s_den_sq.checked_mul(8) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    if s_num_sq > tsirelson_rhs {
        return Err(RandomnessError::ChshExceedsTsirelsonBound);
    }

    let Some(t01) = transcript.s00.trials.checked_add(transcript.s01.trials) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let Some(t012) = t01.checked_add(transcript.s10.trials) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let Some(total_trials) = t012.checked_add(transcript.s11.trials) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };

    // MED-01: Sound convex Pironio-Acin lower bound using excess strictly above the
    // statistical confidence threshold `threshold = threshold_num / threshold_den >= 2`:
    //   excess = |S| - threshold = (lhs - rhs) / (s_den * threshold_den) <= |S| - 2
    //   H_min(|S|) >= H'_min(2) * (|S| - 2) ~= 360.674 * (|S| - 2) >= 360 * excess (millibits).
    // Aligned bit-for-bit with `CertifiedRandomness.lean::verifyChshMillibits`.
    let excess_above_threshold_num = lhs - rhs;
    let Some(excess_den) = s_den.checked_mul(threshold_den) else {
        return Err(RandomnessError::ArithmeticOverflow);
    };
    let g_ex = gcd_u128(excess_above_threshold_num, excess_den);
    let ex_num_red = excess_above_threshold_num / g_ex;
    let ex_den_red = excess_den / g_ex;
    let millibits = match ex_num_red.checked_mul(CHSH_CONSERVATIVE_SLOPE_MILLIBITS) {
        Some(v) => {
            let mb = v / ex_den_red;
            if mb > 298 { 298u32 } else { mb as u32 }
        }
        None => {
            // Safe downward-rounded fallback when reduced denominator is huge.
            let step = ex_den_red / CHSH_CONSERVATIVE_SLOPE_MILLIBITS + 1;
            let mb = ex_num_red / step;
            if mb > 298 { 298u32 } else { mb as u32 }
        }
    };

    Ok(VerifiedChshReceipt {
        s_abs_num,
        s_den,
        total_trials,
        certified_millibits_per_trial: millibits,
    })
}

/// Permissionless two-tier entropy operating policy (`HIGH-04`).
///
/// Tier 1 supports 100% commodity VPS/home validators without specialized QRNG hardware;
/// Tier 2 boosts entropy with optional Bell/CHSH hardware receipts with zero consensus bias.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntropyTier {
    /// Commodity VPS / bare-metal multi-source OS CSPRNG + jitter + public beacon seed.
    CommodityVpsTier1,
    /// Tier 1 augmented with verified integer-rational Bell/CHSH hardware receipt.
    BellChshBoostedTier2,
}

/// Certified entropy budget and health tracker enforcing bounded `K = 3` retries and
/// graceful per-source degradation (halting ONLY if zero healthy private sources remain).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CertifiedEntropyBudget {
    tier: EntropyTier,
    healthy_private_sources: u8,
    degraded_sources: u8,
    retry_attempts: u8,
    estimated_min_entropy_bits: u32,
    hypervisor_advisory: bool,
}

impl CertifiedEntropyBudget {
    /// Initialize a Tier 1 permissionless commodity-VPS entropy budget.
    pub const fn new_commodity_tier1(
        healthy_private_sources: u8,
        estimated_min_entropy_bits: u32,
        hypervisor_advisory: bool,
    ) -> Result<Self, RandomnessError> {
        if healthy_private_sources == 0 {
            return Err(RandomnessError::NoHealthyEntropySources);
        }
        Ok(Self {
            tier: EntropyTier::CommodityVpsTier1,
            healthy_private_sources,
            degraded_sources: 0,
            retry_attempts: 0,
            estimated_min_entropy_bits,
            hypervisor_advisory,
        })
    }

    /// Upgrade to Tier 2 using an independently verified rational Bell/CHSH receipt.
    pub fn apply_chsh_boost(&mut self, receipt: &VerifiedChshReceipt) {
        let bonus_u128 = (receipt.total_trials as u128)
            .saturating_mul(receipt.certified_millibits_per_trial as u128)
            / 1_000;
        let bonus_bits = u32::try_from(bonus_u128).unwrap_or(u32::MAX);
        self.estimated_min_entropy_bits = self.estimated_min_entropy_bits.saturating_add(bonus_bits);
        self.tier = EntropyTier::BellChshBoostedTier2;
    }

    /// Record a transient health-check failure on one source with bounded `MAX_ENTROPY_RETRIES = 3`.
    /// Degrades ONLY the failed source once retries are exhausted; returns `Err` ONLY if zero
    /// healthy private sources remain.
    pub fn record_source_alert(&mut self) -> Result<(), RandomnessError> {
        self.retry_attempts = self.retry_attempts.saturating_add(1);
        if self.retry_attempts >= MAX_ENTROPY_RETRIES {
            self.retry_attempts = 0;
            if self.healthy_private_sources <= 1 {
                self.healthy_private_sources = 0;
                self.degraded_sources = self.degraded_sources.saturating_add(1);
                return Err(RandomnessError::NoHealthyEntropySources);
            }
            self.healthy_private_sources -= 1;
            self.degraded_sources = self.degraded_sources.saturating_add(1);
        }
        Ok(())
    }

    #[inline(always)]
    pub const fn tier(&self) -> EntropyTier {
        self.tier
    }

    #[inline(always)]
    pub const fn healthy_private_sources(&self) -> u8 {
        self.healthy_private_sources
    }

    #[inline(always)]
    pub const fn estimated_min_entropy_bits(&self) -> u32 {
        self.estimated_min_entropy_bits
    }

    #[inline(always)]
    pub const fn hypervisor_advisory(&self) -> bool {
        self.hypervisor_advisory
    }
}

/// General Chor-Goldreich / Dodis full-rank non-cyclic bilinear-Toeplitz 2-source extractor
/// over `F_(2^127 - 1)` (`HIGH-18`).
///
/// For independent sources `u: &[SecretField]` of length `d` and `v: &[SecretField]` of
/// length `d + l - 1`, and optional public Toeplitz seed `public_seed` of length `>= d + l - 1`
/// (or empty for pure 2-source bilinear-Toeplitz extraction):
/// computes `out[k] = sum_{i=0..d} u[i] * v[(l - 1 - k) + i] + seed_mix` in `F_(2^127 - 1)`.
///
/// Every non-zero linear combination of the `l` shift matrices has full rank `d` over
/// `F_(2^127 - 1)` (eliminating the rank-drop flaw of cyclic circulant shifts).
pub fn extract_bilinear_toeplitz(
    u: &[SecretField],
    v: &[SecretField],
    public_seed: &[PublicField],
    out: &mut [SecretField],
) -> Result<(), RandomnessError> {
    let d = u.len();
    let l = out.len();
    if d == 0 || l == 0 {
        return Err(RandomnessError::InvalidExtractorDimensions);
    }
    let Some(expected_v_len) = d.checked_add(l - 1) else {
        return Err(RandomnessError::InvalidExtractorDimensions);
    };
    if v.len() != expected_v_len {
        return Err(RandomnessError::InvalidExtractorDimensions);
    }
    if !public_seed.is_empty() && public_seed.len() < expected_v_len {
        return Err(RandomnessError::InvalidExtractorDimensions);
    }

    let mut k = 0usize;
    while k < l {
        let row_offset = (l - 1) - k;
        let mut acc = 0u128;
        let mut i = 0usize;
        while i < d {
            let v_idx = row_offset + i;
            let prod = mul_mod(u[i].raw_internal(), v[v_idx].raw_internal());
            if public_seed.is_empty() {
                acc = add_mod(acc, prod);
            } else {
                let s = public_seed[v_idx].as_u128();
                acc = add_mod(acc, add_mod(prod, mul_mod(s, u[i].raw_internal())));
            }
            i += 1;
        }
        out[k] = SecretField::reduce_from(acc);
        k += 1;
    }
    Ok(())
}

/// Fixed-dimension default Chor-Goldreich / Dodis bilinear-Toeplitz 2-source extractor
/// (`d = 64, L = 17, |v| = 80` over `F_(2^127 - 1)`).
pub fn extract_bilinear_toeplitz_default(
    u: &[SecretField; BILINEAR_TOEPLITZ_D],
    v: &[SecretField; BILINEAR_TOEPLITZ_V_LEN],
    public_seed: &[PublicField],
) -> Result<[SecretField; BILINEAR_TOEPLITZ_L], RandomnessError> {
    let mut out: [SecretField; BILINEAR_TOEPLITZ_L] =
        [const { SecretField::ZERO }; BILINEAR_TOEPLITZ_L];
    extract_bilinear_toeplitz(u, v, public_seed, &mut out)?;
    Ok(out)
}

/// 1-of-M uniform-survival field mixer: adds `M` independent entropy sources componentwise
/// modulo `PRIME_P`. If ANY single source is uniform and independent of the remaining `M - 1`
/// compromised sources, the output is strictly uniform in `F_(2^127 - 1)`.
pub fn mix_1_of_m_sources(
    sources: &[&[SecretField]],
    out: &mut [SecretField],
) -> Result<(), RandomnessError> {
    if sources.is_empty() || out.is_empty() {
        return Err(RandomnessError::EmptySources);
    }
    let len = out.len();
    let mut s = 0usize;
    while s < sources.len() {
        if sources[s].len() != len {
            return Err(RandomnessError::EmptySources);
        }
        s += 1;
    }

    let mut i = 0usize;
    while i < len {
        let mut acc = 0u128;
        let mut m = 0usize;
        while m < sources.len() {
            acc = add_mod(acc, reduce(sources[m][i].raw_internal()));
            m += 1;
        }
        out[i] = SecretField::reduce_from(acc);
        i += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chsh_rational_verifier_zero_floats() {
        // Ideal quantum violation near S ~= 2.8 (E00=E01=E10=0.7, E11=-0.7 -> S = 2.8)
        let good = ChshTranscript {
            s00: ChshSettingCounts { trials: 1000, equal_outcomes: 850 }, // E = 0.7
            s01: ChshSettingCounts { trials: 1000, equal_outcomes: 850 }, // E = 0.7
            s10: ChshSettingCounts { trials: 1000, equal_outcomes: 850 }, // E = 0.7
            s11: ChshSettingCounts { trials: 1000, equal_outcomes: 150 }, // E = -0.7
        };
        let receipt = verify_chsh_rational(&good, 21, 10).unwrap(); // threshold 2.1
        assert_eq!(receipt.s_abs_num, 14);
        assert_eq!(receipt.s_den, 5);
        assert_eq!(receipt.total_trials, 4000);
        // MED-01: slope 360 * (2.8 - 2.1) = 360 * 0.7 = 252 millibits (< exact Pironio-Acin!).
        assert_eq!(receipt.certified_millibits_per_trial, 252);

        // MED-01: Verify strict Pironio-Acin lower bound across (2, 2.432) where old slope 500
        // overestimated true min-entropy (H_min(2.10) ~= 38.477 mb, H_min(2.20) ~= 82.515 mb):
        // S = 2.10 (E00=E01=E10=0.525, E11=-0.525) with threshold 2/1 -> 360 * 0.10 = 36 <= 38.477!
        let s_210 = ChshTranscript {
            s00: ChshSettingCounts { trials: 400, equal_outcomes: 305 }, // E = 210/400 = 0.525
            s01: ChshSettingCounts { trials: 400, equal_outcomes: 305 },
            s10: ChshSettingCounts { trials: 400, equal_outcomes: 305 },
            s11: ChshSettingCounts { trials: 400, equal_outcomes: 95 },  // E = -0.525
        };
        let r210 = verify_chsh_rational(&s_210, 2, 1).unwrap();
        assert_eq!(r210.certified_millibits_per_trial, 36);

        // S = 2.20 (E00=E01=E10=0.55, E11=-0.55) with threshold 2/1 -> 360 * 0.20 = 72 <= 82.515!
        let s_220 = ChshTranscript {
            s00: ChshSettingCounts { trials: 200, equal_outcomes: 155 }, // E = 0.55
            s01: ChshSettingCounts { trials: 200, equal_outcomes: 155 },
            s10: ChshSettingCounts { trials: 200, equal_outcomes: 155 },
            s11: ChshSettingCounts { trials: 200, equal_outcomes: 45 },  // E = -0.55
        };
        let r220 = verify_chsh_rational(&s_220, 2, 1).unwrap();
        assert_eq!(r220.certified_millibits_per_trial, 72);

        // Negative violation S = -2.8 yields identical |S| = 2.8 receipt!
        let neg_good = ChshTranscript {
            s00: ChshSettingCounts { trials: 1000, equal_outcomes: 150 },
            s01: ChshSettingCounts { trials: 1000, equal_outcomes: 150 },
            s10: ChshSettingCounts { trials: 1000, equal_outcomes: 150 },
            s11: ChshSettingCounts { trials: 1000, equal_outcomes: 850 },
        };
        let neg_receipt = verify_chsh_rational(&neg_good, 21, 10).unwrap();
        assert_eq!(neg_receipt, receipt);

        // MED-01: Below finite-size minimum trials per setting (< 100) MUST fail InvalidChshCounts!
        let too_small = ChshTranscript {
            s00: ChshSettingCounts { trials: 10, equal_outcomes: 9 },
            s01: ChshSettingCounts { trials: 10, equal_outcomes: 9 },
            s10: ChshSettingCounts { trials: 10, equal_outcomes: 9 },
            s11: ChshSettingCounts { trials: 10, equal_outcomes: 1 },
        };
        assert_eq!(
            verify_chsh_rational(&too_small, 2, 1),
            Err(RandomnessError::InvalidChshCounts)
        );

        // Classical ceiling S = 2.0 MUST fail strict violation > 2.0.
        let classical = ChshTranscript {
            s00: ChshSettingCounts { trials: 100, equal_outcomes: 100 },
            s01: ChshSettingCounts { trials: 100, equal_outcomes: 100 },
            s10: ChshSettingCounts { trials: 100, equal_outcomes: 50 },
            s11: ChshSettingCounts { trials: 100, equal_outcomes: 50 },
        };
        assert_eq!(
            verify_chsh_rational(&classical, 2, 1),
            Err(RandomnessError::ChshViolationBelowThreshold)
        );

        // Super-quantum tampered S = 4.0 > 2*sqrt(2) MUST fail Tsirelson bound!
        let super_quantum = ChshTranscript {
            s00: ChshSettingCounts { trials: 100, equal_outcomes: 100 },
            s01: ChshSettingCounts { trials: 100, equal_outcomes: 100 },
            s10: ChshSettingCounts { trials: 100, equal_outcomes: 100 },
            s11: ChshSettingCounts { trials: 100, equal_outcomes: 0 },
        };
        assert_eq!(
            verify_chsh_rational(&super_quantum, 2, 1),
            Err(RandomnessError::ChshExceedsTsirelsonBound)
        );
        // HIGH-02: Overflowing threshold_den >= 2^127 MUST return ArithmeticOverflow,
        // never wrap `2 * threshold_den` to 0 and certify classical transcripts!
        assert_eq!(
            verify_chsh_rational(&classical, 1, 1u128 << 127),
            Err(RandomnessError::ArithmeticOverflow)
        );
        assert_eq!(
            verify_chsh_rational(&good, u128::MAX, u128::MAX),
            Err(RandomnessError::ArithmeticOverflow)
        );
    }

    #[test]
    fn test_bilinear_toeplitz_default_d64_l17_and_budget() {
        let mut u: [SecretField; BILINEAR_TOEPLITZ_D] =
            [const { SecretField::ZERO }; BILINEAR_TOEPLITZ_D];
        let mut v: [SecretField; BILINEAR_TOEPLITZ_V_LEN] =
            [const { SecretField::ZERO }; BILINEAR_TOEPLITZ_V_LEN];
        for i in 0..BILINEAR_TOEPLITZ_D {
            u[i] = SecretField::new((i as u128) * 17 + 3).unwrap();
        }
        for i in 0..BILINEAR_TOEPLITZ_V_LEN {
            v[i] = SecretField::new((i as u128) * 31 + 11).unwrap();
        }
        let extracted = extract_bilinear_toeplitz_default(&u, &v, &[]).unwrap();
        assert!(!extracted[0].ct_eq(&extracted[1]));

        // Truncated v of length d (instead of d + L - 1) MUST be rejected!
        let mut short_out: [SecretField; BILINEAR_TOEPLITZ_L] =
            [const { SecretField::ZERO }; BILINEAR_TOEPLITZ_L];
        assert_eq!(
            extract_bilinear_toeplitz(&u, &v[..BILINEAR_TOEPLITZ_D], &[], &mut short_out),
            Err(RandomnessError::InvalidExtractorDimensions)
        );

        // Verify non-cyclic full-rank Toeplitz shift: altering v[d + L - 2] changes out[0]
        // without changing out[L - 1] (proving tail elements are used and not cyclically wrapped).
        let mut v2: [SecretField; BILINEAR_TOEPLITZ_V_LEN] =
            [const { SecretField::ZERO }; BILINEAR_TOEPLITZ_V_LEN];
        for i in 0..BILINEAR_TOEPLITZ_V_LEN {
            v2[i] = v[i].duplicate();
        }
        v2[BILINEAR_TOEPLITZ_V_LEN - 1] =
            v2[BILINEAR_TOEPLITZ_V_LEN - 1].add_public(PublicField::from_u64(1));
        let extracted2 = extract_bilinear_toeplitz_default(&u, &v2, &[]).unwrap();
        assert!(!extracted[0].ct_eq(&extracted2[0]));
        assert!(extracted[BILINEAR_TOEPLITZ_L - 1].ct_eq(&extracted2[BILINEAR_TOEPLITZ_L - 1]));

        let mut budget = CertifiedEntropyBudget::new_commodity_tier1(2, 256, true).unwrap();
        assert_eq!(budget.tier(), EntropyTier::CommodityVpsTier1);
        assert!(budget.hypervisor_advisory());
        // HIGH-02: Huge trial count saturates bonus_bits cleanly to u32::MAX (no wrap truncation).
        let huge_receipt = VerifiedChshReceipt {
            s_abs_num: 14,
            s_den: 5,
            total_trials: u64::MAX,
            certified_millibits_per_trial: 400,
        };
        budget.apply_chsh_boost(&huge_receipt);
        assert_eq!(budget.estimated_min_entropy_bits(), u32::MAX);
        assert_eq!(budget.tier(), EntropyTier::BellChshBoostedTier2);

        // Bounded K=3 retries degrade 1 source without halting while 1 healthy source remains.
        budget.record_source_alert().unwrap();
        budget.record_source_alert().unwrap();
        budget.record_source_alert().unwrap();
        assert_eq!(budget.healthy_private_sources(), 1);
    }
}
