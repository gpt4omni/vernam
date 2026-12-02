//! Confidential Blind-Compute Fair-Exchange Escrow over `(N - 1)`-of-`N` SPDZ (`std`-only).
//!
//! Enables an AI buyer and an AI compute provider to perform **fair-exchange confidential compute**
//! (inference, private scoring, tool execution) without leaking prompts, datasets, or model
//! weights to ANY coalition of `N - 1` colluding validators!
//!
//! # Protocol Flow (`P = NP`-Proof SPDZ)
//! 1. **Lock Escrow**: Buyer locks `payment_amount` in [`BlindComputeEscrow`] with `deadline_epoch`
//!    and secret-shares private input vector `[x_0..x_{k-1}]` into `(N - 1)`-of-`N` SPDZ shares.
//! 2. **Provider Blind Execution**: Provider supplies secret-shared model weights `[w_0..w_{k-1}]`
//!    plus claimed authenticated output `[y_claimed]` and executes oblivious SPDZ inner-product
//!    inference `[y_actual] = sum_j [w_j] * [x_j] + [bias]` using sacrificed Beaver triples.
//! 3. **Oblivious Verification & Fair Settlement**:
//!    - Committee opens ONLY the randomized residual `[err] = [rho] * ([y_claimed] - [y_actual])`
//!      (with fresh uniform non-zero `[rho]`), leaking **0 bits** about inputs, weights, or
//!      even the true output to `N - 1` colluding validators!
//!    - If `err == 0` with valid SPDZ global MACs -> **atomic release** of `payment_amount` to
//!      provider AND delivery of verified `[y_claimed]` output shares to buyer.
//!    - If `err != 0` -> **atomic 100% refund** to buyer (cheating provider gets 0).
//!    - If `current_epoch > deadline_epoch` before settlement -> **deterministic L1 timeout
//!      refund** 100% to buyer (provider liveness failure cannot lock buyer funds!).
//!
//! Zero external crates.

use std::fmt;

use crate::ct_hardening::ct_eq_u128;
use crate::field::random_nonzero_field_elem;
use crate::spdz_mpc::{
    AuthBeaverTriple, AuthValue, BlameCertificate, SpdzCommitmentScheme, SpdzError,
    SpdzProtocolEngine,
};

/// Lifecycle state of a [`BlindComputeEscrow`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EscrowState {
    Locked,
    ReleasedToProvider,
    RefundedInvalidCompute,
    RefundedTimeout,
    AbortedMacTamper,
}

/// Final settlement outcome of a [`BlindComputeEscrow`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlindEscrowOutcome {
    pub escrow_id: u64,
    pub state: EscrowState,
    pub provider_payout: u64,
    pub buyer_refund: u64,
    pub verified_output_shares: Option<AuthValue>,
}

/// Errors emitted by [`BlindComputeEscrow`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BlindEscrowError {
    InvalidParameters(&'static str),
    AlreadySettled(EscrowState),
    DeadlineNotReached { current_epoch: u64, deadline_epoch: u64 },
    DeadlineExpired { current_epoch: u64, deadline_epoch: u64 },
    InsufficientTriples { needed: usize, available: usize },
    Spdz(SpdzError),
    Blame(BlameCertificate),
}

impl fmt::Display for BlindEscrowError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for BlindEscrowError {}

impl From<SpdzError> for BlindEscrowError {
    fn from(e: SpdzError) -> Self {
        match e {
            SpdzError::Blame(b) => Self::Blame(b),
            other => Self::Spdz(other),
        }
    }
}

impl From<BlameCertificate> for BlindEscrowError {
    fn from(b: BlameCertificate) -> Self {
        Self::Blame(b)
    }
}

/// Confidential Blind-Compute Fair-Exchange Escrow over `(N - 1)`-of-`N` SPDZ.
pub struct BlindComputeEscrow {
    pub escrow_id: u64,
    pub buyer_addr: [u8; 32],
    pub provider_addr: [u8; 32],
    pub payment_amount: u64,
    pub deadline_epoch: u64,
    pub state: EscrowState,
    buyer_inputs: Vec<AuthValue>,
}

impl BlindComputeEscrow {
    /// Lock `payment_amount` and secret-shared buyer inputs `[x_0..x_{k-1}]` in escrow.
    pub fn lock(
        escrow_id: u64,
        buyer_addr: [u8; 32],
        provider_addr: [u8; 32],
        payment_amount: u64,
        deadline_epoch: u64,
        buyer_inputs: Vec<AuthValue>,
    ) -> Result<Self, BlindEscrowError> {
        if payment_amount == 0 || buyer_inputs.is_empty() {
            return Err(BlindEscrowError::InvalidParameters(
                "payment_amount must be > 0 and buyer_inputs non-empty",
            ));
        }
        Ok(Self {
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            deadline_epoch,
            state: EscrowState::Locked,
            buyer_inputs,
        })
    }

    #[inline]
    pub fn input_dim(&self) -> usize {
        self.buyer_inputs.len()
    }

    /// Execute oblivious SPDZ linear/inference verification:
    ///   `[y_actual] = [bias] + sum_{j=0}^{k-1} [weights[j]] * [buyer_inputs[j]] (mod P)`
    ///   `[err]      = [rho] * ([claimed_output] - [y_actual])` (where `rho != 0` is fresh random)
    ///
    /// Consumes `k + 1` sacrificed [`AuthBeaverTriple`]s (`k` for the dot product, `1` for
    /// `[rho]`-blinding so `N - 1` validators learn **0 bits** about the residual magnitude when
    /// `claimed != actual`!).
    ///
    /// - If `err == 0` with valid SPDZ MACs -> releases `payment_amount` to provider + returns
    ///   verified `claimed_output` shares to buyer.
    /// - If `err != 0` with valid SPDZ MACs -> refunds `payment_amount` 100% to buyer.
    /// - If ANY validator tampers with ANY share/MAC -> transitions to `AbortedMacTamper` and
    ///   returns `Err(BlindEscrowError::Blame(cert))`.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_and_settle<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        current_epoch: u64,
        engine: &SpdzProtocolEngine,
        provider_weights: &[AuthValue],
        provider_bias: &AuthValue,
        claimed_output: AuthValue,
        mut beaver_triples: Vec<AuthBeaverTriple>,
        commit_scheme: &C,
    ) -> Result<BlindEscrowOutcome, BlindEscrowError> {
        if self.state != EscrowState::Locked {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        if current_epoch > self.deadline_epoch {
            return Err(BlindEscrowError::DeadlineExpired {
                current_epoch,
                deadline_epoch: self.deadline_epoch,
            });
        }
        let k = self.buyer_inputs.len();
        if provider_weights.len() != k {
            return Err(BlindEscrowError::InvalidParameters(
                "provider_weights dimension mismatch",
            ));
        }
        let needed = k + 1;
        if beaver_triples.len() < needed {
            return Err(BlindEscrowError::InsufficientTriples {
                needed,
                available: beaver_triples.len(),
            });
        }

        // 1. Oblivious SPDZ dot product `[y_actual] = [bias] + sum_j [w_j] * [x_j]`.
        let mut y_actual = provider_bias.clone();
        let mut sid = session_id;
        for j in 0..k {
            let triple = beaver_triples.pop().unwrap();
            let prod = match engine.mul_auth(
                sid,
                &provider_weights[j],
                &self.buyer_inputs[j],
                triple,
                commit_scheme,
            ) {
                Ok(v) => v,
                Err(SpdzError::Blame(cert)) => {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
                Err(e) => return Err(e.into()),
            };
            y_actual = y_actual.add(&prod)?;
            sid = sid.wrapping_add(4);
        }

        // 2. Blinded equality check `[blinded_err] = [rho] * ([claimed_output] - [y_actual])`.
        let diff = claimed_output.sub(&y_actual)?;
        let mut rho_plain = random_nonzero_field_elem();
        let rho_auth = engine.deal_secret(rho_plain)?;
        crate::field::zeroize_u128(&mut rho_plain);

        let blind_triple = beaver_triples.pop().unwrap();
        let blinded_err = match engine.mul_auth(sid, &rho_auth, &diff, blind_triple, commit_scheme) {
            Ok(v) => v,
            Err(SpdzError::Blame(cert)) => {
                self.state = EscrowState::AbortedMacTamper;
                return Err(BlindEscrowError::Blame(cert));
            }
            Err(e) => return Err(e.into()),
        };

        let err_open = match engine.open_and_mac_check(sid.wrapping_add(4), &blinded_err, commit_scheme) {
            Ok(v) => v,
            Err(cert) => {
                self.state = EscrowState::AbortedMacTamper;
                return Err(BlindEscrowError::Blame(cert));
            }
        };

        // 3. Fair atomic settlement: release on `err_open == 0`, else 100% refund to buyer.
        if ct_eq_u128(err_open, 0) {
            self.state = EscrowState::ReleasedToProvider;
            Ok(BlindEscrowOutcome {
                escrow_id: self.escrow_id,
                state: EscrowState::ReleasedToProvider,
                provider_payout: self.payment_amount,
                buyer_refund: 0,
                verified_output_shares: Some(claimed_output),
            })
        } else {
            self.state = EscrowState::RefundedInvalidCompute;
            Ok(BlindEscrowOutcome {
                escrow_id: self.escrow_id,
                state: EscrowState::RefundedInvalidCompute,
                provider_payout: 0,
                buyer_refund: self.payment_amount,
                verified_output_shares: None,
            })
        }
    }

    /// Deterministic L1 timeout refund: if `current_epoch > deadline_epoch`, buyer reclaims
    /// 100% of locked escrow funds regardless of provider liveness.
    pub fn claim_timeout_refund(
        &mut self,
        current_epoch: u64,
    ) -> Result<BlindEscrowOutcome, BlindEscrowError> {
        if self.state != EscrowState::Locked {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        if current_epoch <= self.deadline_epoch {
            return Err(BlindEscrowError::DeadlineNotReached {
                current_epoch,
                deadline_epoch: self.deadline_epoch,
            });
        }
        self.state = EscrowState::RefundedTimeout;
        Ok(BlindEscrowOutcome {
            escrow_id: self.escrow_id,
            state: EscrowState::RefundedTimeout,
            provider_payout: 0,
            buyer_refund: self.payment_amount,
            verified_output_shares: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::add_mod;
    use crate::spdz_mpc::{CheaterReason, ItCwCommitmentScheme, SpdzCommitteeConfig};

    fn make_triples(
        engine: &SpdzProtocolEngine,
        count: usize,
        commit: &ItCwCommitmentScheme,
    ) -> Vec<AuthBeaverTriple> {
        (0..count)
            .map(|i| {
                let p = engine.generate_beaver_triple().unwrap();
                let s = engine.generate_beaver_triple().unwrap();
                let t = random_nonzero_field_elem();
                engine
                    .sacrifice_verify_triple(10 + i as u64 * 10, p, s, t, commit)
                    .unwrap()
            })
            .collect()
    }

    #[test]
    fn test_blind_compute_escrow_valid_release_invalid_refund_timeout_and_tamper() {
        // Adversarial Suite #6 from #29/#56:
        // 1. Honest blind inference `y = w·x + b` -> releases payment & returns verified `[y]`.
        // 2. Dishonest provider claims wrong `y'` -> 100% refunded to buyer, provider gets 0.
        // 3. Offline provider past deadline -> 100% deterministic L1 timeout refund to buyer.
        // 4. Malicious validator tampers 1 vern on a share -> immediate BlameCertificate abort!
        let cfg = SpdzCommitteeConfig::default_for_parties(8).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        // Private prompt embedding x = [3, 7, 11], private model weights w = [5, 2, 4], bias = 9
        // True inference output: 3*5 + 7*2 + 11*4 + 9 = 15 + 14 + 44 + 9 = 82.
        let xs = [3u128, 7, 11];
        let ws = [5u128, 2, 4];
        let bias_plain = 9u128;
        let expected_y = 82u128;

        let enc_x = || -> Vec<AuthValue> { xs.iter().map(|&v| engine.deal_secret(v).unwrap()).collect() };
        let enc_w = || -> Vec<AuthValue> { ws.iter().map(|&v| engine.deal_secret(v).unwrap()).collect() };

        // Case 1: Honest provider -> atomic release.
        let mut esc_ok =
            BlindComputeEscrow::lock(1, [0x01; 32], [0x02; 32], 50_000, 100, enc_x()).unwrap();
        let out_ok = esc_ok
            .execute_and_settle(
                1000,
                50,
                &engine,
                &enc_w(),
                &engine.deal_secret(bias_plain).unwrap(),
                engine.deal_secret(expected_y).unwrap(),
                make_triples(&engine, 4, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out_ok.state, EscrowState::ReleasedToProvider);
        assert_eq!(out_ok.provider_payout, 50_000);
        assert_eq!(out_ok.buyer_refund, 0);
        let y_opened = engine
            .open_and_mac_check(1999, out_ok.verified_output_shares.as_ref().unwrap(), &commit)
            .unwrap();
        assert_eq!(y_opened, expected_y);

        // Case 2: Cheating provider returns garbage `y = 83` -> 100% refunded to buyer!
        let mut esc_bad =
            BlindComputeEscrow::lock(2, [0x01; 32], [0x02; 32], 50_000, 100, enc_x()).unwrap();
        let out_bad = esc_bad
            .execute_and_settle(
                2000,
                50,
                &engine,
                &enc_w(),
                &engine.deal_secret(bias_plain).unwrap(),
                engine.deal_secret(expected_y + 1).unwrap(),
                make_triples(&engine, 4, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out_bad.state, EscrowState::RefundedInvalidCompute);
        assert_eq!(out_bad.provider_payout, 0);
        assert_eq!(out_bad.buyer_refund, 50_000);
        assert!(out_bad.verified_output_shares.is_none());

        // Case 3: Provider vanishes past deadline -> deterministic timeout refund to buyer!
        let mut esc_to =
            BlindComputeEscrow::lock(3, [0x01; 32], [0x02; 32], 50_000, 100, enc_x()).unwrap();
        assert!(matches!(
            esc_to.claim_timeout_refund(100),
            Err(BlindEscrowError::DeadlineNotReached { .. })
        ));
        let out_to = esc_to.claim_timeout_refund(101).unwrap();
        assert_eq!(out_to.state, EscrowState::RefundedTimeout);
        assert_eq!(out_to.buyer_refund, 50_000);
        assert_eq!(out_to.provider_payout, 0);

        // Case 4: Malicious validator tampers 1 vern on a weight share -> BlameCertificate abort!
        let mut esc_tamper =
            BlindComputeEscrow::lock(4, [0x01; 32], [0x02; 32], 50_000, 100, enc_x()).unwrap();
        let mut bad_w = enc_w();
        bad_w[1].shares_mut()[3].value = add_mod(bad_w[1].shares()[3].value, 1);
        let err = esc_tamper
            .execute_and_settle(
                3000,
                50,
                &engine,
                &bad_w,
                &engine.deal_secret(bias_plain).unwrap(),
                engine.deal_secret(expected_y).unwrap(),
                make_triples(&engine, 4, &commit),
                &commit,
            )
            .unwrap_err();
        assert!(matches!(
            err,
            BlindEscrowError::Blame(BlameCertificate {
                reason: CheaterReason::GlobalMacCheckAbort,
                ..
            })
        ));
        assert_eq!(esc_tamper.state, EscrowState::AbortedMacTamper);
    }
}
