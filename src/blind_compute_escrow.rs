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

use crate::ct_hardening::{ct_eq_u128, ct_nonzero_or_one};
use crate::field::{mul_mod, random_field_elem, random_nonzero_field_elem, zeroize_u128};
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
    /// M-10: `buyer_inputs` failed blinded SPDZ MAC verification BEFORE provider triples were
    /// consumed (distinguished from provider/committee abort so malicious buyers cannot grief
    /// providers and claim immediate penalty-free refunds).
    AbortedBuyerInputTamper,
    RefundedMacTamper,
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
    committed_weights: Option<Vec<AuthValue>>,
    committed_bias: Option<AuthValue>,
}

impl BlindComputeEscrow {
    /// Lock `payment_amount` and secret-shared buyer inputs `[x_0..x_{k-1}]` in escrow.
    ///
    /// Rejects `deadline_epoch == 0` or `deadline_epoch == u64::MAX` (L-05: prevents unreachable
    /// timeout refund). Prefer [`Self::lock_with_model_commitment`] (or call [`Self::commit_model`])
    /// to bind the exact contracted provider weights and bias before execution (C-27).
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
        if deadline_epoch == 0 || deadline_epoch == u64::MAX {
            return Err(BlindEscrowError::InvalidParameters(
                "deadline_epoch must be in 1..u64::MAX",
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
            committed_weights: None,
            committed_bias: None,
        })
    }

    /// Lock escrow AND immediately execute zero-leak blinded SPDZ MAC verification on all
    /// `buyer_inputs` at lock time so malformed/tampered buyer inputs are rejected upfront
    /// before any provider engages (closing M-10).
    #[allow(clippy::too_many_arguments)]
    pub fn lock_verified<C: SpdzCommitmentScheme>(
        escrow_id: u64,
        session_id: u64,
        buyer_addr: [u8; 32],
        provider_addr: [u8; 32],
        payment_amount: u64,
        deadline_epoch: u64,
        buyer_inputs: Vec<AuthValue>,
        engine: &SpdzProtocolEngine,
        commit_scheme: &C,
    ) -> Result<Self, BlindEscrowError> {
        let esc = Self::lock(
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            deadline_epoch,
            buyer_inputs,
        )?;
        let mut sid = session_id ^ escrow_id.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        for buyer_in in &esc.buyer_inputs {
            let mut r_mask = random_field_elem();
            let r_auth = engine.deal_secret(r_mask)?;
            zeroize_u128(&mut r_mask);
            let masked = buyer_in.add(&r_auth)?;
            engine.open_and_mac_check(sid, &masked, commit_scheme)?;
            sid = sid.wrapping_add(4);
        }
        Ok(esc)
    }

    /// Lock escrow with a binding cryptographic commitment to the provider's SPDZ-shared model
    /// weights and bias (C-27: prevents zero-weight theft and arbitrary model substitution).
    #[allow(clippy::too_many_arguments)]
    pub fn lock_with_model_commitment(
        escrow_id: u64,
        buyer_addr: [u8; 32],
        provider_addr: [u8; 32],
        payment_amount: u64,
        deadline_epoch: u64,
        buyer_inputs: Vec<AuthValue>,
        committed_weights: Vec<AuthValue>,
        committed_bias: AuthValue,
    ) -> Result<Self, BlindEscrowError> {
        if committed_weights.len() != buyer_inputs.len() {
            return Err(BlindEscrowError::InvalidParameters(
                "committed_weights dimension mismatch",
            ));
        }
        if committed_weights
            .iter()
            .all(|w| w.shares().iter().all(|s| s.value == 0))
        {
            return Err(BlindEscrowError::InvalidParameters(
                "committed_weights cannot be trivially all-zero",
            ));
        }
        let mut esc = Self::lock(
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            deadline_epoch,
            buyer_inputs,
        )?;
        esc.committed_weights = Some(committed_weights);
        esc.committed_bias = Some(committed_bias);
        Ok(esc)
    }

    /// Bind an immutable model commitment to an already-locked escrow prior to settlement.
    pub fn commit_model(
        &mut self,
        committed_weights: Vec<AuthValue>,
        committed_bias: AuthValue,
    ) -> Result<(), BlindEscrowError> {
        if self.state != EscrowState::Locked {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        if self.committed_weights.is_some() {
            return Err(BlindEscrowError::InvalidParameters(
                "model commitment already bound",
            ));
        }
        if committed_weights.len() != self.buyer_inputs.len() {
            return Err(BlindEscrowError::InvalidParameters(
                "committed_weights dimension mismatch",
            ));
        }
        if committed_weights
            .iter()
            .all(|w| w.shares().iter().all(|s| s.value == 0))
        {
            return Err(BlindEscrowError::InvalidParameters(
                "committed_weights cannot be trivially all-zero",
            ));
        }
        self.committed_weights = Some(committed_weights);
        self.committed_bias = Some(committed_bias);
        Ok(())
    }

    #[inline]
    pub fn input_dim(&self) -> usize {
        self.buyer_inputs.len()
    }

    /// Execute oblivious SPDZ linear/inference verification:
    ///   `[y_actual] = [bias] + sum_{j=0}^{k-1} [weights[j]] * [buyer_inputs[j]] (mod P)`
    ///   `[err]      = [rho] * ([claimed_output] - [y_actual])` (where `rho != 0` is fresh random)
    ///
    /// Security invariants enforced (C-27, H-05, H-22):
    /// - Verifies bound model commitment (`provider_weights == committed_weights` and
    ///   `provider_bias == committed_bias`) via zero-leak RLC when committed.
    /// - Unconditionally rejects degenerate all-zero weight vectors (`w_0 == ... == w_{k-1} == 0`,
    ///   even when `provider_bias != 0`!) via zero-leak blinded RLC strictly over `provider_weights`
    ///   ONLY (H-05: prevents trivial constant-bias payment theft).
    /// - Runs independent zero-leak blinded SPDZ MAC checks on BOTH `provider_bias` and
    ///   `claimed_output` to eliminate additive MAC cancellation attacks!
    /// - On `AbortedMacTamper`, buyer can reclaim 100% of `payment_amount` via
    ///   [`Self::refund_after_abort`] or [`Self::claim_timeout_refund`].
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

        // M-10: Mix `self.escrow_id` into the SPDZ session ID so distinct escrows never share
        // commitment session namespaces!
        let mut sid = session_id ^ self.escrow_id.wrapping_mul(0x9E37_79B9_7F4A_7C15);

        // 0-pre. M-10: Zero-leak blinded SPDZ MAC verification on EVERY `buyer_inputs[j]`
        //        STRICTLY BEFORE consuming any provider Beaver triple or running `mul_auth`!
        //        Attributes buyer-input MAC tampering to `EscrowState::AbortedBuyerInputTamper`
        //        separately from provider/committee `AbortedMacTamper`!
        for buyer_in in &self.buyer_inputs {
            let mut r_mask = random_field_elem();
            let r_auth = engine.deal_secret(r_mask)?;
            zeroize_u128(&mut r_mask);
            let masked = buyer_in.add(&r_auth)?;
            if let Err(cert) = engine.open_and_mac_check(sid, &masked, commit_scheme) {
                self.state = EscrowState::AbortedBuyerInputTamper;
                return Err(BlindEscrowError::Blame(cert));
            }
            sid = sid.wrapping_add(4);
        }

        // 0a. C-27 #2: Independent zero-leak blinded SPDZ MAC checks on `provider_bias` and
        //     `claimed_output` BEFORE subtraction so additive MAC cancellation `(dv, dm)` on
        //     `(provider_bias, claimed_output)` ALWAYS aborts with GlobalMacCheckAbort!
        for target in [provider_bias, &claimed_output] {
            let mut r_mask = random_field_elem();
            let r_auth = engine.deal_secret(r_mask)?;
            zeroize_u128(&mut r_mask);
            let masked = target.add(&r_auth)?;
            if let Err(cert) = engine.open_and_mac_check(sid, &masked, commit_scheme) {
                self.state = EscrowState::AbortedMacTamper;
                return Err(BlindEscrowError::Blame(cert));
            }
            sid = sid.wrapping_add(4);
        }

        // 0b. C-27 #1: Verify cryptographic model commitment if bound at lock time.
        if let (Some(cw), Some(cb)) = (&self.committed_weights, &self.committed_bias) {
            let rands: Vec<u128> = (0..engine.num_parties())
                .map(|_| random_field_elem())
                .collect();
            let gamma = ct_nonzero_or_one(match engine.joint_coin_flip(sid, &rands, commit_scheme) {
                Ok(g) => g,
                Err(cert) => {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
            });
            sid = sid.wrapping_add(4);

            let mut model_diff = provider_bias.sub(cb)?;
            let mut g_pow = gamma;
            for j in 0..k {
                let d_w = provider_weights[j].sub(&cw[j])?;
                let term = d_w.scale(g_pow)?;
                model_diff = model_diff.add(&term)?;
                g_pow = mul_mod(g_pow, gamma);
            }
            // Blind model_diff with fresh random non-zero rho so mismatch leaks 0 bits of weights!
            let mut rho_m = random_nonzero_field_elem();
            let rho_m_auth = engine.deal_secret(rho_m)?;
            zeroize_u128(&mut rho_m);
            let m_triple = engine.generate_beaver_triple()?;
            let blinded_m = match engine.mul_auth(sid, &rho_m_auth, &model_diff, m_triple, commit_scheme) {
                Ok(v) => v,
                Err(SpdzError::Blame(cert)) => {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
                Err(e) => return Err(e.into()),
            };
            sid = sid.wrapping_add(4);
            let m_open = match engine.open_and_mac_check(sid, &blinded_m, commit_scheme) {
                Ok(v) => v,
                Err(cert) => {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
            };
            sid = sid.wrapping_add(4);
            if !ct_eq_u128(m_open, 0) {
                self.state = EscrowState::RefundedInvalidCompute;
                return Ok(BlindEscrowOutcome {
                    escrow_id: self.escrow_id,
                    state: EscrowState::RefundedInvalidCompute,
                    provider_payout: 0,
                    buyer_refund: self.payment_amount,
                    verified_output_shares: None,
                });
            }
        }

        // 0c. H-05 / C-27 #1: Unconditionally reject degenerate all-zero weight vectors
        //     (`w_0 == ... == w_{k-1} == 0`), EVEN when `provider_bias != 0`, via zero-leak
        //     blinded RLC strictly over `provider_weights` ONLY (excluding `provider_bias`)!
        {
            let rands: Vec<u128> = (0..engine.num_parties())
                .map(|_| random_field_elem())
                .collect();
            let gamma = ct_nonzero_or_one(match engine.joint_coin_flip(sid, &rands, commit_scheme) {
                Ok(g) => g,
                Err(cert) => {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
            });
            sid = sid.wrapping_add(4);

            let mut weight_rlc = provider_weights[0].clone();
            let mut g_pow = gamma;
            for w in &provider_weights[1..] {
                let term = w.scale(g_pow)?;
                weight_rlc = weight_rlc.add(&term)?;
                g_pow = mul_mod(g_pow, gamma);
            }
            let mut rho_z = random_nonzero_field_elem();
            let rho_z_auth = engine.deal_secret(rho_z)?;
            zeroize_u128(&mut rho_z);
            let z_triple = engine.generate_beaver_triple()?;
            let blinded_z =
                match engine.mul_auth(sid, &rho_z_auth, &weight_rlc, z_triple, commit_scheme) {
                    Ok(v) => v,
                    Err(SpdzError::Blame(cert)) => {
                        self.state = EscrowState::AbortedMacTamper;
                        return Err(BlindEscrowError::Blame(cert));
                    }
                    Err(e) => return Err(e.into()),
                };
            sid = sid.wrapping_add(4);
            let z_open = match engine.open_and_mac_check(sid, &blinded_z, commit_scheme) {
                Ok(v) => v,
                Err(cert) => {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
            };
            sid = sid.wrapping_add(4);
            if ct_eq_u128(z_open, 0) {
                self.state = EscrowState::RefundedInvalidCompute;
                return Ok(BlindEscrowOutcome {
                    escrow_id: self.escrow_id,
                    state: EscrowState::RefundedInvalidCompute,
                    provider_payout: 0,
                    buyer_refund: self.payment_amount,
                    verified_output_shares: None,
                });
            }
        }

        // 1. Oblivious SPDZ dot product `[y_actual] = [bias] + sum_j [w_j] * [x_j]`.
        let mut y_actual = provider_bias.clone();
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
        zeroize_u128(&mut rho_plain);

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

    /// H-22: Immediate 100% buyer refund after `EscrowState::AbortedMacTamper` so a malicious
    /// provider or corrupt validator cannot permanently burn buyer funds by triggering a MAC abort.
    pub fn refund_after_abort(&mut self) -> Result<BlindEscrowOutcome, BlindEscrowError> {
        if self.state != EscrowState::AbortedMacTamper {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        self.state = EscrowState::RefundedMacTamper;
        Ok(BlindEscrowOutcome {
            escrow_id: self.escrow_id,
            state: EscrowState::RefundedMacTamper,
            provider_payout: 0,
            buyer_refund: self.payment_amount,
            verified_output_shares: None,
        })
    }

    /// Deterministic L1 timeout refund: if `current_epoch > deadline_epoch` (or if the escrow
    /// previously aborted due to MAC tampering; H-22), buyer reclaims 100% of locked escrow funds.
    pub fn claim_timeout_refund(
        &mut self,
        current_epoch: u64,
    ) -> Result<BlindEscrowOutcome, BlindEscrowError> {
        if self.state == EscrowState::AbortedMacTamper {
            return self.refund_after_abort();
        }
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

        // H-22: Buyer MUST be able to reclaim 100% of funds after AbortedMacTamper!
        let abort_refund = esc_tamper.claim_timeout_refund(51).unwrap();
        assert_eq!(abort_refund.state, EscrowState::RefundedMacTamper);
        assert_eq!(abort_refund.buyer_refund, 50_000);
        assert_eq!(abort_refund.provider_payout, 0);
        // Terminal state: second refund attempt rejected.
        assert!(matches!(
            esc_tamper.refund_after_abort(),
            Err(BlindEscrowError::AlreadySettled(EscrowState::RefundedMacTamper))
        ));
    }

    #[test]
    fn test_c27_h22_l05_model_commitment_additive_mac_cancellation_and_deadline_bounds() {
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let xs = [3u128, 7];
        let ws = [5u128, 2];
        let bias_plain = 9u128;
        let expected_y = 3 * 5 + 7 * 2 + 9; // 38
        let enc_x = || -> Vec<AuthValue> { xs.iter().map(|&v| engine.deal_secret(v).unwrap()).collect() };
        let enc_w = || -> Vec<AuthValue> { ws.iter().map(|&v| engine.deal_secret(v).unwrap()).collect() };

        // L-05: Reject deadline_epoch == 0 and deadline_epoch == u64::MAX!
        assert!(matches!(
            BlindComputeEscrow::lock(10, [1; 32], [2; 32], 1_000, 0, enc_x()),
            Err(BlindEscrowError::InvalidParameters(_))
        ));
        assert!(matches!(
            BlindComputeEscrow::lock(11, [1; 32], [2; 32], 1_000, u64::MAX, enc_x()),
            Err(BlindEscrowError::InvalidParameters(_))
        ));

        // C-27 #1a: Degenerate all-zero weight theft (w=[0,0], bias=0, y=0) MUST refund buyer!
        let mut esc_zero =
            BlindComputeEscrow::lock(12, [1; 32], [2; 32], 10_000, 50, enc_x()).unwrap();
        let zero_w = vec![engine.deal_secret(0).unwrap(), engine.deal_secret(0).unwrap()];
        let zero_b = engine.deal_secret(0).unwrap();
        let zero_y = engine.deal_secret(0).unwrap();
        let out_zero = esc_zero
            .execute_and_settle(4000, 10, &engine, &zero_w, &zero_b, zero_y, make_triples(&engine, 3, &commit), &commit)
            .unwrap();
        assert_eq!(out_zero.state, EscrowState::RefundedInvalidCompute);
        assert_eq!(out_zero.buyer_refund, 10_000);
        assert_eq!(out_zero.provider_payout, 0);

        // C-27 #1b: Model commitment catches substituting a DIFFERENT non-zero model ([1,1], bias=1, y=11)!
        let committed_w = enc_w();
        let committed_b = engine.deal_secret(bias_plain).unwrap();
        let mut esc_bound = BlindComputeEscrow::lock_with_model_commitment(
            13,
            [1; 32],
            [2; 32],
            10_000,
            50,
            enc_x(),
            committed_w.clone(),
            committed_b.clone(),
        )
        .unwrap();
        let bogus_w = vec![engine.deal_secret(1).unwrap(), engine.deal_secret(1).unwrap()];
        let bogus_b = engine.deal_secret(1).unwrap();
        let bogus_y = engine.deal_secret(11).unwrap(); // 3*1 + 7*1 + 1 = 11
        let out_sub = esc_bound
            .execute_and_settle(4100, 10, &engine, &bogus_w, &bogus_b, bogus_y, make_triples(&engine, 3, &commit), &commit)
            .unwrap();
        assert_eq!(out_sub.state, EscrowState::RefundedInvalidCompute);
        assert_eq!(out_sub.buyer_refund, 10_000);

        // C-27 #2: Additive MAC cancellation attack! Provider adds the EXACT SAME corrupt offset
        // (+1234, +5678) to BOTH `provider_bias.shares[0]` AND `claimed_output.shares[0]`.
        // Previously this cancelled in `claimed_output - y_actual`; now independent blinded MAC
        // audit catches it with GlobalMacCheckAbort!
        let mut esc_cancel = BlindComputeEscrow::lock_with_model_commitment(
            14,
            [1; 32],
            [2; 32],
            10_000,
            50,
            enc_x(),
            committed_w.clone(),
            committed_b.clone(),
        )
        .unwrap();
        let mut bad_bias = committed_b;
        let mut bad_out = engine.deal_secret(expected_y).unwrap();
        bad_bias.shares_mut()[0].value = add_mod(bad_bias.shares()[0].value, 1234);
        bad_bias.shares_mut()[0].mac = add_mod(bad_bias.shares()[0].mac, 5678);
        bad_out.shares_mut()[0].value = add_mod(bad_out.shares()[0].value, 1234);
        bad_out.shares_mut()[0].mac = add_mod(bad_out.shares()[0].mac, 5678);

        let err_cancel = esc_cancel
            .execute_and_settle(4200, 10, &engine, &committed_w, &bad_bias, bad_out, make_triples(&engine, 3, &commit), &commit)
            .expect_err("additive MAC cancellation MUST abort with GlobalMacCheckAbort");
        assert!(matches!(
            err_cancel,
            BlindEscrowError::Blame(BlameCertificate {
                reason: CheaterReason::GlobalMacCheckAbort,
                ..
            })
        ));
        assert_eq!(esc_cancel.state, EscrowState::AbortedMacTamper);
        let refunded = esc_cancel.refund_after_abort().unwrap();
        assert_eq!(refunded.state, EscrowState::RefundedMacTamper);
        assert_eq!(refunded.buyer_refund, 10_000);

        // H-05 regression: Trivial constant-bias theft (`weights = [0, 0]`, `bias = 1`,
        // `claimed_output = 1`) MUST be rejected and refund 100% to buyer (both unlocked and
        // even if someone pre-committed all-zero weights with non-zero bias)!
        let mut esc_const_bias =
            BlindComputeEscrow::lock(15, [1; 32], [2; 32], 10_000, 50, enc_x()).unwrap();
        let const_w = vec![engine.deal_secret(0).unwrap(), engine.deal_secret(0).unwrap()];
        let const_b = engine.deal_secret(1).unwrap();
        let const_y = engine.deal_secret(1).unwrap();
        let out_cb = esc_const_bias
            .execute_and_settle(
                4300,
                10,
                &engine,
                &const_w,
                &const_b,
                const_y,
                make_triples(&engine, 3, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out_cb.state, EscrowState::RefundedInvalidCompute);
        assert_eq!(out_cb.buyer_refund, 10_000);
        assert_eq!(out_cb.provider_payout, 0);

        let mut esc_bound_zero_w = BlindComputeEscrow::lock_with_model_commitment(
            16,
            [1; 32],
            [2; 32],
            10_000,
            50,
            enc_x(),
            const_w.clone(),
            const_b.clone(),
        )
        .unwrap();
        let out_bound_cb = esc_bound_zero_w
            .execute_and_settle(
                4400,
                10,
                &engine,
                &const_w,
                &const_b,
                engine.deal_secret(1).unwrap(),
                make_triples(&engine, 3, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out_bound_cb.state, EscrowState::RefundedInvalidCompute);
        assert_eq!(out_bound_cb.buyer_refund, 10_000);
        assert_eq!(out_bound_cb.provider_payout, 0);
    }

    #[test]
    fn test_m10_tampered_buyer_input_rejected_before_consuming_provider_triples() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let make_triples = |n: usize| -> Vec<AuthBeaverTriple> {
            (0..n)
                .map(|i| {
                    let p = engine.generate_beaver_triple().unwrap();
                    let s = engine.generate_beaver_triple().unwrap();
                    engine
                        .sacrifice_verify_triple(9_000 + i as u64, p, s, 77, &commit)
                        .unwrap()
                })
                .collect()
        };

        let mut bad_inputs = vec![
            engine.deal_secret(4).unwrap(),
            engine.deal_secret(9).unwrap(),
        ];
        bad_inputs[0].shares_mut()[0].mac =
            crate::field::add_mod(bad_inputs[0].shares()[0].mac, 123);

        // `lock_verified` catches tampered buyer input immediately at escrow creation!
        assert!(matches!(
            BlindComputeEscrow::lock_verified(
                20,
                9_100,
                [1; 32],
                [2; 32],
                10_000,
                50,
                bad_inputs.clone(),
                &engine,
                &commit,
            ),
            Err(BlindEscrowError::Blame(_))
        ));

        // Even via `lock`, `execute_and_settle` catches tampered buyer input BEFORE running
        // provider multiplications and transitions to `AbortedBuyerInputTamper` (blocking
        // penalty-free `refund_after_abort`)!
        let mut esc =
            BlindComputeEscrow::lock(21, [1; 32], [2; 32], 10_000, 50, bad_inputs).unwrap();
        let w = vec![engine.deal_secret(3).unwrap(), engine.deal_secret(5).unwrap()];
        let b = engine.deal_secret(2).unwrap();
        let y = engine.deal_secret(59).unwrap();
        let err = esc
            .execute_and_settle(9_200, 10, &engine, &w, &b, y, make_triples(3), &commit)
            .expect_err("tampered buyer input MUST fail MAC check");
        assert!(matches!(err, BlindEscrowError::Blame(_)));
        assert_eq!(esc.state, EscrowState::AbortedBuyerInputTamper);
        assert!(matches!(
            esc.refund_after_abort(),
            Err(BlindEscrowError::AlreadySettled(EscrowState::AbortedBuyerInputTamper))
        ));
    }
}
