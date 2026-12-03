//! Mobile-Adversary Self-Healing Epoch Ratcheting (Hybrid IT Core + Post-Quantum `SHA3-256`
//! Domain Binding & Commit-Then-Reveal).
//!
//! Defeats a **mobile dishonest-majority adversary** that compromises `N - 1` of `N` validators
//! in Epoch `e` and then migrates to a *different* `N - 1` of `N` validators in Epoch `e + 1`
//! (eventually touching all `N` validators across epochs!).
//!
//! # Cryptographic Mechanism & Honest Security Boundary
//! - **Information-Theoretic (`P = NP`-proof) Core over `F_(2^127 - 1)`:**
//!   1. **Global MAC Key Rotation (`alpha_e -> alpha_{e+1} = alpha_e + delta_alpha mod P`)**:
//!      Each party contributes a fresh additive key delta `delta_alpha_i` AND zero-sum re-sharing
//!      masks `alpha_refresh[s][r]` (`sum_r = 0`), then volatile-zeroizes its Epoch-`e` key share.
//!      Mobile `N - 1` coalitions across epochs observe 0 bits of mutual information about
//!      `alpha_{e+1}` or any slot secret.
//!   2. **Authenticated SPDZ Share & MAC Rotation (`[x]_e -> [x]_{e+1}`)**:
//!      For every live shielded slot `[x]`, the committee computes `[p] = [delta_alpha] * [x]`
//!      using a sacrifice-verified SPDZ Beaver triple under Epoch `e` (preventing active
//!      tampering), shifts MAC shares `m'_i = m_i + p_i` (`sum m'_i = (alpha_e + delta_alpha)*x`),
//!      applies fresh zero-sum value & MAC PSS refresh masks, and verifies the rotated state under
//!      `alpha_{e+1}` via a `[rho]`-blinded Schwartz-Zippel RLC MAC check (leaking **0 bits**
//!      about any slot value).
//!   3. **USS Epoch Expiry (`UssEpochTracker`)**:
//!      Binds `UssVerifierShare` buckets to an explicit `epoch` and volatile-zeroizes expired
//!      epoch keys on rollover so stale shares stolen in a later epoch are useless.
//!   4. **Glass-Break Committee Handover (`handover_spdz_committee`)**:
//!      Cleanly re-shares verified state into a newly reconstituted `M`-party honest-minority
//!      committee (`M >= 2`, `M` may differ from `N`) with a fresh global MAC key `alpha_new`.
//! - **Post-Quantum Computational (Minicrypt) `SHA3-256` Layer:**
//!   - Public deterministic per-epoch offset derivation (`epoch_binding_offset` via Ring 0
//!     `vernam_primitives::keccak256::Sha3_256`), collision-free sub-session ID derivation
//!     (`derive_sub_session_id`), and default `SHA3-256` commit-then-reveal rounds (when used with
//!     `ItCwCommitmentScheme` / `Sha3CommitmentScheme`).
//!
//! Zero external crates; field ops, `SHA3-256`, and volatile zeroization delegate to Ring 0
//! (`vernam_primitives` and `vernam_mem`).

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use vernam_mem::{volatile_zero_u128, volatile_zero_u128_slice};
use vernam_primitives::field::{PRIME_P, add_mod, ct_eq_u128, mul_mod, reduce, sub_mod};
use vernam_primitives::keccak256::Sha3_256;

use crate::ct_hardening::{ZeroizeU128Vec, ct_nonzero_or_one};
use crate::field::{random_field_elem, random_nonzero_field_elem};
use crate::spdz_mpc::{
    AuthBeaverTriple, AuthValue, BlameCertificate, CheaterReason, SpdzCommitmentScheme,
    SpdzCommitteeConfig, SpdzError, SpdzPartyKey, SpdzProtocolEngine, SpdzShare,
    derive_sub_session_id, split_additive_raw,
};
use crate::uss_it::{UssMessageLimbs, UssSignature, UssVerifierShare};

/// Errors raised by mobile-adversary epoch ratcheting and USS epoch expiry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RatchetError {
    Spdz(SpdzError),
    Blame(BlameCertificate),
    EmptyCommittee,
    ZeroDeltaAlpha,
    InsufficientTriples { needed: usize, available: usize },
    EpochExpired { share_epoch: u64, active_epoch: u64 },
    EpochOverflow,
    HandoverConservationFailed,
    InvalidSlotCount,
    DuplicateSlotEnrollment,
    SlotAlreadyBurned,
    SlotNotFound,
    UssVerificationFailed,
    EpochRollback { requested_epoch: u64, active_epoch: u64 },
    /// L-05: Epoch jump or future-epoch enrollment exceeds `MAX_FUTURE_EPOCH_LOOKAHEAD`.
    EpochLookaheadExceeded {
        requested_epoch: u64,
        active_epoch: u64,
        max_lookahead: u64,
    },
    /// L-05: Enrolled USS share count reached `MAX_ENROLLED_USS_SHARES`.
    EnrollmentCapacityExceeded { max_shares: usize },
}

impl fmt::Display for RatchetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for RatchetError {}

impl From<SpdzError> for RatchetError {
    fn from(e: SpdzError) -> Self {
        Self::Spdz(e)
    }
}

impl From<BlameCertificate> for RatchetError {
    fn from(c: BlameCertificate) -> Self {
        Self::Blame(c)
    }
}

/// Public audit metadata emitted after each successful self-healing epoch ratchet.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EpochRatchetReceipt {
    pub old_epoch: u64,
    pub new_epoch: u64,
    pub old_num_parties: usize,
    pub new_num_parties: usize,
    pub slots_ratcheted: usize,
    pub blinded_mac_verified: bool,
}

/// Type-separated epoch-bound SPDZ balance slot holding `B + beta_epoch (mod PRIME_P)` (M-05).
///
/// Prevents callers from accidentally passing an offset-shifted ratcheted slot into raw
/// zero-offset transfers without subtracting `beta_epoch = EpochRatchetEngine::epoch_binding_offset(epoch)`.
#[derive(Clone)]
pub struct EpochBoundSlot {
    pub epoch: u64,
    pub offset: u128,
    pub value: AuthValue,
}

impl EpochBoundSlot {
    /// Wrap an already epoch-shifted `AuthValue` (`B + beta_epoch`) for `epoch`.
    pub fn from_shifted_auth(epoch: u64, value: AuthValue) -> Self {
        Self {
            epoch,
            offset: EpochRatchetEngine::epoch_binding_offset(epoch),
            value,
        }
    }

    /// Deal a logical balance `logical_balance` into an epoch-bound slot for `epoch`.
    ///
    /// `LOW-02`: Rejects `logical_balance >= PRIME_P` with `SpdzError::FieldElementOutOfRange`
    /// instead of silently reducing modulo `PRIME_P`.
    pub fn deal(
        engine: &SpdzProtocolEngine,
        epoch: u64,
        logical_balance: u128,
    ) -> Result<Self, SpdzError> {
        if logical_balance >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        let offset = EpochRatchetEngine::epoch_binding_offset(epoch);
        let shifted = add_mod(logical_balance, offset);
        let value = engine.deal_secret(shifted)?;
        Ok(Self {
            epoch,
            offset,
            value,
        })
    }

    /// Subtract `self.offset` under `party_keys` to recover the authenticated logical balance `[B]`.
    pub fn logical_auth(&self, party_keys: &[SpdzPartyKey]) -> Result<AuthValue, SpdzError> {
        self.value.sub_const(self.offset, party_keys)
    }

    /// Consume and return the underlying shifted `AuthValue`.
    pub fn into_inner(self) -> AuthValue {
        self.value.clone()
    }
}

impl fmt::Debug for EpochBoundSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EpochBoundSlot")
            .field("epoch", &self.epoch)
            .field("value", &"<redacted>")
            .finish()
    }
}

impl Drop for EpochBoundSlot {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.offset);
    }
}

/// Complete ratcheted SPDZ epoch state: the new `SpdzProtocolEngine` (holding `alpha_{e+1}`),
/// the rotated & verified `AuthValue` state slots, and the audit receipt.
pub struct RatchetedSpdzEpoch {
    pub engine: SpdzProtocolEngine,
    pub slots: Vec<AuthValue>,
    pub receipt: EpochRatchetReceipt,
}

impl fmt::Debug for RatchetedSpdzEpoch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RatchetedSpdzEpoch")
            .field("receipt", &self.receipt)
            .field("engine", &"<redacted>")
            .field("slots_len", &self.slots.len())
            .finish()
    }
}

impl RatchetedSpdzEpoch {
    /// Return type-separated [`EpochBoundSlot`] views bound to `self.receipt.new_epoch` (M-05).
    pub fn epoch_bound_slots(&self) -> Vec<EpochBoundSlot> {
        self.slots
            .iter()
            .cloned()
            .map(|v| EpochBoundSlot::from_shifted_auth(self.receipt.new_epoch, v))
            .collect()
    }
}

/// Non-destructive abort result returned by `try_ratchet_*` / `try_handover_*` (closing H-06):
/// returns full ownership of the untouched live `old_engine` and `old_slots` so an aborted
/// ratchet or handover NEVER destroys live balances or MAC keys!
pub struct RatchetAbort {
    pub error: RatchetError,
    pub old_engine: SpdzProtocolEngine,
    pub old_slots: Vec<AuthValue>,
}

impl fmt::Debug for RatchetAbort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RatchetAbort")
            .field("error", &self.error)
            .field("old_num_parties", &self.old_engine.num_parties())
            .field("old_slots_len", &self.old_slots.len())
            .finish()
    }
}

impl fmt::Display for RatchetAbort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RatchetAbort({})", self.error)
    }
}

impl std::error::Error for RatchetAbort {}

/// Stateful Epoch Ratchet Coordinator managing mobile-adversary SPDZ key/share rotation.
#[derive(Debug)]
pub struct EpochRatchetEngine {
    current_epoch: u64,
}

impl EpochRatchetEngine {
    /// Start a ratchet coordinator at `initial_epoch`.
    pub const fn new(initial_epoch: u64) -> Self {
        Self {
            current_epoch: initial_epoch,
        }
    }

    #[inline]
    pub const fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    /// Generate honest zero-sum refresh matrix `matrix[sender][receiver]` summing to `0 mod P`
    /// across all `n` receivers for each sender.
    fn generate_zero_sum_matrix(n: usize) -> Result<Vec<Vec<u128>>, SpdzError> {
        let mut mat = Vec::with_capacity(n);
        for _ in 0..n {
            mat.push(split_additive_raw(0, n)?);
        }
        Ok(mat)
    }

    /// Derive a public deterministic non-zero per-epoch field offset `beta_e != 0` via Ring 0
    /// `SHA3-256` (Minicrypt public domain separation; not a secret) binding zero-value shares to
    /// `epoch` so Epoch-`e` zero shares cannot be replayed in Epoch-`e+1` (H-16 / MED-13).
    pub fn epoch_binding_offset(epoch: u64) -> u128 {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_EPOCH_OFFSET_V1");
        h.update(&epoch.to_le_bytes());
        let d = h.finalize();
        let raw = u128::from_le_bytes(d[0..16].try_into().expect("16 bytes"));
        ct_nonzero_or_one(reduce(raw))
    }

    /// Execute a full **Mobile-Adversary Self-Healing Epoch Ratchet** (`e -> e + 1`) on
    /// `old_engine` and all live `slots`.
    ///
    /// - Rotates global MAC key `alpha_e -> alpha_{e+1} = alpha_e + delta_alpha (mod P)` with
    ///   zero-sum share re-randomization so Epoch-`e` shares of any `N-1` parties + Epoch-`e+1`
    ///   shares of any *other* `N-1` parties reveal **0 bits** of `alpha_{e+1}` or any slot `x`.
    /// - Consumes `slots.len()` pre-sacrificed [`AuthBeaverTriple`]s under `old_engine` to compute
    ///   `[delta_alpha * x]` with active dishonest-majority security (`<= 1/(2^127-1)`).
    /// - Verifies BOTH `new_slots` under `new_engine` AND cross-epoch conservation against
    ///   `old_engine`/`slots` via a single `[rho]`-blinded Schwartz-Zippel RLC BEFORE dropping
    ///   `old_engine` and `slots` (H-16: no premature state wipe on abort!).
    /// Explicitly retire and volatile-zeroize a superseded epoch's `SpdzProtocolEngine` and
    /// `AuthValue` slots ONLY AFTER durable commit of the replacement epoch (H-06).
    #[inline]
    pub fn retire_old_epoch(old_engine: SpdzProtocolEngine, old_slots: Vec<AuthValue>) {
        drop(old_slots);
        drop(old_engine);
    }

    /// M-07 / H-06: Execute a non-destructive epoch ratchet (`e -> e + 1`) on **epoch-bound**
    /// slots dealt via [`Self::deal_epoch_bound_slot`].
    ///
    /// Accepts borrowed `&SpdzProtocolEngine` / `&[AuthValue]` (via `Borrow`/`AsRef`) so ANY
    /// abort (`GlobalMacCheckAbort`, short triples, etc.) leaves live balances and MAC keys
    /// 100% intact! Call [`Self::retire_old_epoch`] explicitly only after durable commit.
    pub fn ratchet_epoch_bound_spdz_epoch<C, E, S>(
        &mut self,
        session_id: u64,
        old_engine: E,
        slots: S,
        beaver_triples: Vec<AuthBeaverTriple>,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, RatchetError>
    where
        C: SpdzCommitmentScheme,
        E: Borrow<SpdzProtocolEngine>,
        S: AsRef<[AuthValue]>,
    {
        let old_epoch = self.current_epoch;
        if old_engine.borrow().is_tainted() {
            return Err(RatchetError::Spdz(SpdzError::Blame(
                crate::spdz_mpc::BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    crate::spdz_mpc::CheaterReason::GlobalMacCheckAbort,
                    b"EPOCH_RATCHET_OLD_ENGINE_TAINTED".to_vec(),
                ),
            )));
        }
        let new_epoch = old_epoch
            .checked_add(1)
            .ok_or(RatchetError::EpochOverflow)?;
        let delta_beta = sub_mod(
            Self::epoch_binding_offset(new_epoch),
            Self::epoch_binding_offset(old_epoch),
        );
        self.ratchet_spdz_epoch_inner(
            session_id,
            old_engine.borrow(),
            slots.as_ref(),
            beaver_triples,
            delta_beta,
            commit_scheme,
        )
    }

    /// Ownership-preserving epoch-bound ratchet (H-06): returns untouched `(old_engine, slots)`
    /// inside [`RatchetAbort`] on ANY error, and zeroizes old state ONLY on `Ok`.
    pub fn try_ratchet_epoch_bound_spdz_epoch<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        old_engine: SpdzProtocolEngine,
        slots: Vec<AuthValue>,
        beaver_triples: Vec<AuthBeaverTriple>,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, Box<RatchetAbort>> {
        match self.ratchet_epoch_bound_spdz_epoch(
            session_id,
            &old_engine,
            &slots,
            beaver_triples,
            commit_scheme,
        ) {
            Ok(ratcheted) => {
                Self::retire_old_epoch(old_engine, slots);
                Ok(ratcheted)
            }
            Err(error) => Err(Box::new(RatchetAbort {
                error,
                old_engine,
                old_slots: slots,
            })),
        }
    }

    fn ratchet_spdz_epoch_inner<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        old_engine: &SpdzProtocolEngine,
        slots: &[AuthValue],
        mut beaver_triples: Vec<AuthBeaverTriple>,
        slot_shift: u128,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, RatchetError> {
        let old_epoch = self.current_epoch;
        if old_engine.is_tainted() {
            return Err(RatchetError::Spdz(SpdzError::Blame(
                crate::spdz_mpc::BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    crate::spdz_mpc::CheaterReason::GlobalMacCheckAbort,
                    b"EPOCH_RATCHET_OLD_ENGINE_TAINTED".to_vec(),
                ),
            )));
        }
        let new_epoch = old_epoch
            .checked_add(1)
            .ok_or(RatchetError::EpochOverflow)?;
        let n = old_engine.num_parties();
        if n < 2 {
            return Err(RatchetError::EmptyCommittee);
        }
        if beaver_triples.len() < slots.len() {
            return Err(RatchetError::InsufficientTriples {
                needed: slots.len(),
                available: beaver_triples.len(),
            });
        }
        // MED-14: Enforce upfront sacrifice verification on every Beaver triple that will be
        // consumed BEFORE mutating state, rotating keys, or opening any shares.
        let consume_start = beaver_triples.len() - slots.len();
        for triple in &beaver_triples[consume_start..] {
            if !old_engine.verify_triple_sacrificed(triple) {
                return Err(RatchetError::Spdz(SpdzError::Blame(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::BeaverSacrificeFailed,
                    b"EPOCH_RATCHET_UNSACRIFICED_OR_TAMPERED_TRIPLE".to_vec(),
                ))));
            }
        }

        // 1. Sample fresh additive global MAC key delta `delta_alpha = sum_i delta_alpha_i`
        //    WITHOUT ever reconstructing `alpha_old` in plaintext (`H-04`).
        //    Each party `i` picks a local uniform share; `SpdzProtocolEngine::from_party_keys`
        //    verifies `alpha_new != 0 (mod P)` (rejection probability 2^-127).
        let (delta_alpha_auth, new_engine) = loop {
            let mut delta_alpha = random_nonzero_field_elem();
            let delta_alpha_auth = old_engine.deal_secret(delta_alpha)?;
            let delta_alpha_shares = ZeroizeU128Vec::new(split_additive_raw(delta_alpha, n)?);
            volatile_zero_u128(&mut delta_alpha);

            let alpha_refresh = Self::generate_zero_sum_matrix(n)?;
            let mut new_party_keys = Vec::with_capacity(n);
            for receiver in 0..n {
                let mut a_new = add_mod(
                    old_engine.party_keys()[receiver].alpha_share(),
                    delta_alpha_shares[receiver],
                );
                for sender_row in &alpha_refresh {
                    a_new = add_mod(a_new, sender_row[receiver]);
                }
                let pk = SpdzPartyKey::new(receiver as u16, a_new)?;
                volatile_zero_u128(&mut a_new);
                new_party_keys.push(pk);
            }
            drop(delta_alpha_shares);
            for mut row in alpha_refresh {
                volatile_zero_u128_slice(&mut row);
            }
            if let Ok(eng) = SpdzProtocolEngine::from_party_keys(old_engine.config(), new_party_keys)
            {
                break (delta_alpha_auth, eng);
            }
        };

        // 2. For every live shielded slot `[x]`, compute `[p] = [delta_alpha] * [x]` under
        //    `old_engine`, apply optional epoch-binding shift `slot_shift` (`+ beta_{e+1} - beta_e`),
        //    update MACs accordingly, and apply fresh zero-sum value & MAC refresh masks.
        let mut new_slots = Vec::with_capacity(slots.len());
        for (slot_idx, slot) in slots.iter().enumerate() {
            if slot.len() != n {
                return Err(RatchetError::Spdz(SpdzError::PartyMismatch));
            }
            let triple = beaver_triples
                .pop()
                .ok_or(RatchetError::InsufficientTriples {
                    needed: slots.len(),
                    available: slot_idx,
                })?;

            let mul_sid =
                derive_sub_session_id(session_id, b"RATCHMUL", old_epoch as u32, slot_idx as u32);
            let prod = old_engine.mul_auth(mul_sid, &delta_alpha_auth, slot, triple, commit_scheme)?;

            let val_refresh = Self::generate_zero_sum_matrix(n)?;
            let mac_refresh = Self::generate_zero_sum_matrix(n)?;

            let mut rotated_shares = Vec::with_capacity(n);
            for receiver in 0..n {
                let mut v_new = slot.shares()[receiver].value;
                let mut m_new = add_mod(slot.shares()[receiver].mac, prod.shares()[receiver].value);
                if slot_shift != 0 {
                    if receiver == 0 {
                        v_new = add_mod(v_new, slot_shift);
                    }
                    let shift_mac =
                        mul_mod(new_engine.party_keys()[receiver].alpha_share(), slot_shift);
                    m_new = add_mod(m_new, shift_mac);
                }
                for sender in 0..n {
                    v_new = add_mod(v_new, val_refresh[sender][receiver]);
                    m_new = add_mod(m_new, mac_refresh[sender][receiver]);
                }
                let share = SpdzShare::new(receiver as u16, v_new, m_new)?;
                volatile_zero_u128(&mut v_new);
                volatile_zero_u128(&mut m_new);
                rotated_shares.push(share);
            }
            for mut row in val_refresh {
                volatile_zero_u128_slice(&mut row);
            }
            for mut row in mac_refresh {
                volatile_zero_u128_slice(&mut row);
            }
            new_slots.push(AuthValue::from_shares(rotated_shares)?);
        }

        // 3. Verify BOTH `new_slots` under `new_engine` AND exact shifted cross-epoch blinded RLC
        //    equivalence against `old_engine`/`slots` BEFORE committing the epoch transition!
        let eq_sid = derive_sub_session_id(session_id, b"RATCHEQV", old_epoch as u32, 0);
        if let Err(err) = Self::verify_cross_epoch_equivalence_with_shift(
            eq_sid,
            old_engine,
            slots,
            &new_engine,
            &new_slots,
            slot_shift,
            commit_scheme,
        ) {
            // C-01: If MAC verification aborted on either epoch, poison `old_engine` so the
            // caller cannot retry or probe `alpha` across repeated failed ratchets.
            if new_engine.is_tainted() {
                old_engine.mark_tainted();
            }
            return Err(err);
        }

        drop(delta_alpha_auth);
        drop(beaver_triples);

        self.current_epoch = new_epoch;
        let slots_ratcheted = new_slots.len();

        Ok(RatchetedSpdzEpoch {
            engine: new_engine,
            slots: new_slots,
            receipt: EpochRatchetReceipt {
                old_epoch,
                new_epoch,
                old_num_parties: n,
                new_num_parties: n,
                slots_ratcheted,
                blinded_mac_verified: true,
            },
        })
    }

    /// Non-destructive SPDZ epoch ratchet (C-15 / H-06): ALWAYS applies the non-zero epoch-binding
    /// offset delta (`beta_{e+1} - beta_e`) so zero-balance slots can NEVER replay across epochs!
    pub fn ratchet_spdz_epoch<C, E, S>(
        &mut self,
        session_id: u64,
        old_engine: E,
        slots: S,
        beaver_triples: Vec<AuthBeaverTriple>,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, RatchetError>
    where
        C: SpdzCommitmentScheme,
        E: Borrow<SpdzProtocolEngine>,
        S: AsRef<[AuthValue]>,
    {
        self.ratchet_epoch_bound_spdz_epoch(
            session_id,
            old_engine,
            slots,
            beaver_triples,
            commit_scheme,
        )
    }

    /// Ownership-preserving SPDZ epoch ratchet (H-06): returns untouched `(old_engine, slots)`
    /// inside [`RatchetAbort`] on ANY error, and zeroizes old state ONLY on `Ok`.
    pub fn try_ratchet_spdz_epoch<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        old_engine: SpdzProtocolEngine,
        slots: Vec<AuthValue>,
        beaver_triples: Vec<AuthBeaverTriple>,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, Box<RatchetAbort>> {
        match self.ratchet_spdz_epoch(session_id, &old_engine, &slots, beaver_triples, commit_scheme)
        {
            Ok(ratcheted) => {
                Self::retire_old_epoch(old_engine, slots);
                Ok(ratcheted)
            }
            Err(error) => Err(Box::new(RatchetAbort {
                error,
                old_engine,
                old_slots: slots,
            })),
        }
    }

    /// M-07 / H-06: Non-destructive Glass-Break committee handover for **epoch-bound** slots.
    pub fn handover_epoch_bound_spdz_committee<C, E, S>(
        &mut self,
        session_id: u64,
        old_engine: E,
        old_slots: S,
        new_num_parties: usize,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, RatchetError>
    where
        C: SpdzCommitmentScheme,
        E: Borrow<SpdzProtocolEngine>,
        S: AsRef<[AuthValue]>,
    {
        let old_epoch = self.current_epoch;
        if old_engine.borrow().is_tainted() {
            return Err(RatchetError::Spdz(SpdzError::Blame(
                crate::spdz_mpc::BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    crate::spdz_mpc::CheaterReason::GlobalMacCheckAbort,
                    b"EPOCH_RATCHET_OLD_ENGINE_TAINTED".to_vec(),
                ),
            )));
        }
        let new_epoch = old_epoch
            .checked_add(1)
            .ok_or(RatchetError::EpochOverflow)?;
        let delta_beta = sub_mod(
            Self::epoch_binding_offset(new_epoch),
            Self::epoch_binding_offset(old_epoch),
        );
        self.handover_spdz_committee_inner(
            session_id,
            old_engine.borrow(),
            old_slots.as_ref(),
            new_num_parties,
            delta_beta,
            commit_scheme,
        )
    }

    /// Ownership-preserving epoch-bound committee handover (H-06): returns untouched
    /// `(old_engine, old_slots)` inside [`RatchetAbort`] on ANY error.
    pub fn try_handover_epoch_bound_spdz_committee<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        old_engine: SpdzProtocolEngine,
        old_slots: Vec<AuthValue>,
        new_num_parties: usize,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, Box<RatchetAbort>> {
        match self.handover_epoch_bound_spdz_committee(
            session_id,
            &old_engine,
            &old_slots,
            new_num_parties,
            commit_scheme,
        ) {
            Ok(ratcheted) => {
                Self::retire_old_epoch(old_engine, old_slots);
                Ok(ratcheted)
            }
            Err(error) => Err(Box::new(RatchetAbort {
                error,
                old_engine,
                old_slots,
            })),
        }
    }

    fn handover_spdz_committee_inner<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        old_engine: &SpdzProtocolEngine,
        old_slots: &[AuthValue],
        new_num_parties: usize,
        slot_shift: u128,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, RatchetError> {
        let old_epoch = self.current_epoch;
        if old_engine.is_tainted() {
            return Err(RatchetError::Spdz(SpdzError::Blame(
                crate::spdz_mpc::BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    crate::spdz_mpc::CheaterReason::GlobalMacCheckAbort,
                    b"EPOCH_RATCHET_OLD_ENGINE_TAINTED".to_vec(),
                ),
            )));
        }
        let new_epoch = old_epoch
            .checked_add(1)
            .ok_or(RatchetError::EpochOverflow)?;
        let old_n = old_engine.num_parties();
        if new_num_parties < 2 {
            return Err(RatchetError::EmptyCommittee);
        }

        let pre_rlc_sid = derive_sub_session_id(session_id, b"HNDVRPRE", old_epoch as u32, 0);
        Self::verify_blinded_rlc_under_engine(pre_rlc_sid, old_engine, old_slots, commit_scheme)?;

        let new_cfg = SpdzCommitteeConfig::new(new_num_parties, old_engine.config().range_bits)?;
        let new_engine = SpdzProtocolEngine::new(new_cfg)?;

        let mut new_slots = Vec::with_capacity(old_slots.len());
        for slot in old_slots {
            if slot.len() != old_n {
                return Err(RatchetError::Spdz(SpdzError::PartyMismatch));
            }
            let mut acc = new_engine.share_public_const(slot_shift)?;
            for old_share in slot.shares() {
                let re_shared = new_engine.deal_secret(old_share.value)?;
                acc = acc.add(&re_shared)?;
            }
            new_slots.push(acc);
        }

        let eq_sid = derive_sub_session_id(session_id, b"HNDVREQV", old_epoch as u32, 1);
        if let Err(err) = Self::verify_cross_epoch_equivalence_with_shift(
            eq_sid,
            old_engine,
            old_slots,
            &new_engine,
            &new_slots,
            slot_shift,
            commit_scheme,
        ) {
            if new_engine.is_tainted() {
                old_engine.mark_tainted();
            }
            return Err(err);
        }

        self.current_epoch = new_epoch;
        let slots_ratcheted = new_slots.len();

        Ok(RatchetedSpdzEpoch {
            engine: new_engine,
            slots: new_slots,
            receipt: EpochRatchetReceipt {
                old_epoch,
                new_epoch,
                old_num_parties: old_n,
                new_num_parties,
                slots_ratcheted,
                blinded_mac_verified: true,
            },
        })
    }

    /// Non-destructive Glass-Break SPDZ committee handover (C-15 / H-06): ALWAYS applies the
    /// non-zero epoch-binding offset delta (`beta_{e+1} - beta_e`) to prevent zero-balance replay!
    pub fn handover_spdz_committee<C, E, S>(
        &mut self,
        session_id: u64,
        old_engine: E,
        old_slots: S,
        new_num_parties: usize,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, RatchetError>
    where
        C: SpdzCommitmentScheme,
        E: Borrow<SpdzProtocolEngine>,
        S: AsRef<[AuthValue]>,
    {
        self.handover_epoch_bound_spdz_committee(
            session_id,
            old_engine,
            old_slots,
            new_num_parties,
            commit_scheme,
        )
    }

    /// Ownership-preserving Glass-Break SPDZ committee handover (H-06): returns untouched
    /// `(old_engine, old_slots)` inside [`RatchetAbort`] on ANY error, and zeroizes old state
    /// ONLY on `Ok`.
    pub fn try_handover_spdz_committee<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        old_engine: SpdzProtocolEngine,
        old_slots: Vec<AuthValue>,
        new_num_parties: usize,
        commit_scheme: &C,
    ) -> Result<RatchetedSpdzEpoch, Box<RatchetAbort>> {
        match self.handover_spdz_committee(
            session_id,
            &old_engine,
            &old_slots,
            new_num_parties,
            commit_scheme,
        ) {
            Ok(ratcheted) => {
                Self::retire_old_epoch(old_engine, old_slots);
                Ok(ratcheted)
            }
            Err(error) => Err(Box::new(RatchetAbort {
                error,
                old_engine,
                old_slots,
            })),
        }
    }

    /// H-16 / M-07: Zero-leak cross-epoch blinded RLC equivalence check proving BOTH that every
    /// old/new slot carries a valid SPDZ MAC under its respective engine AND that
    /// `x'_k == x_k + expected_slot_shift (mod P)` for all `k`.
    pub fn verify_cross_epoch_equivalence_with_shift<C: SpdzCommitmentScheme>(
        session_id: u64,
        old_engine: &SpdzProtocolEngine,
        old_slots: &[AuthValue],
        new_engine: &SpdzProtocolEngine,
        new_slots: &[AuthValue],
        expected_slot_shift: u128,
        commit_scheme: &C,
    ) -> Result<(), RatchetError> {
        if old_slots.len() != new_slots.len() {
            return Err(RatchetError::InvalidSlotCount);
        }
        let n_new = new_engine.num_parties();
        let mut party_rands: Vec<u128> = (0..n_new).map(|_| random_field_elem()).collect();
        let coin_sid = derive_sub_session_id(session_id, b"XEQVCOIN", 0, 0);
        let gamma_res = new_engine.joint_coin_flip(coin_sid, &party_rands, commit_scheme);
        volatile_zero_u128_slice(&mut party_rands);
        let gamma = ct_nonzero_or_one(gamma_res?);

        let mut rho_plain = random_field_elem();
        let mut old_acc = old_engine.deal_secret(rho_plain)?;
        let mut new_acc = new_engine.deal_secret(rho_plain)?;
        volatile_zero_u128(&mut rho_plain);

        let mut weight = gamma;
        let mut weight_sum = 0u128;
        for (old_s, new_s) in old_slots.iter().zip(new_slots.iter()) {
            let t_old = old_s.scale(weight)?;
            let t_new = new_s.scale(weight)?;
            old_acc = old_acc.add(&t_old)?;
            new_acc = new_acc.add(&t_new)?;
            weight_sum = add_mod(weight_sum, weight);
            weight = mul_mod(weight, gamma);
        }

        let old_sid = derive_sub_session_id(session_id, b"XEQVOLD0", 1, 0);
        let new_sid = derive_sub_session_id(session_id, b"XEQVNEW0", 2, 0);
        let old_open = old_engine.open_and_mac_check(old_sid, &old_acc, commit_scheme)?;
        let new_open = new_engine.open_and_mac_check(new_sid, &new_acc, commit_scheme)?;
        let expected_new_open = add_mod(old_open, mul_mod(expected_slot_shift, weight_sum));
        if !ct_eq_u128(expected_new_open, new_open) {
            return Err(RatchetError::HandoverConservationFailed);
        }
        Ok(())
    }

    /// H-16: Zero-leak cross-epoch blinded RLC equivalence check for raw unshifted slots
    /// (`expected_slot_shift == 0`).
    pub fn verify_cross_epoch_equivalence<C: SpdzCommitmentScheme>(
        session_id: u64,
        old_engine: &SpdzProtocolEngine,
        old_slots: &[AuthValue],
        new_engine: &SpdzProtocolEngine,
        new_slots: &[AuthValue],
        commit_scheme: &C,
    ) -> Result<(), RatchetError> {
        Self::verify_cross_epoch_equivalence_with_shift(
            session_id,
            old_engine,
            old_slots,
            new_engine,
            new_slots,
            0,
            commit_scheme,
        )
    }

    /// C-15 / H-16: Verify a single epoch-bound slot with per-epoch non-zero MAC offset `beta_e`
    /// so zero-value shares from Epoch `e` (`alpha_e * 0 == 0 == alpha_{e+1} * 0`) can NEVER replay
    /// across epochs AND forged all-zero `AuthValue` (`value == 0 && mac == 0`) can NEVER forge
    /// `PRIME_P - beta_e`!
    pub fn verify_epoch_bound_slot<C: SpdzCommitmentScheme>(
        session_id: u64,
        epoch: u64,
        engine: &SpdzProtocolEngine,
        slot_with_offset: &AuthValue,
        commit_scheme: &C,
    ) -> Result<u128, BlameCertificate> {
        if slot_with_offset.is_empty()
            || slot_with_offset
                .shares()
                .iter()
                .all(|s| s.value == 0 && s.mac == 0)
        {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::GlobalMacCheckAbort,
                Vec::new(),
            ));
        }
        let beta_e = Self::epoch_binding_offset(epoch);
        let opened = Self::verify_single_slot_mac(session_id, engine, slot_with_offset, commit_scheme)?;
        if ct_eq_u128(opened, 0) {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::GlobalMacCheckAbort,
                opened.to_le_bytes().to_vec(),
            ));
        }
        let unshifted = sub_mod(opened, beta_e);
        let range_bits = engine.config().range_bits;
        let max_val = if range_bits >= 64 {
            u64::MAX as u128
        } else {
            (1u128 << range_bits) - 1
        };
        if unshifted > max_val {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::RangeProofFailed,
                unshifted.to_le_bytes().to_vec(),
            ));
        }
        Ok(unshifted)
    }

    /// Bind a plaintext slot value `val` to `epoch` by shifting by non-zero `epoch_binding_offset(epoch)`
    /// prior to SPDZ dealing so even `val == 0` produces a non-zero epoch-specific MAC!
    pub fn deal_epoch_bound_slot(
        epoch: u64,
        engine: &SpdzProtocolEngine,
        val: u128,
    ) -> Result<AuthValue, SpdzError> {
        if val >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        let shifted = add_mod(val, Self::epoch_binding_offset(epoch));
        engine.deal_secret(shifted)
    }

    /// Zero-leak blinded RLC MAC verification of a vector of `AuthValue` slots under `engine`.
    pub fn verify_blinded_rlc_under_engine<C: SpdzCommitmentScheme>(
        session_id: u64,
        engine: &SpdzProtocolEngine,
        slots: &[AuthValue],
        commit_scheme: &C,
    ) -> Result<(), RatchetError> {
        let n = engine.num_parties();
        let mut party_rands: Vec<u128> = (0..n).map(|_| random_field_elem()).collect();
        let coin_sid = derive_sub_session_id(session_id, b"BRLCCOIN", 0, 0);
        let gamma_res = engine.joint_coin_flip(coin_sid, &party_rands, commit_scheme);
        volatile_zero_u128_slice(&mut party_rands);
        let gamma = ct_nonzero_or_one(gamma_res?);

        // Blind accumulator with fresh uniform `[rho]` so opening leaks 0 bits about slots.
        let mut rho_plain = random_field_elem();
        let mut acc = engine.deal_secret(rho_plain)?;
        volatile_zero_u128(&mut rho_plain);

        let mut weight = gamma;
        for slot in slots {
            let term = slot.scale(weight)?;
            acc = acc.add(&term)?;
            weight = mul_mod(weight, gamma);
        }

        let open_sid = derive_sub_session_id(session_id, b"BRLCOPEN", 1, 0);
        let _blinded_open = engine.open_and_mac_check(open_sid, &acc, commit_scheme)?;
        Ok(())
    }

    /// Inject a forged / corrupted share check helper: verifies that a corrupted `AuthValue`
    /// fails MAC verification under `engine` and returns a `BlameCertificate`.
    pub fn verify_single_slot_mac<C: SpdzCommitmentScheme>(
        session_id: u64,
        engine: &SpdzProtocolEngine,
        slot: &AuthValue,
        commit_scheme: &C,
    ) -> Result<u128, BlameCertificate> {
        if slot.len() != engine.num_parties() {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::MissingPartyShare,
                Vec::new(),
            ));
        }
        engine.open_and_mac_check(session_id, slot, commit_scheme)
    }
}

/// Epoch-bound Pure-IT USS verifier share tracker that enforces hard epoch expiration,
/// single-use burn-on-verify consumption (`MED-09`), redacts secret verifier shares in `Debug`,
/// and volatile-zeroizes all shares on verification, rollover, and `Drop`.
pub struct UssEpochTracker {
    active_epoch: u64,
    /// `(epoch, account_id, slot_id) -> UssVerifierShare`
    shares: BTreeMap<(u64, [u8; 32], u64), UssVerifierShare>,
    /// MED-09: Permanently burned `(epoch, account_id, slot_id)` slots within active/future epochs.
    burned_slots: BTreeSet<(u64, [u8; 32], u64)>,
}

impl fmt::Debug for UssEpochTracker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UssEpochTracker")
            .field("active_epoch", &self.active_epoch)
            .field("live_share_count", &self.shares.len())
            .field("burned_slot_count", &self.burned_slots.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for UssEpochTracker {
    fn drop(&mut self) {
        // Explicit drain guarantees every `UssVerifierShare::drop` volatile-zeroization runs.
        self.shares.clear();
    }
}

/// L-05: Maximum allowed forward epoch lookahead for `enroll_share` and `advance_epoch`.
pub const MAX_FUTURE_EPOCH_LOOKAHEAD: u64 = 16;

/// L-05: Hard upper bound on simultaneously enrolled USS verifier shares in `UssEpochTracker`.
pub const MAX_ENROLLED_USS_SHARES: usize = 65_536;

impl UssEpochTracker {
    pub const fn new(initial_epoch: u64) -> Self {
        Self {
            active_epoch: initial_epoch,
            shares: BTreeMap::new(),
            burned_slots: BTreeSet::new(),
        }
    }

    #[inline]
    pub const fn active_epoch(&self) -> u64 {
        self.active_epoch
    }

    /// Enroll a verifier share strictly bound to `epoch`. Rejects already-expired epochs,
    /// unbounded distant future epochs (`L-05`), `u64::MAX`, capacity overflow, and duplicate or
    /// already-burned `(epoch, account_id, slot_id)` enrollments (`L-04` / `MED-09` / `L-05`).
    pub fn enroll_share(
        &mut self,
        epoch: u64,
        account_id: [u8; 32],
        share: UssVerifierShare,
    ) -> Result<(), RatchetError> {
        if epoch == u64::MAX {
            return Err(RatchetError::EpochOverflow);
        }
        if epoch < self.active_epoch {
            return Err(RatchetError::EpochExpired {
                share_epoch: epoch,
                active_epoch: self.active_epoch,
            });
        }
        if epoch.saturating_sub(self.active_epoch) > MAX_FUTURE_EPOCH_LOOKAHEAD {
            return Err(RatchetError::EpochLookaheadExceeded {
                requested_epoch: epoch,
                active_epoch: self.active_epoch,
                max_lookahead: MAX_FUTURE_EPOCH_LOOKAHEAD,
            });
        }
        if self.shares.len() >= MAX_ENROLLED_USS_SHARES {
            return Err(RatchetError::EnrollmentCapacityExceeded {
                max_shares: MAX_ENROLLED_USS_SHARES,
            });
        }
        let key = (epoch, account_id, share.slot_id);
        if self.shares.contains_key(&key) || self.burned_slots.contains(&key) {
            return Err(RatchetError::DuplicateSlotEnrollment);
        }
        self.shares.insert(key, share);
        Ok(())
    }

    /// Query whether a share is enrolled and unburned in EXACTLY `self.active_epoch` without
    /// leaking a cloneable `&UssVerifierShare` reference (`M-11` / `H-16` / `MED-09`).
    ///
    /// All verification MUST go through [`Self::verify_and_burn`] and single-use extraction
    /// through [`Self::take_active_share`].
    pub fn has_active_share(
        &self,
        epoch: u64,
        account_id: [u8; 32],
        slot_id: u64,
    ) -> Result<bool, RatchetError> {
        if epoch != self.active_epoch {
            return Err(RatchetError::EpochExpired {
                share_epoch: epoch,
                active_epoch: self.active_epoch,
            });
        }
        let key = (epoch, account_id, slot_id);
        if self.burned_slots.contains(&key) {
            return Err(RatchetError::SlotAlreadyBurned);
        }
        Ok(self.shares.contains_key(&key))
    }

    /// Atomically remove and permanently burn an active verifier share for single-use consumption
    /// (`MED-09`). Rejects non-active epochs and already-burned slots.
    pub fn take_active_share(
        &mut self,
        epoch: u64,
        account_id: [u8; 32],
        slot_id: u64,
    ) -> Result<Option<UssVerifierShare>, RatchetError> {
        if epoch != self.active_epoch {
            return Err(RatchetError::EpochExpired {
                share_epoch: epoch,
                active_epoch: self.active_epoch,
            });
        }
        let key = (epoch, account_id, slot_id);
        if self.burned_slots.contains(&key) {
            return Err(RatchetError::SlotAlreadyBurned);
        }
        let removed = self.shares.remove(&key);
        if removed.is_some() {
            self.burned_slots.insert(key);
        }
        Ok(removed)
    }

    /// Verify a one-time USS signature in constant time and IMMEDIATELY remove, volatile-zeroize,
    /// and permanently mark `(epoch, account_id, sig.slot_id)` burned (`MED-09`).
    pub fn verify_and_burn(
        &mut self,
        epoch: u64,
        account_id: [u8; 32],
        msg: &UssMessageLimbs,
        sig: &UssSignature,
    ) -> Result<(), RatchetError> {
        if epoch != self.active_epoch {
            return Err(RatchetError::EpochExpired {
                share_epoch: epoch,
                active_epoch: self.active_epoch,
            });
        }
        let key = (epoch, account_id, sig.slot_id);
        if self.burned_slots.contains(&key) {
            return Err(RatchetError::SlotAlreadyBurned);
        }
        let Some(share) = self.shares.get(&key) else {
            return Err(RatchetError::SlotNotFound);
        };
        share
            .verify(msg, sig)
            .map_err(|_| RatchetError::UssVerificationFailed)?;
        // Verified: remove, volatile-zeroize on drop, and permanently mark burned.
        let consumed = self.shares.remove(&key);
        drop(consumed);
        self.burned_slots.insert(key);
        Ok(())
    }

    /// Returns `true` iff `(epoch, account_id, slot_id)` has already been permanently burned.
    #[inline]
    pub fn is_slot_burned(&self, epoch: u64, account_id: [u8; 32], slot_id: u64) -> bool {
        self.burned_slots.contains(&(epoch, account_id, slot_id))
    }

    /// Advance the active epoch to `new_epoch`, rejecting non-monotonic rollbacks (`<= active_epoch`,
    /// L-04), `u64::MAX`, and unbounded forward jumps (`> MAX_FUTURE_EPOCH_LOOKAHEAD`, L-05), and
    /// removing + volatile-zeroizing every share from epochs `< new_epoch`.
    pub fn advance_epoch(&mut self, new_epoch: u64) -> Result<usize, RatchetError> {
        if new_epoch == u64::MAX {
            return Err(RatchetError::EpochOverflow);
        }
        if new_epoch <= self.active_epoch {
            return Err(RatchetError::EpochRollback {
                requested_epoch: new_epoch,
                active_epoch: self.active_epoch,
            });
        }
        if new_epoch.saturating_sub(self.active_epoch) > MAX_FUTURE_EPOCH_LOOKAHEAD {
            return Err(RatchetError::EpochLookaheadExceeded {
                requested_epoch: new_epoch,
                active_epoch: self.active_epoch,
                max_lookahead: MAX_FUTURE_EPOCH_LOOKAHEAD,
            });
        }
        self.active_epoch = new_epoch;
        let expired_keys: Vec<(u64, [u8; 32], u64)> = self
            .shares
            .keys()
            .copied()
            .filter(|(ep, _, _)| *ep < new_epoch)
            .collect();
        let count = expired_keys.len();
        for k in expired_keys {
            if let Some(share) = self.shares.remove(&k) {
                // `UssVerifierShare` implements Drop with volatile zeroization.
                drop(share);
            }
        }
        self.burned_slots.retain(|(ep, _, _)| *ep >= new_epoch);
        Ok(count)
    }

    #[inline]
    pub fn live_share_count(&self) -> usize {
        self.shares.len()
    }
}

/// Pure-IT helper verifying that a reconstructed value from any `N-1` parties' shares has zero
/// correlation with the actual secret across Epoch `e` (`{0..N-2}`) and Epoch `e+1` (`{1..N-1}`).
pub fn reconstruct_partial_sum(shares: &[u128]) -> u128 {
    let mut acc = 0u128;
    for &s in shares {
        acc = add_mod(acc, s);
    }
    acc
}

/// Helper computing `sub_mod` difference between two epoch views (used in audit tests).
#[inline]
pub fn share_delta(a: u128, b: u128) -> u128 {
    sub_mod(a, b)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spdz_mpc::ItCwCommitmentScheme;
    use crate::uss_it::{UssParams, UssSigningSlot};

    #[test]
    fn test_mobile_adversary_15_of_16_epoch1_and_different_15_of_16_epoch2() {
        // Adversarial Suite #1 from #29/#56:
        // Mobile adversary compromises parties {0..14} (15/16) in Epoch 1, then migrates to
        // a DIFFERENT 15/16 set {1..15} in Epoch 2 (having now compromised ALL 16 validators
        // across the two epochs!).
        let n = 16usize;
        let cfg = SpdzCommitteeConfig::default_for_parties(n).unwrap();
        let engine_e1 = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let secret_balances: [u128; 4] = [
            1_000_000_000,
            21_000_000_000_000,
            42,
            987_654_321_000,
        ];
        let slots_e1: Vec<AuthValue> = secret_balances
            .iter()
            .map(|&b| EpochRatchetEngine::deal_epoch_bound_slot(1, &engine_e1, b).unwrap())
            .collect();

        // Snapshot Epoch-1 adversary view: parties 0..15 (missing honest party 15).
        let e1_stolen_alphas: Vec<u128> = (0..15)
            .map(|i| engine_e1.party_keys()[i].alpha_share())
            .collect();
        let e1_stolen_val_shares: Vec<u128> = (0..15)
            .map(|i| slots_e1[0].shares()[i].value)
            .collect();
        let e1_stolen_mac_shares: Vec<u128> = (0..15)
            .map(|i| slots_e1[0].shares()[i].mac)
            .collect();
        let e1_true_alpha: u128 = engine_e1
            .party_keys()
            .iter()
            .fold(0u128, |acc, k| add_mod(acc, k.alpha_share()));

        // Prepare sacrificed Beaver triples for the epoch ratchet.
        let triples: Vec<AuthBeaverTriple> = (0..slots_e1.len())
            .map(|i| {
                let p = engine_e1.generate_beaver_triple().unwrap();
                let s = engine_e1.generate_beaver_triple().unwrap();
                let t = random_nonzero_field_elem();
                engine_e1
                    .sacrifice_verify_triple(100 + i as u64 * 10, p, s, t, &commit)
                    .unwrap()
            })
            .collect();

        // Execute Epoch 1 -> Epoch 2 self-healing ratchet!
        let mut ratchet = EpochRatchetEngine::new(1);
        let res = ratchet
            .ratchet_spdz_epoch(500, engine_e1, slots_e1, triples, &commit)
            .unwrap();
        assert_eq!(res.receipt.old_epoch, 1);
        assert_eq!(res.receipt.new_epoch, 2);
        assert_eq!(res.receipt.slots_ratcheted, 4);
        assert!(res.receipt.blinded_mac_verified);

        let engine_e2 = res.engine;
        let slots_e2 = res.slots;

        // 1. Verify exact balance preservation under Epoch-2 epoch-bound SPDZ MACs.
        for (idx, (&expected, slot)) in secret_balances.iter().zip(slots_e2.iter()).enumerate() {
            let opened = EpochRatchetEngine::verify_epoch_bound_slot(
                900 + idx as u64,
                2,
                &engine_e2,
                slot,
                &commit,
            )
            .unwrap();
            assert_eq!(opened, expected, "slot {idx} balance corrupted across ratchet");
        }

        // 2. Verify global MAC key genuinely rotated (`alpha_e2 != alpha_e1`).
        let e2_true_alpha: u128 = engine_e2
            .party_keys()
            .iter()
            .fold(0u128, |acc, k| add_mod(acc, k.alpha_share()));
        assert_ne!(e1_true_alpha, e2_true_alpha);

        // 3. Mobile adversary now compromises parties {1..15} in Epoch 2 (leaving ONLY party 0
        //    honest!) and tries to combine Epoch-1 party {0..14} + Epoch-2 party 15 to recover
        //    either the secret balance OR `alpha_e2`!
        let e2_party15_alpha = engine_e2.party_keys()[15].alpha_share();
        let e2_party15_val = slots_e2[0].shares()[15].value;
        let e2_party15_mac = slots_e2[0].shares()[15].mac;

        let mobile_alpha_guess = add_mod(reconstruct_partial_sum(&e1_stolen_alphas), e2_party15_alpha);
        let mobile_val_guess = add_mod(reconstruct_partial_sum(&e1_stolen_val_shares), e2_party15_val);
        let mobile_mac_guess = add_mod(reconstruct_partial_sum(&e1_stolen_mac_shares), e2_party15_mac);

        assert_ne!(mobile_alpha_guess, e2_true_alpha, "mobile adversary recovered alpha_e2!");
        assert_ne!(mobile_val_guess, secret_balances[0], "mobile adversary recovered secret balance!");
        assert_ne!(
            mobile_mac_guess,
            mul_mod(e2_true_alpha, secret_balances[0]),
            "mobile adversary recovered valid MAC!"
        );

        // 4. Mobile adversary attempts to forge a +1 vern inflation in Epoch 2 using its guessed
        //    `alpha` on party 1's share -> MUST abort with `GlobalMacCheckAbort`!
        let mut forged_slot = slots_e2[0].clone();
        forged_slot.shares_mut()[1].value = add_mod(forged_slot.shares()[1].value, 1);
        forged_slot.shares_mut()[1].mac =
            add_mod(forged_slot.shares()[1].mac, mobile_alpha_guess);
        let err = engine_e2
            .open_and_mac_check(1200, &forged_slot, &commit)
            .expect_err("forged Epoch-2 share MUST abort!");
        assert_eq!(err.reason, CheaterReason::GlobalMacCheckAbort);
    }

    #[test]
    fn test_glass_break_committee_handover_16_to_5_honest_minority() {
        let cfg = SpdzCommitteeConfig::default_for_parties(16).unwrap();
        let engine_16 = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let balances = [500_000u128, 9_999_999u128, 0u128];
        let slots: Vec<AuthValue> = balances
            .iter()
            .map(|&v| EpochRatchetEngine::deal_epoch_bound_slot(7, &engine_16, v).unwrap())
            .collect();

        // Glass-Break ejects 11 Byzantine validators and reconstitutes a 5-validator honest committee!
        let mut ratchet = EpochRatchetEngine::new(7);
        let handed = ratchet
            .handover_spdz_committee(2000, engine_16, slots, 5, &commit)
            .unwrap();
        assert_eq!(handed.receipt.old_num_parties, 16);
        assert_eq!(handed.receipt.new_num_parties, 5);
        assert_eq!(handed.receipt.new_epoch, 8);
        assert!(handed.receipt.blinded_mac_verified);

        for (i, (&expected, slot)) in balances.iter().zip(handed.slots.iter()).enumerate() {
            assert_eq!(slot.len(), 5);
            let opened = EpochRatchetEngine::verify_epoch_bound_slot(
                2100 + i as u64,
                8,
                &handed.engine,
                slot,
                &commit,
            )
            .unwrap();
            assert_eq!(opened, expected);
        }
    }

    #[test]
    fn test_uss_epoch_expiry_and_purge() {
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let slot = UssSigningSlot::generate(0, params).unwrap();
        let v0 = slot.derive_verifier_share(0).unwrap();
        let v0_dup = slot.derive_verifier_share(0).unwrap();
        let acct = [0x42u8; 32];

        let mut tracker = UssEpochTracker::new(1);
        tracker.enroll_share(1, acct, v0).unwrap();
        // L-04: duplicate enrollment rejected instead of silent overwrite.
        assert_eq!(
            tracker.enroll_share(1, acct, v0_dup),
            Err(RatchetError::DuplicateSlotEnrollment)
        );
        assert_eq!(tracker.live_share_count(), 1);
        assert!(tracker.has_active_share(1, acct, 0).unwrap());

        // Advance to Epoch 2 -> Epoch-1 share is purged and zeroized, lookups fail with EpochExpired.
        let purged = tracker.advance_epoch(2).unwrap();
        assert_eq!(purged, 1);
        assert_eq!(tracker.live_share_count(), 0);
        // L-04: rollback/replay advance_epoch rejected!
        assert_eq!(
            tracker.advance_epoch(2),
            Err(RatchetError::EpochRollback {
                requested_epoch: 2,
                active_epoch: 2
            })
        );
        assert_eq!(
            tracker.advance_epoch(1),
            Err(RatchetError::EpochRollback {
                requested_epoch: 1,
                active_epoch: 2
            })
        );
        assert!(matches!(
            tracker.has_active_share(1, acct, 0),
            Err(RatchetError::EpochExpired {
                share_epoch: 1,
                active_epoch: 2
            })
        ));

        // H-16: Future epoch lookup (epoch 3 > active_epoch 2) MUST also be rejected!
        let slot2 = UssSigningSlot::generate(1, params).unwrap();
        let v0_future = slot2.derive_verifier_share(0).unwrap();
        tracker.enroll_share(3, acct, v0_future).unwrap();
        assert!(matches!(
            tracker.has_active_share(3, acct, 1),
            Err(RatchetError::EpochExpired {
                share_epoch: 3,
                active_epoch: 2
            })
        ));
    }

    #[test]
    fn test_h16_m09_handover_conservation_epoch_offset_and_overflow_rejection() {
        let commit = ItCwCommitmentScheme::new_random();
        let cfg_old = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let cfg_new = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let eng_old = SpdzProtocolEngine::new(cfg_old).unwrap();
        let eng_new = SpdzProtocolEngine::new(cfg_new).unwrap();

        // H-16: Cross-epoch equivalence catches a Byzantine validator injecting +1 during handover!
        let old_slots = vec![eng_old.deal_secret(1000).unwrap(), eng_old.deal_secret(2000).unwrap()];
        let inflated_new = vec![eng_new.deal_secret(1000).unwrap(), eng_new.deal_secret(2001).unwrap()];
        assert_eq!(
            EpochRatchetEngine::verify_cross_epoch_equivalence(
                3000,
                &eng_old,
                &old_slots,
                &eng_new,
                &inflated_new,
                &commit,
            ),
            Err(RatchetError::HandoverConservationFailed)
        );

        // H-16: Per-epoch non-zero MAC offset stops zero-value cross-epoch replay!
        let zero_e1 = EpochRatchetEngine::deal_epoch_bound_slot(1, &eng_old, 0).unwrap();
        assert_eq!(
            EpochRatchetEngine::verify_epoch_bound_slot(3010, 1, &eng_old, &zero_e1, &commit)
                .unwrap(),
            0
        );
        // Replaying Epoch-1 zero slot under Epoch-2 key fails MAC verification (no longer 0*alpha=0)!
        assert!(
            EpochRatchetEngine::verify_epoch_bound_slot(3011, 2, &eng_new, &zero_e1, &commit)
                .is_err()
        );

        // M-09: Epoch counter at u64::MAX rejects further ratchet/handover with EpochOverflow!
        let mut max_ratchet = EpochRatchetEngine::new(u64::MAX);
        assert!(matches!(
            max_ratchet.handover_spdz_committee(3020, eng_old, old_slots, 4, &commit),
            Err(RatchetError::EpochOverflow)
        ));

        // M-07 regression: Epoch-bound ratchet & handover shift slots by `beta_{e+1} - beta_e`
        // so epoch-bound slots (including zero balances) verify cleanly at epoch e+1 and FAIL
        // under epoch e!
        let cfg_m07 = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let eng_e1 = SpdzProtocolEngine::new(cfg_m07).unwrap();
        let eb_slots = vec![
            EpochRatchetEngine::deal_epoch_bound_slot(1, &eng_e1, 0).unwrap(),
            EpochRatchetEngine::deal_epoch_bound_slot(1, &eng_e1, 12_345).unwrap(),
        ];
        let mut eb_ratchet = EpochRatchetEngine::new(1);
        let triples: Vec<_> = (0..eb_slots.len())
            .map(|_| eng_e1.generate_beaver_triple().unwrap())
            .collect();
        let r_e2 = eb_ratchet
            .ratchet_epoch_bound_spdz_epoch(3100, eng_e1, eb_slots, triples, &commit)
            .unwrap();
        assert_eq!(r_e2.receipt.new_epoch, 2);
        assert_eq!(
            EpochRatchetEngine::verify_epoch_bound_slot(3110, 2, &r_e2.engine, &r_e2.slots[0], &commit)
                .unwrap(),
            0
        );
        assert_eq!(
            EpochRatchetEngine::verify_epoch_bound_slot(3111, 2, &r_e2.engine, &r_e2.slots[1], &commit)
                .unwrap(),
            12_345
        );
        // Committee handover preserves epoch-bound values cleanly into epoch 3!
        let r_e3 = eb_ratchet
            .handover_epoch_bound_spdz_committee(3200, r_e2.engine, r_e2.slots, 5, &commit)
            .unwrap();
        assert_eq!(r_e3.receipt.new_epoch, 3);
        assert_eq!(
            EpochRatchetEngine::verify_epoch_bound_slot(3210, 3, &r_e3.engine, &r_e3.slots[0], &commit)
                .unwrap(),
            0
        );
        assert_eq!(
            EpochRatchetEngine::verify_epoch_bound_slot(3211, 3, &r_e3.engine, &r_e3.slots[1], &commit)
                .unwrap(),
            12_345
        );
    }

    #[test]
    fn test_h06_aborted_ratchet_and_handover_preserve_live_balances_and_mac_keys() {
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let old_engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let old_slots = vec![
            old_engine.deal_secret(42_000).unwrap(),
            old_engine.deal_secret(13_370).unwrap(),
        ];

        // 1a. MED-14: Aborted `ratchet_spdz_epoch` (tampered/unsacrificed Beaver triple) MUST be
        // rejected upfront with BeaverSacrificeFailed BEFORE any opening, leaving `old_engine`
        // untainted and `old_slots` 100% intact!
        let mut bad_triples = vec![
            old_engine.generate_beaver_triple().unwrap(),
            old_engine.generate_beaver_triple().unwrap(),
        ];
        bad_triples[0].c.shares_mut()[1].value =
            add_mod(bad_triples[0].c.shares()[1].value, 999);

        let mut ratchet = EpochRatchetEngine::new(7);
        let err_sac = match ratchet.ratchet_spdz_epoch(4000, &old_engine, &old_slots, bad_triples, &commit) {
            Ok(_) => panic!("tampered triple must abort ratchet upfront"),
            Err(e) => e,
        };
        assert!(matches!(
            err_sac,
            RatchetError::Spdz(SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            }))
        ));
        assert_eq!(ratchet.current_epoch(), 7);
        assert!(!old_engine.is_tainted());

        // 1b. Explicitly unsacrificed triple from `generate_unverified_beaver_triple` MUST also be
        // rejected upfront with BeaverSacrificeFailed!
        let unsac_triples = vec![
            old_engine.generate_unverified_beaver_triple().unwrap(),
            old_engine.generate_unverified_beaver_triple().unwrap(),
        ];
        let err_unsac =
            match ratchet.ratchet_spdz_epoch(4001, &old_engine, &old_slots, unsac_triples, &commit) {
                Ok(_) => panic!("unsacrificed triple must abort ratchet upfront"),
                Err(e) => e,
            };
        assert!(matches!(
            err_unsac,
            RatchetError::Spdz(SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            }))
        ));
        assert_eq!(ratchet.current_epoch(), 7);

        // 1c. C-01 regression: tampered slot share triggers MAC check abort, permanently taints
        // `old_engine` so `alpha` can NEVER be reused post-abort, while underlying live slots
        // remain untouched!
        let mut bad_slots = old_slots.clone();
        bad_slots[0].shares_mut()[1].value = add_mod(bad_slots[0].shares()[1].value, 999);
        let good_triples = vec![
            old_engine.generate_beaver_triple().unwrap(),
            old_engine.generate_beaver_triple().unwrap(),
        ];
        let err = match ratchet.ratchet_spdz_epoch(4002, &old_engine, &bad_slots, good_triples, &commit) {
            Ok(_) => panic!("corrupt slot share must abort ratchet"),
            Err(e) => e,
        };
        assert!(matches!(
            err,
            RatchetError::Blame(_) | RatchetError::Spdz(SpdzError::Blame(_))
        ));
        assert_eq!(ratchet.current_epoch(), 7);
        assert!(old_engine.is_tainted());
        assert!(old_engine.open_and_mac_check(4010, &old_slots[0], &commit).is_err());
        let sum0 = old_slots[0]
            .shares()
            .iter()
            .fold(0u128, |a, s| add_mod(a, s.value));
        let sum1 = old_slots[1]
            .shares()
            .iter()
            .fold(0u128, |a, s| add_mod(a, s.value));
        assert_eq!(sum0, 42_000);
        assert_eq!(sum1, 13_370);

        // 2. Non-MAC parameter abort (`EmptyCommittee`) on a fresh untainted engine returns
        // `RatchetAbort` with untouched untainted `old_engine` and `old_slots` intact!
        let fresh_engine = SpdzProtocolEngine::new(cfg).unwrap();
        let fresh_slots = vec![
            fresh_engine.deal_secret(42_000).unwrap(),
            fresh_engine.deal_secret(13_370).unwrap(),
        ];
        let abort = match ratchet.try_handover_spdz_committee(4020, fresh_engine, fresh_slots, 1, &commit) {
            Ok(_) => panic!("1-party handover must abort"),
            Err(a) => a,
        };
        assert!(matches!(abort.error, RatchetError::EmptyCommittee));
        assert!(!abort.old_engine.is_tainted());
        assert_eq!(ratchet.current_epoch(), 7);
        assert_eq!(
            abort
                .old_engine
                .open_and_mac_check(4030, &abort.old_slots[0], &commit)
                .unwrap(),
            42_000
        );
        assert_eq!(
            abort
                .old_engine
                .open_and_mac_check(4031, &abort.old_slots[1], &commit)
                .unwrap(),
            13_370
        );
    }

    #[test]
    fn test_c15_all_zero_authvalue_forgery_and_zero_balance_replay_rejected() {
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        // C-15 exploit #1: Unprivileged attacker with 0 keys fabricates all-zero AuthValue
        // (value = 0, mac = 0 for all N parties) trying to forge `PRIME_P - beta_e`!
        let forged_zero = AuthValue::from_shares(
            (0..4u16)
                .map(|i| crate::spdz_mpc::SpdzShare::new(i, 0, 0).unwrap())
                .collect(),
        )
        .unwrap();
        let err = EpochRatchetEngine::verify_epoch_bound_slot(5001, 1, &engine, &forged_zero, &commit)
            .expect_err("all-zero forged AuthValue MUST be rejected!");
        assert_eq!(err.reason, CheaterReason::GlobalMacCheckAbort);

        // Even a non-all-zero sharing of 0 (valid MAC for 0) MUST be rejected because opened == 0!
        let valid_zero_unshifted = engine.deal_secret(0).unwrap();
        let err2 = EpochRatchetEngine::verify_epoch_bound_slot(
            5002,
            1,
            &engine,
            &valid_zero_unshifted,
            &commit,
        )
        .expect_err("unshifted 0 AuthValue MUST be rejected!");
        assert_eq!(err2.reason, CheaterReason::GlobalMacCheckAbort);

        // C-15 exploit #2: Primary ratchet_spdz_epoch shifts epoch offsets so old zero-balance
        // slots CANNOT replay into Epoch 2!
        let zero_e1 = EpochRatchetEngine::deal_epoch_bound_slot(1, &engine, 0).unwrap();
        let tr = engine.generate_beaver_triple().unwrap();
        let mut ratchet = EpochRatchetEngine::new(1);
        let e2 = ratchet
            .ratchet_spdz_epoch(5010, &engine, &[zero_e1.clone()], vec![tr], &commit)
            .unwrap();
        assert_eq!(
            EpochRatchetEngine::verify_epoch_bound_slot(5011, 2, &e2.engine, &e2.slots[0], &commit)
                .unwrap(),
            0
        );
        assert!(
            EpochRatchetEngine::verify_epoch_bound_slot(5012, 2, &e2.engine, &zero_e1, &commit)
                .is_err(),
            "old Epoch-1 zero slot MUST NOT verify in Epoch 2!"
        );

        // M-05 regression: ratcheted epoch-bound slots remain spendable via
        // `execute_verified_epoch_bound_transfer` using `epoch_binding_offset(new_epoch)`!
        let cfg_m05 = SpdzCommitteeConfig::new(4, 16).unwrap();
        let eng1 = SpdzProtocolEngine::new(cfg_m05).unwrap();
        let s_e1 = EpochRatchetEngine::deal_epoch_bound_slot(1, &eng1, 1_000).unwrap();
        let r_e1 = EpochRatchetEngine::deal_epoch_bound_slot(1, &eng1, 200).unwrap();
        let trs = vec![
            eng1.generate_beaver_triple().unwrap(),
            eng1.generate_beaver_triple().unwrap(),
        ];
        let mut rat = EpochRatchetEngine::new(1);
        let mut e2_spend = rat
            .ratchet_spdz_epoch(5020, &eng1, &[s_e1, r_e1], trs, &commit)
            .unwrap();
        let offset_e2 = EpochRatchetEngine::epoch_binding_offset(2);
        let v_bits = e2_spend.engine.deal_bits(350).unwrap();
        let rem_bits = e2_spend.engine.deal_bits(650).unwrap();
        let new_r_bits = e2_spend.engine.deal_bits(550).unwrap();
        let squares: Vec<_> = (0..3 * 16)
            .map(|_| e2_spend.engine.generate_beaver_square().unwrap())
            .collect();
        let blind_tr = e2_spend.engine.generate_beaver_triple().unwrap();
        let (left, right) = e2_spend.slots.split_at_mut(1);
        e2_spend
            .engine
            .execute_verified_epoch_bound_transfer(
                5021,
                offset_e2,
                &mut left[0],
                &mut right[0],
                &v_bits,
                &rem_bits,
                &new_r_bits,
                squares,
                blind_tr,
                19,
                &commit,
            )
            .expect("M-05: ratcheted epoch-bound slots must be spendable with offset");
        assert_eq!(
            EpochRatchetEngine::verify_epoch_bound_slot(5022, 2, &e2_spend.engine, &e2_spend.slots[0], &commit)
                .unwrap(),
            650
        );
        assert_eq!(
            EpochRatchetEngine::verify_epoch_bound_slot(5023, 2, &e2_spend.engine, &e2_spend.slots[1], &commit)
                .unwrap(),
            550
        );
    }

    #[test]
    fn test_med15_epoch_ratchet_debug_redacts_secrets() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let slot = EpochBoundSlot::deal(&engine, 1, 77_777).unwrap();
        let dbg_slot = format!("{:?}", slot);
        assert!(dbg_slot.contains("<redacted>"));
        assert!(!dbg_slot.contains("77777"));

        let commit = ItCwCommitmentScheme::new_random();
        let tr = engine.generate_beaver_triple().unwrap();
        let mut ratchet = EpochRatchetEngine::new(1);
        let ratcheted = ratchet
            .ratchet_spdz_epoch(6000, &engine, &[slot.into_inner()], vec![tr], &commit)
            .unwrap();
        let dbg_ratcheted = format!("{:?}", ratcheted);
        assert!(dbg_ratcheted.contains("<redacted>"));

        let params = UssParams::full_dishonest_majority(4).unwrap();
        let uss_slot = UssSigningSlot::generate(0, params).unwrap();
        let v0 = uss_slot.derive_verifier_share(0).unwrap();
        let mut tracker = UssEpochTracker::new(1);
        tracker.enroll_share(1, [0x55; 32], v0).unwrap();
        let dbg_tracker = format!("{:?}", tracker);
        assert!(dbg_tracker.contains("<redacted>"));
    }

    /// MED-09 + LOW-02 regression test:
    /// 1. `EpochBoundSlot::deal` rejects `logical_balance >= PRIME_P` with `FieldElementOutOfRange`.
    /// 2. `UssEpochTracker::verify_and_burn` consumes and volatile-zeroizes the slot on first
    ///    valid verification, rejecting intra-epoch replay and re-enrollment with `SlotAlreadyBurned`
    ///    / `DuplicateSlotEnrollment`.
    #[test]
    fn test_med09_low02_uss_burn_on_verify_and_epoch_bound_slot_range() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        assert_eq!(
            EpochBoundSlot::deal(&engine, 1, PRIME_P).unwrap_err(),
            SpdzError::FieldElementOutOfRange
        );
        assert_eq!(
            EpochBoundSlot::deal(&engine, 1, PRIME_P + 42).unwrap_err(),
            SpdzError::FieldElementOutOfRange
        );

        let params = UssParams::full_dishonest_majority(4).unwrap();
        let uss_slot = UssSigningSlot::generate(7, params).unwrap();
        let v0 = uss_slot.derive_verifier_share(0).unwrap();
        let v0_dup = uss_slot.derive_verifier_share(0).unwrap();
        let msg = UssMessageLimbs::pack_bytes_injective(&[0xABu8; 32]).unwrap();
        let sig = uss_slot.sign_and_consume(&msg);

        let acct = [0x44u8; 32];
        let mut tracker = UssEpochTracker::new(1);
        tracker.enroll_share(1, acct, v0).unwrap();

        // First valid verify_and_burn succeeds and immediately removes/burns the slot.
        tracker.verify_and_burn(1, acct, &msg, &sig).unwrap();
        assert!(tracker.is_slot_burned(1, acct, 7));
        assert_eq!(tracker.live_share_count(), 0);

        // Intra-epoch replay MUST fail closed with SlotAlreadyBurned.
        assert_eq!(
            tracker.verify_and_burn(1, acct, &msg, &sig),
            Err(RatchetError::SlotAlreadyBurned)
        );
        assert_eq!(
            tracker.has_active_share(1, acct, 7),
            Err(RatchetError::SlotAlreadyBurned)
        );
        assert_eq!(
            tracker.take_active_share(1, acct, 7),
            Err(RatchetError::SlotAlreadyBurned)
        );
        // Re-enrolling a burned slot in the same epoch MUST fail with DuplicateSlotEnrollment.
        assert_eq!(
            tracker.enroll_share(1, acct, v0_dup),
            Err(RatchetError::DuplicateSlotEnrollment)
        );
    }

    #[test]
    fn test_r14_m11_l05_uss_tracker_bounded_lookahead_and_no_share_leak() {
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let slot_a = UssSigningSlot::generate(1, params).unwrap();
        let slot_b = UssSigningSlot::generate(2, params).unwrap();
        let slot_c = UssSigningSlot::generate(3, params).unwrap();
        let acct = [0x99u8; 32];
        let mut tracker = UssEpochTracker::new(10);

        // L-05: Reject u64::MAX enrollment and distant future epochs > MAX_FUTURE_EPOCH_LOOKAHEAD!
        assert_eq!(
            tracker.enroll_share(u64::MAX, acct, slot_a.derive_verifier_share(0).unwrap()),
            Err(RatchetError::EpochOverflow)
        );
        assert_eq!(
            tracker.enroll_share(
                10 + MAX_FUTURE_EPOCH_LOOKAHEAD + 1,
                acct,
                slot_b.derive_verifier_share(0).unwrap(),
            ),
            Err(RatchetError::EpochLookaheadExceeded {
                requested_epoch: 10 + MAX_FUTURE_EPOCH_LOOKAHEAD + 1,
                active_epoch: 10,
                max_lookahead: MAX_FUTURE_EPOCH_LOOKAHEAD,
            })
        );
        // Enrolling at exact lookahead boundary succeeds.
        tracker
            .enroll_share(
                10 + MAX_FUTURE_EPOCH_LOOKAHEAD,
                acct,
                slot_c.derive_verifier_share(0).unwrap(),
            )
            .unwrap();

        // L-05: Reject u64::MAX and unbounded forward jumps in advance_epoch!
        assert_eq!(
            tracker.advance_epoch(u64::MAX),
            Err(RatchetError::EpochOverflow)
        );
        assert_eq!(
            tracker.advance_epoch(10 + MAX_FUTURE_EPOCH_LOOKAHEAD + 1),
            Err(RatchetError::EpochLookaheadExceeded {
                requested_epoch: 10 + MAX_FUTURE_EPOCH_LOOKAHEAD + 1,
                active_epoch: 10,
                max_lookahead: MAX_FUTURE_EPOCH_LOOKAHEAD,
            })
        );
        // Bounded jump to exact boundary succeeds and retains pre-enrolled share!
        tracker
            .advance_epoch(10 + MAX_FUTURE_EPOCH_LOOKAHEAD)
            .unwrap();
        assert!(
            tracker
                .has_active_share(10 + MAX_FUTURE_EPOCH_LOOKAHEAD, acct, 3)
                .unwrap()
        );
    }
}
