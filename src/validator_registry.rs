//! Permissionless Validator Admission, Rotation, Unbonding & Accountable Slashing Registry
//! for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code, zero hardcoded genesis elites.
//!
//! # Lifecycle & Security Guarantees
//! 1. **Deterministic Genesis (`GenesisConfig`)**: Initial validators and allocations come from an
//!    explicit [`GenesisConfig`] whose 256-bit `genesis_hash()` anchors block 0.
//! 2. **Permissionless Entry (`BondValidatorTx`)**: Any node holding the demand-scaled flat seat
//!    bond (`CoreBondPolicy::demand_scaled_bond`) can submit a cryptographically signed bond tx
//!    (1 seat = 1 equal vote; anti-plutocracy) and enter `OuterPoolProbation`.
//! 3. **Authenticated Bilateral PoP & 4D Diversity**: Candidates must complete probation epochs,
//!    pass authenticated bilateral Proof-of-Pad (with `SimulatedDevnet` rejected on mainnet),
//!    and satisfy `QuorumDiversityPolicy` (OS, CPU ISA, compiler lineage, ASN, geo cell) before
//!    entering the Active Core committee.
//! 4. **Verifiable Committee Rotation**: Slow-churn rotation (`<= max_core_rotations_per_window`)
//!    seeded deterministically by `EpochBeaconOutput` mixed with the locked previous epoch header
//!    hash so even a biased beacon cannot grind selection without rewriting finality-locked blocks.
//! 5. **Permissionless Exit (`UnbondValidatorTx`) & Post-Exit Slashing**: Exiting validators wait
//!    `unbonding_epochs` (default 60 epochs) while remaining **100% slashable** on any verified
//!    [`EquivocationProof`], defeating long-range / post-exit nothing-at-stake attacks.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use crate::dynamic_quorum::{
    CoreBondPolicy, QuorumDiversityPolicy, QuorumDiversityProfile, compute_bft_params,
    max_core_rotations_per_window,
};
use crate::entropy_beacon::EpochBeaconOutput;
use crate::p2p_mesh::NodeId;
use crate::pop_mining::PopTransportProvenance;
use crate::safety_finality::{
    ConsensusAuthVerifier, Digest32, EquivocationProof, ValidatorVoteSig, domain_digest_256,
};
use crate::tokenomics::{SlashingOffense, TokenomicsEngine, ValidatorId};

/// Errors returned by [`ValidatorRegistry`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegistryError {
    InvalidGenesis(String),
    InvalidSignature(String),
    ValidatorAlreadyRegistered(ValidatorId),
    ValidatorNotFound(ValidatorId),
    InvalidLifecycleTransition(String),
    DiversityViolation(String),
    SimulatedPopForbidden,
    TokenomicsError(String),
    FraudVerificationFailed(String),
    UnbondingNotReady { current_epoch: u64, unlock_epoch: u64 },
}

impl fmt::Display for RegistryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidGenesis(m) => write!(f, "invalid genesis config: {m}"),
            Self::InvalidSignature(m) => write!(f, "invalid validator signature: {m}"),
            Self::ValidatorAlreadyRegistered(id) => write!(f, "validator {id} already registered"),
            Self::ValidatorNotFound(id) => write!(f, "validator {id} not found"),
            Self::InvalidLifecycleTransition(m) => write!(f, "invalid lifecycle transition: {m}"),
            Self::DiversityViolation(m) => write!(f, "4D diversity violation: {m}"),
            Self::SimulatedPopForbidden => {
                write!(f, "simulated PoP transport provenance forbidden on mainnet")
            }
            Self::TokenomicsError(m) => write!(f, "tokenomics error: {m}"),
            Self::FraudVerificationFailed(m) => write!(f, "fraud proof verification failed: {m}"),
            Self::UnbondingNotReady {
                current_epoch,
                unlock_epoch,
            } => write!(
                f,
                "unbonding lockup active: epoch {current_epoch} < unlock_epoch {unlock_epoch}"
            ),
        }
    }
}

impl Error for RegistryError {}

/// Cryptographic & diversity identity of a Vernam validator (zero private keys stored here).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatorIdentity {
    pub validator_id: ValidatorId,
    pub node_id: NodeId,
    /// Public 256-bit OTS / Merkle root authenticating consensus votes & PoP submissions.
    pub ots_merkle_root: Digest32,
    /// Optional P=NP-proof split-verifier USS public commitment.
    pub uss_commitment: Option<[u8; 16]>,
    pub diversity: QuorumDiversityProfile,
}

/// Deterministic chain genesis configuration (no hardcoded privileged elites).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenesisConfig {
    pub chain_id: String,
    pub genesis_timestamp_secs: u64,
    pub genesis_validators: Vec<ValidatorIdentity>,
    pub bond_policy: CoreBondPolicy,
    pub diversity_policy: QuorumDiversityPolicy,
    /// Must be `false` on mainnet so simulated QKD/devnet PoP earns 0 weight and is rejected.
    pub allow_simulated_pop: bool,
    /// Maximum Active Core committee seats.
    pub max_core_seats: usize,
}

impl GenesisConfig {
    /// Deterministic 256-bit genesis hash anchored in Block 0 / Light Clients (M-22).
    pub fn genesis_hash(&self) -> Digest32 {
        let mut buf = Vec::new();
        buf.extend_from_slice(self.chain_id.as_bytes());
        buf.extend_from_slice(&self.genesis_timestamp_secs.to_le_bytes());
        buf.push(u8::from(self.allow_simulated_pop));
        buf.extend_from_slice(&(self.max_core_seats as u64).to_le_bytes());
        // M-22: Bind CoreBondPolicy & QuorumDiversityPolicy into genesis_hash!
        buf.extend_from_slice(&self.bond_policy.target_bonded_bps.to_le_bytes());
        buf.extend_from_slice(&self.bond_policy.min_bond_per_seat.to_le_bytes());
        match self.bond_policy.max_bond_per_seat {
            Some(v) => {
                buf.push(1);
                buf.extend_from_slice(&v.to_le_bytes());
            }
            None => buf.push(0),
        }
        buf.extend_from_slice(&self.bond_policy.outer_pool_probation_epochs.to_le_bytes());
        buf.extend_from_slice(&self.bond_policy.unbonding_epochs.to_le_bytes());
        buf.extend_from_slice(&self.bond_policy.rotation_window_epochs.to_le_bytes());
        for opt in [
            self.diversity_policy.max_per_os_family,
            self.diversity_policy.max_per_cpu_isa,
            self.diversity_policy.max_per_compiler_lineage,
            self.diversity_policy.max_per_geo_cell,
        ] {
            match opt {
                Some(v) => {
                    buf.push(1);
                    buf.extend_from_slice(&(v as u64).to_le_bytes());
                }
                None => buf.push(0),
            }
        }
        buf.extend_from_slice(&(self.diversity_policy.max_per_asn as u64).to_le_bytes());

        let mut sorted = self.genesis_validators.clone();
        sorted.sort_by_key(|v| v.validator_id);
        for v in &sorted {
            buf.extend_from_slice(&v.validator_id.to_le_bytes());
            buf.extend_from_slice(&v.node_id);
            buf.extend_from_slice(&v.ots_merkle_root);
            // M-22: Bind optional USS commitment into genesis_hash!
            match v.uss_commitment {
                Some(c) => {
                    buf.push(1);
                    buf.extend_from_slice(&c);
                }
                None => buf.push(0),
            }
            buf.push(v.diversity.os_family);
            buf.push(v.diversity.cpu_isa);
            buf.push(v.diversity.compiler_lineage);
            buf.extend_from_slice(&v.diversity.asn.to_le_bytes());
            buf.extend_from_slice(&v.diversity.geo_cell_id.to_le_bytes());
        }
        domain_digest_256(b"VRNM_GENESIS_V2", &[&buf])
    }
}

/// Lifecycle state of a registered validator inside [`ValidatorRegistry`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValidatorLifecycle {
    /// Bonded candidate completing mandatory Outer Pool probation + PoP audits.
    OuterPoolProbation { joined_epoch: u64 },
    /// Active equal-vote (`1 seat = 1 vote`) Core BFT consensus validator.
    ActiveCore { admitted_epoch: u64 },
    /// Exited Core; bond remains locked & 100% slashable until `unlock_epoch`.
    Unbonding { exit_epoch: u64, unlock_epoch: u64 },
    /// Unbonding completed and bond cleanly released.
    Exited { completed_epoch: u64 },
    /// Jailed for non-equivocation offense (e.g., PoP failure).
    Jailed { slashed_epoch: u64 },
    /// Permanently ejected after cryptographic [`EquivocationProof`] (100% bond burned).
    Ejected { slashed_epoch: u64 },
}

/// Full on-chain record for a registered validator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatorRecord {
    pub identity: ValidatorIdentity,
    pub lifecycle: ValidatorLifecycle,
    pub bond_locked: u64,
    pub verified_pop_epochs: u64,
    pub last_pop_epoch: Option<u64>,
    pub slashing_count: u32,
}

/// Signed permissionless transaction to bond and enter `OuterPoolProbation`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BondValidatorTx {
    pub chain_id: String,
    pub identity: ValidatorIdentity,
    pub bond_amount: u64,
    pub epoch: u64,
    pub sig: ValidatorVoteSig,
}

impl BondValidatorTx {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(136 + self.chain_id.len());
        out.extend_from_slice(b"VRNM_BOND_VAL_V3");
        out.extend_from_slice(&(self.chain_id.len() as u32).to_le_bytes());
        out.extend_from_slice(self.chain_id.as_bytes());
        out.extend_from_slice(&self.identity.validator_id.to_le_bytes());
        out.extend_from_slice(&self.identity.node_id);
        out.extend_from_slice(&self.identity.ots_merkle_root);
        // M-22: Bind optional uss_commitment into BondValidatorTx signature preimage!
        match self.identity.uss_commitment {
            Some(c) => {
                out.push(1);
                out.extend_from_slice(&c);
            }
            None => out.push(0),
        }
        out.extend_from_slice(&self.bond_amount.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.push(self.identity.diversity.os_family);
        out.push(self.identity.diversity.cpu_isa);
        out.push(self.identity.diversity.compiler_lineage);
        out.extend_from_slice(&self.identity.diversity.asn.to_le_bytes());
        out.extend_from_slice(&self.identity.diversity.geo_cell_id.to_le_bytes());
        out
    }
}

/// Signed permissionless transaction for an active validator to exit Core into `Unbonding`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnbondValidatorTx {
    pub chain_id: String,
    pub validator_id: ValidatorId,
    pub epoch: u64,
    pub sig: ValidatorVoteSig,
}

impl UnbondValidatorTx {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(48 + self.chain_id.len());
        out.extend_from_slice(b"VRNM_UNBOND_VAL_V2");
        out.extend_from_slice(&(self.chain_id.len() as u32).to_le_bytes());
        out.extend_from_slice(self.chain_id.as_bytes());
        out.extend_from_slice(&self.validator_id.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out
    }
}

/// Signed permissionless transaction for a `Jailed` validator to top up its bond and re-enter
/// `OuterPoolProbation` (H-14).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnjailValidatorTx {
    pub chain_id: String,
    pub validator_id: ValidatorId,
    pub top_up_amount: u64,
    pub epoch: u64,
    pub sig: ValidatorVoteSig,
}

impl UnjailValidatorTx {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(56 + self.chain_id.len());
        out.extend_from_slice(b"VRNM_UNJAIL_VAL_V1");
        out.extend_from_slice(&(self.chain_id.len() as u32).to_le_bytes());
        out.extend_from_slice(self.chain_id.as_bytes());
        out.extend_from_slice(&self.validator_id.to_le_bytes());
        out.extend_from_slice(&self.top_up_amount.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out
    }
}

/// Receipt describing a deterministic epoch committee rotation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommitteeRotationReceipt {
    pub epoch: u64,
    pub selection_seed: Digest32,
    pub promoted_to_core: Vec<ValidatorId>,
    pub active_core: Vec<ValidatorId>,
    pub validator_set_root: Digest32,
}

/// Permissionless validator registry integrating `CoreBondPolicy`, `QuorumDiversityPolicy`,
/// `TokenomicsEngine`, and accountable [`EquivocationProof`] slashing.
#[derive(Debug, Clone)]
pub struct ValidatorRegistry {
    chain_id: String,
    shard_id: u16,
    genesis_hash: Digest32,
    /// Canonical empty-genesis state+supply root anchored at height 0 (C-12).
    genesis_state_root: Digest32,
    /// Canonical genesis `ActiveCore` validator_set_root anchored at height 0 (C-12).
    genesis_validator_set_root: Digest32,
    current_epoch: u64,
    /// Verified epoch beacon output `gamma` anchored into Glass-Break recovery seeds (H-20).
    last_epoch_beacon_gamma: u128,
    /// Pre-ejection `ActiveCore` committee snapshot for `current_epoch` so slashing via
    /// `apply_equivocation_proof` before `reconstitute_after_glass_break` never deadlocks (H-19).
    epoch_core_committee: BTreeSet<ValidatorId>,
    /// ActiveCore validators who initiated voluntary unbonding during `current_epoch` (C-06).
    /// Non-offending voluntary exits are excluded from `compromised_core`, while equivocating
    /// exits remain counted so Byzantine unbonding can never deadlock Glass-Break reconstitution.
    voluntarily_unbonded_this_epoch: BTreeSet<ValidatorId>,
    /// Verified safe checkpoints anchored locally for Glass-Break recovery seed binding (H-20).
    anchored_checkpoints: BTreeMap<u64, crate::safety_finality::SubjectiveCheckpoint>,
    bond_policy: CoreBondPolicy,
    diversity_policy: QuorumDiversityPolicy,
    allow_simulated_pop: bool,
    max_core_seats: usize,
    records: BTreeMap<ValidatorId, ValidatorRecord>,
    /// Tracks recent Core promotions `(epoch, count)` to enforce slow-churn rotation caps.
    recent_rotations: Vec<(u64, usize)>,
    /// Tracks recent ActiveCore unbond exits `(epoch, count)` to enforce slow-churn exit caps (H-27).
    recent_exits: Vec<(u64, usize)>,
    /// Applied Glass-Break recovery boundaries `(last_safe_checkpoint_height, recovery_epoch)` so
    /// cross-epoch `EquivocationProof`s straddling a recovery cannot slash honest survivors (CRIT-16).
    recovery_boundaries: Vec<(u64, u64)>,
    /// Applied Glass-Break recovery parent-link pairs `(cp.height, pre_recovery_parent_hash,
    /// recovery_header_hash)` so even same-epoch headers at `cp.height + 1` linking pre-recovery
    /// vs post-recovery parents never falsely slash honest survivors (`R15-CRIT-04`).
    recovery_link_pairs: Vec<(u64, Digest32, Digest32)>,
}

impl ValidatorRegistry {
    /// Initialize a deterministic registry from [`GenesisConfig`].
    pub fn from_genesis(
        cfg: GenesisConfig,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<Self, RegistryError> {
        if cfg.chain_id.trim().is_empty() {
            return Err(RegistryError::InvalidGenesis("chain_id cannot be empty".into()));
        }
        if cfg.genesis_validators.len() < 4 {
            return Err(RegistryError::InvalidGenesis(
                "BFT genesis requires >= 4 validators".into(),
            ));
        }
        if cfg.max_core_seats < cfg.genesis_validators.len() {
            return Err(RegistryError::InvalidGenesis(
                "max_core_seats must be >= genesis validator count".into(),
            ));
        }
        cfg.bond_policy
            .validate()
            .map_err(|e| RegistryError::InvalidGenesis(e.to_string()))?;

        let bft = compute_bft_params(cfg.genesis_validators.len())
            .map_err(|e| RegistryError::InvalidGenesis(e.to_string()))?;
        let profiles: Vec<QuorumDiversityProfile> = cfg
            .genesis_validators
            .iter()
            .map(|v| v.diversity)
            .collect();
        cfg.diversity_policy
            .validate(&profiles, bft)
            .map_err(|e| RegistryError::DiversityViolation(e.to_string()))?;

        let genesis_hash = cfg.genesis_hash();
        let mut records = BTreeMap::new();
        let mut epoch_core_committee = BTreeSet::new();
        for v in cfg.genesis_validators {
            // M-23: Reject validator_id == 0 (invalid Shamir evaluation coordinate in dynamic_quorum).
            if v.validator_id == 0 {
                return Err(RegistryError::InvalidGenesis(
                    "validator_id == 0 is forbidden (Shamir coordinate 0 exposes secret F(0))".into(),
                ));
            }
            if records.contains_key(&v.validator_id) {
                return Err(RegistryError::ValidatorAlreadyRegistered(v.validator_id));
            }
            if tokenomics.vault(v.validator_id).is_none() {
                tokenomics
                    .register_genesis_validator(v.validator_id)
                    .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
            }
            let bond_locked = tokenomics
                .vault(v.validator_id)
                .map_or(0, |vlt| vlt.bond);
            epoch_core_committee.insert(v.validator_id);
            records.insert(
                v.validator_id,
                ValidatorRecord {
                    identity: v,
                    lifecycle: ValidatorLifecycle::ActiveCore { admitted_epoch: 0 },
                    bond_locked,
                    verified_pop_epochs: 0,
                    last_pop_epoch: None,
                    slashing_count: 0,
                },
            );
        }

        let empty_genesis_merkle = crate::state_validity::compute_merkle_root::<
            crate::protocol_bridge::Sha3StateHash256,
        >(&[]);
        let genesis_state_root = crate::state_validity::bind_state_and_supply_root(
            &empty_genesis_merkle,
            &crate::state_validity::SupplySnapshot::default(),
        );
        let mut reg = Self {
            chain_id: cfg.chain_id,
            shard_id: 0,
            genesis_hash,
            genesis_state_root,
            genesis_validator_set_root: [0u8; 32],
            current_epoch: 0,
            last_epoch_beacon_gamma: 0,
            epoch_core_committee,
            voluntarily_unbonded_this_epoch: BTreeSet::new(),
            anchored_checkpoints: BTreeMap::new(),
            bond_policy: cfg.bond_policy,
            diversity_policy: cfg.diversity_policy,
            allow_simulated_pop: cfg.allow_simulated_pop,
            max_core_seats: cfg.max_core_seats,
            records,
            recent_rotations: Vec::new(),
            recent_exits: Vec::new(),
            recovery_boundaries: Vec::new(),
            recovery_link_pairs: Vec::new(),
        };
        reg.genesis_validator_set_root = reg.validator_set_root();
        Ok(reg)
    }

    pub fn chain_id(&self) -> &str {
        &self.chain_id
    }

    /// Fixed shard ID bound to this registry (H-20: prevents cross-shard fraud replay).
    #[inline]
    pub const fn shard_id(&self) -> u16 {
        self.shard_id
    }

    /// Bind this registry to a specific `shard_id` (H-20).
    pub fn set_shard_id(&mut self, shard_id: u16) {
        self.shard_id = shard_id;
    }

    /// Pin a verified finalized [`crate::safety_finality::SubjectiveCheckpoint`] so Glass-Break
    /// reconstitution strictly anchors `plan.last_safe_checkpoint` (H-20).
    pub fn record_safe_checkpoint(
        &mut self,
        cp: crate::safety_finality::SubjectiveCheckpoint,
    ) {
        self.anchored_checkpoints.insert(cp.height, cp);
    }

    /// Pin the verified epoch beacon scalar `gamma` for deterministic recovery seed binding (H-20).
    pub fn set_epoch_beacon_gamma(&mut self, gamma: u128) {
        self.last_epoch_beacon_gamma = gamma;
    }

    pub fn genesis_hash(&self) -> Digest32 {
        self.genesis_hash
    }

    /// Canonical empty-genesis state+supply root anchored at height 0 (C-12).
    pub fn genesis_state_root(&self) -> Digest32 {
        self.genesis_state_root
    }

    /// Canonical genesis `ActiveCore` validator set root anchored at height 0 (C-12).
    pub fn genesis_validator_set_root(&self) -> Digest32 {
        self.genesis_validator_set_root
    }

    pub fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    /// Applied Glass-Break recovery boundaries `(checkpoint_height, recovery_epoch)` (CRIT-16).
    pub fn recovery_boundaries(&self) -> &[(u64, u64)] {
        &self.recovery_boundaries
    }

    pub fn record(&self, validator_id: ValidatorId) -> Option<&ValidatorRecord> {
        self.records.get(&validator_id)
    }

    /// Active Core consensus validator IDs (sorted).
    pub fn active_core_ids(&self) -> Vec<ValidatorId> {
        self.records
            .iter()
            .filter(|(_, r)| matches!(r.lifecycle, ValidatorLifecycle::ActiveCore { .. }))
            .map(|(&id, _)| id)
            .collect()
    }

    /// Active Core consensus set as a `BTreeSet` for `FinalityGuard`.
    pub fn active_core_set(&self) -> BTreeSet<ValidatorId> {
        self.active_core_ids().into_iter().collect()
    }

    /// Deterministic 256-bit commitment over all active Core validators' identities & OTS roots.
    pub fn validator_set_root(&self) -> Digest32 {
        let mut raw = Vec::new();
        for (&id, rec) in &self.records {
            if matches!(rec.lifecycle, ValidatorLifecycle::ActiveCore { .. }) {
                raw.extend_from_slice(&id.to_le_bytes());
                raw.extend_from_slice(&rec.identity.node_id);
                raw.extend_from_slice(&rec.identity.ots_merkle_root);
            }
        }
        domain_digest_256(b"VRNM_VALSET_ROOT_V1", &[&self.current_epoch.to_le_bytes(), &raw])
    }

    /// Permissionlessly bond a new candidate validator into `OuterPoolProbation`.
    ///
    /// Enforces `tx.epoch == self.current_epoch`, non-zero unique `node_id` and `ots_merkle_root`,
    /// demand-scaled bond sufficiency, cryptographic signature verification, and registers the
    /// validator in `TokenomicsEngine` under `ValidatorStatus::Probation` (0 voting power & 0
    /// rewards until promoted to `ActiveCore`, H-23).
    pub fn submit_bond_tx(
        &mut self,
        tx: &BondValidatorTx,
        verifier: &dyn ConsensusAuthVerifier,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<(), RegistryError> {
        let vid = tx.identity.validator_id;
        // M-23: Reject validator_id == 0 (invalid Shamir evaluation coordinate in dynamic_quorum).
        if vid == 0 {
            return Err(RegistryError::InvalidLifecycleTransition(
                "validator_id == 0 is forbidden (invalid Shamir evaluation coordinate)".into(),
            ));
        }
        if self.records.contains_key(&vid) {
            return Err(RegistryError::ValidatorAlreadyRegistered(vid));
        }
        if tx.chain_id != self.chain_id {
            return Err(RegistryError::InvalidSignature(format!(
                "BondValidatorTx chain_id '{}' does not match registry chain_id '{}'",
                tx.chain_id, self.chain_id
            )));
        }
        if tx.epoch != self.current_epoch {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "BondValidatorTx epoch {} does not match current_epoch {}",
                tx.epoch, self.current_epoch
            )));
        }
        if tx.identity.node_id == [0u8; 32] || tx.identity.ots_merkle_root == [0u8; 32] {
            return Err(RegistryError::InvalidSignature(
                "BondValidatorTx requires non-zero node_id and ots_merkle_root".into(),
            ));
        }
        if self.records.values().any(|r| {
            r.identity.node_id == tx.identity.node_id
                || r.identity.ots_merkle_root == tx.identity.ots_merkle_root
        }) {
            return Err(RegistryError::InvalidLifecycleTransition(
                "duplicate node_id or ots_merkle_root already registered".into(),
            ));
        }
        let queued_candidates = self
            .records
            .values()
            .filter(|r| matches!(r.lifecycle, ValidatorLifecycle::OuterPoolProbation { .. }))
            .count();
        // H-24: Clamp active Core seat count to MIN_BFT_COMMITTEE_SIZE (4) so slashing below
        // 4 seats never deadlocks new recovery bonding!
        let min_scaled_bond = self
            .bond_policy
            .demand_scaled_bond(
                tokenomics.circulating_supply(),
                self.active_core_ids()
                    .len()
                    .max(crate::dynamic_quorum::MIN_BFT_COMMITTEE_SIZE),
                queued_candidates,
            )
            .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
        if tx.bond_amount < min_scaled_bond {
            return Err(RegistryError::TokenomicsError(format!(
                "bond_amount {} below demand-scaled minimum {min_scaled_bond}",
                tx.bond_amount
            )));
        }
        if tx.sig.validator_id != vid {
            return Err(RegistryError::InvalidSignature(
                "BondValidatorTx signature validator_id mismatch".into(),
            ));
        }
        // M-04: Verify `tx.identity.ots_merkle_root` matches the verifier's registered key root
        // so candidates can never spoof `validator_set_root()` or bypass key-reuse deduplication.
        if let Some(expected_key_root) = verifier.validator_key_root(vid)
            && !crate::keccak::ct_eq_32(&tx.identity.ots_merkle_root, &expected_key_root)
        {
            return Err(RegistryError::InvalidSignature(format!(
                "M-04: BondValidatorTx ots_merkle_root mismatches registered verifier key root for validator {vid}"
            )));
        }
        let msg = tx.sign_bytes();
        // R12 H-03: Globally broadcast BondValidatorTx uses non-repudiable public WOTS+
        // verification so Hybrid-Dual mode never deadlocks permissionless onboarding!
        if !verifier.verify_validator_vote_non_repudiable(vid, &msg, &tx.sig) {
            return Err(RegistryError::InvalidSignature(format!(
                "BondValidatorTx failed signature check for validator {vid}"
            )));
        }

        // H-23 / H-27: Register in TokenomicsEngine with Probation status (0 voting power & 0
        // rewards until promoted to ActiveCore!) and exact probation_end_epoch matching policy.
        tokenomics
            .register_validator_probation_at_epoch(
                vid,
                tx.bond_amount,
                self.current_epoch,
                self.bond_policy.outer_pool_probation_epochs,
            )
            .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;

        self.records.insert(
            vid,
            ValidatorRecord {
                identity: tx.identity.clone(),
                lifecycle: ValidatorLifecycle::OuterPoolProbation {
                    joined_epoch: self.current_epoch,
                },
                bond_locked: tx.bond_amount,
                verified_pop_epochs: 0,
                last_pop_epoch: None,
                slashing_count: 0,
            },
        );
        Ok(())
    }

    /// Record a cryptographically authenticated Proof-of-Pad epoch pass for `validator_id`,
    /// strictly enforcing `epoch == self.current_epoch` (preventing `u64::MAX` griefing, M-25)
    /// and rejecting [`PopTransportProvenance::SimulatedDevnet`] on mainnet.
    pub fn record_verified_pop(
        &mut self,
        validator_id: ValidatorId,
        epoch: u64,
        provenance: PopTransportProvenance,
    ) -> Result<(), RegistryError> {
        if epoch != self.current_epoch {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "PoP credit epoch {epoch} does not match current_epoch {}",
                self.current_epoch
            )));
        }
        provenance
            .verify_mainnet_provenance(self.allow_simulated_pop)
            .map_err(|_| RegistryError::SimulatedPopForbidden)?;
        let rec = self
            .records
            .get_mut(&validator_id)
            .ok_or(RegistryError::ValidatorNotFound(validator_id))?;
        // R15-LOW-01: Restrict PoP credit strictly to ActiveCore and OuterPoolProbation
        // (forbidding Jailed, Unbonding, Ejected, and Exited validators from accruing PoP credit).
        if !matches!(
            rec.lifecycle,
            ValidatorLifecycle::ActiveCore { .. } | ValidatorLifecycle::OuterPoolProbation { .. }
        ) {
            return Err(RegistryError::InvalidLifecycleTransition(
                "only ActiveCore or OuterPoolProbation validators can earn PoP credit".into(),
            ));
        }
        if let Some(prev_ep) = rec.last_pop_epoch {
            if epoch <= prev_ep {
                return Err(RegistryError::InvalidLifecycleTransition(
                    "PoP epoch must be strictly monotonically increasing".into(),
                ));
            }
        }
        rec.verified_pop_epochs = rec.verified_pop_epochs.saturating_add(1);
        rec.last_pop_epoch = Some(epoch);
        Ok(())
    }

    /// Record PoP credit directly from a verified [`crate::pop_mining::PopVerificationReceipt`]
    /// (M-25), enforcing exact epoch match and non-simulated provenance on mainnet.
    pub fn record_verified_pop_receipt(
        &mut self,
        receipt: &crate::pop_mining::PopVerificationReceipt,
        provenance: PopTransportProvenance,
    ) -> Result<(), RegistryError> {
        if receipt.usable_pad_pages == 0 {
            return Err(RegistryError::InvalidLifecycleTransition(
                "PopVerificationReceipt recorded zero usable pad pages".into(),
            ));
        }
        self.record_verified_pop(receipt.validator_id, receipt.epoch, provenance)
    }

    /// Permissionlessly initiate exit from `ActiveCore` OR `OuterPoolProbation` -> `Unbonding`
    /// (slashable lockup window, H-23: prevents permanent bond lockup for probation validators!).
    pub fn submit_unbond_tx(
        &mut self,
        tx: &UnbondValidatorTx,
        verifier: &dyn ConsensusAuthVerifier,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<u64, RegistryError> {
        if tx.chain_id != self.chain_id {
            return Err(RegistryError::InvalidSignature(format!(
                "UnbondValidatorTx chain_id '{}' does not match registry chain_id '{}'",
                tx.chain_id, self.chain_id
            )));
        }
        let msg = tx.sign_bytes();
        // R12 H-03: Globally broadcast UnbondValidatorTx uses non-repudiable public WOTS+
        // verification so Hybrid-Dual mode never deadlocks permissionless unbonding!
        if !verifier.verify_validator_vote_non_repudiable(tx.validator_id, &msg, &tx.sig) {
            return Err(RegistryError::InvalidSignature(format!(
                "UnbondValidatorTx failed signature check for validator {}",
                tx.validator_id
            )));
        }
        if tx.epoch != self.current_epoch {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "UnbondValidatorTx epoch {} does not match current_epoch {}",
                tx.epoch, self.current_epoch
            )));
        }
        let is_active_core = {
            let rec = self
                .records
                .get(&tx.validator_id)
                .ok_or(RegistryError::ValidatorNotFound(tx.validator_id))?;
            match rec.lifecycle {
                ValidatorLifecycle::ActiveCore { .. } => true,
                // M-24: Allow both OuterPoolProbation and Jailed validators to initiate unbonding
                // cleanly instead of permanently locking jailed probation bonds!
                ValidatorLifecycle::OuterPoolProbation { .. }
                | ValidatorLifecycle::Jailed { .. } => false,
                _ => {
                    return Err(RegistryError::InvalidLifecycleTransition(
                        "only ActiveCore, OuterPoolProbation, or Jailed validators can unbond"
                            .into(),
                    ));
                }
            }
        };
        if is_active_core {
            let current_core = self.active_core_ids();
            if current_core.len() <= 4 {
                return Err(RegistryError::InvalidLifecycleTransition(
                    "cannot unbond when ActiveCore would drop below minimum BFT quorum (4)".into(),
                ));
            }
            // H-27: Enforce slow-churn exit cap on ActiveCore unbonding.
            let bft = compute_bft_params(current_core.len())
                .map_err(|e| RegistryError::InvalidLifecycleTransition(e.to_string()))?;
            let window_start = self
                .current_epoch
                .saturating_sub(self.bond_policy.rotation_window_epochs);
            self.recent_exits.retain(|&(ep, _)| ep >= window_start);
            let exits_in_window: usize = self.recent_exits.iter().map(|&(_, c)| c).sum();
            let max_exits = max_core_rotations_per_window(bft);
            if exits_in_window >= max_exits {
                return Err(RegistryError::InvalidLifecycleTransition(format!(
                    "ActiveCore unbond would exceed slow-churn exit cap ({exits_in_window}/{max_exits} in window)"
                )));
            }
            // H-27: Enforce post-exit 4D QuorumDiversityPolicy so an exit can never leave
            // ActiveCore in an invalid diversity state that blocks all future promotions.
            let remaining_profiles: Vec<QuorumDiversityProfile> = current_core
                .iter()
                .filter(|&&vid| vid != tx.validator_id)
                .filter_map(|id| self.records.get(id).map(|r| r.identity.diversity))
                .collect();
            let post_bft = compute_bft_params(remaining_profiles.len())
                .map_err(|e| RegistryError::InvalidLifecycleTransition(e.to_string()))?;
            self.diversity_policy
                .validate(&remaining_profiles, post_bft)
                .map_err(|e| RegistryError::DiversityViolation(e.to_string()))?;
        }
        let unlock_epoch = self
            .current_epoch
            .saturating_add(self.bond_policy.unbonding_epochs);
        tokenomics
            .initiate_unbonding(tx.validator_id, unlock_epoch)
            .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
        if is_active_core {
            self.recent_exits.push((self.current_epoch, 1));
            // C-06: Keep voluntarily unbonded ActiveCore validators in `epoch_core_committee` and
            // record them in `voluntarily_unbonded_this_epoch`. During Glass-Break reconstitution,
            // only NON-OFFENDING voluntary exits are excluded from `compromised_core`, preserving
            // honest `3k + 1 -> 3k` shrink compatibility while preventing equivocators from
            // unbonding to deadlock Glass-Break recovery!
            self.voluntarily_unbonded_this_epoch.insert(tx.validator_id);
        }
        let rec = self
            .records
            .get_mut(&tx.validator_id)
            .expect("checked above");
        rec.lifecycle = ValidatorLifecycle::Unbonding {
            exit_epoch: self.current_epoch,
            unlock_epoch,
        };
        Ok(unlock_epoch)
    }

    /// Complete unbonding once `current_epoch >= unlock_epoch` (only if never slashed/ejected!).
    pub fn finalize_unbonding(
        &mut self,
        validator_id: ValidatorId,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<u64, RegistryError> {
        let rec = self
            .records
            .get_mut(&validator_id)
            .ok_or(RegistryError::ValidatorNotFound(validator_id))?;
        let ValidatorLifecycle::Unbonding { unlock_epoch, .. } = rec.lifecycle else {
            return Err(RegistryError::InvalidLifecycleTransition(
                "validator is not in Unbonding state".into(),
            ));
        };
        if self.current_epoch < unlock_epoch {
            return Err(RegistryError::UnbondingNotReady {
                current_epoch: self.current_epoch,
                unlock_epoch,
            });
        }
        let released = tokenomics
            .finalize_unbonding(validator_id, self.current_epoch)
            .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
        rec.bond_locked = 0;
        rec.lifecycle = ValidatorLifecycle::Exited {
            completed_epoch: self.current_epoch,
        };
        Ok(released)
    }

    /// Authenticate a signed [`UnjailValidatorTx`], top up a `Jailed` validator's bond in
    /// `TokenomicsEngine`, and strictly demote it to `OuterPoolProbation` (and `Probation` in
    /// `TokenomicsEngine`) so re-entry into `ActiveCore` ALWAYS enforces `max_core_seats`, 4D
    /// diversity, slow-churn caps, and `epoch_core_committee` via epoch rotation (H-14, M-24).
    pub fn unjail_validator(
        &mut self,
        tx: &UnjailValidatorTx,
        verifier: &dyn ConsensusAuthVerifier,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<(), RegistryError> {
        if tx.chain_id != self.chain_id {
            return Err(RegistryError::InvalidSignature(
                "UnjailValidatorTx chain_id mismatch".into(),
            ));
        }
        if tx.epoch != self.current_epoch {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "UnjailValidatorTx epoch {} does not match current_epoch {}",
                tx.epoch, self.current_epoch
            )));
        }
        if tx.sig.validator_id != tx.validator_id {
            return Err(RegistryError::InvalidSignature(
                "UnjailValidatorTx signature validator_id mismatch".into(),
            ));
        }
        if !verifier.verify_validator_vote_non_repudiable(
            tx.validator_id,
            &tx.sign_bytes(),
            &tx.sig,
        ) {
            return Err(RegistryError::InvalidSignature(format!(
                "UnjailValidatorTx cryptographic signature verification failed for validator {}",
                tx.validator_id
            )));
        }
        let rec = self
            .records
            .get_mut(&tx.validator_id)
            .ok_or(RegistryError::ValidatorNotFound(tx.validator_id))?;
        if !matches!(rec.lifecycle, ValidatorLifecycle::Jailed { .. }) {
            return Err(RegistryError::InvalidLifecycleTransition(
                "validator is not in Jailed state".into(),
            ));
        }
        let mut staged_tok = tokenomics.clone();
        staged_tok
            .top_up_bond_and_reactivate(tx.validator_id, tx.top_up_amount)
            .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
        // H-14: ALWAYS demote back to Probation in TokenomicsEngine so a previously promoted
        // jailed validator NEVER jumps straight back into ActiveCore bypassing diversity/caps!
        staged_tok
            .demote_validator_to_probation(tx.validator_id)
            .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
        let vault = staged_tok
            .vault(tx.validator_id)
            .ok_or(RegistryError::ValidatorNotFound(tx.validator_id))?;
        if vault.status != crate::tokenomics::ValidatorStatus::Probation {
            return Err(RegistryError::InvalidLifecycleTransition(
                "validator did not transition to Probation in TokenomicsEngine".into(),
            ));
        }
        let new_bond = vault.bond;
        *tokenomics = staged_tok;
        rec.bond_locked = new_bond;
        // R15-LOW-01: Reset verified_pop_epochs on unjail so a jailed validator must re-earn fresh
        // probation PoP epochs before Glass-Break or ActiveCore promotion.
        rec.verified_pop_epochs = 0;
        rec.lifecycle = ValidatorLifecycle::OuterPoolProbation {
            joined_epoch: self.current_epoch,
        };
        Ok(())
    }

    /// Verify an [`EquivocationProof`] and immediately burn 100% of the offending validator's
    /// bond + permanently eject them - works during BOTH `ActiveCore` AND `Unbonding` lockup!
    pub fn apply_equivocation_proof(
        &mut self,
        proof: &EquivocationProof,
        verifier: &dyn ConsensusAuthVerifier,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<u64, RegistryError> {
        // L-04: Enforce single-shard isolation matching `reconstitute_after_glass_break`.
        if proof.header_a.shard_id != self.shard_id || proof.header_b.shard_id != self.shard_id {
            return Err(RegistryError::FraudVerificationFailed(format!(
                "equivocation proof shard_id ({}, {}) does not match registry shard_id ({})",
                proof.header_a.shard_id, proof.header_b.shard_id, self.shard_id
            )));
        }
        // CRIT-16 & R15-CRIT-04: Reject equivocation proofs whose headers straddle an applied
        // Glass-Break recovery boundary:
        // 1. Cross-epoch headers `(min_ep < rec_epoch <= max_ep)` at `height > rec_height`, OR
        // 2. Same-epoch or cross-epoch headers at `rec_height + 1` linking pre-recovery parent
        //    vs post-recovery genesis!
        let straddles_epoch_boundary = if proof.header_a.epoch != proof.header_b.epoch {
            let min_ep = proof.header_a.epoch.min(proof.header_b.epoch);
            let max_ep = proof.header_a.epoch.max(proof.header_b.epoch);
            self.recovery_boundaries.iter().any(|&(rec_height, rec_epoch)| {
                rec_height < proof.height && min_ep < rec_epoch && rec_epoch <= max_ep
            })
        } else {
            false
        };
        let straddles_link_pair = self.recovery_link_pairs.iter().any(
            |&(rec_height, pre_hash, rec_hash)| {
                rec_height.checked_add(1) == Some(proof.height)
                    && ((crate::keccak::ct_eq_32(&proof.header_a.prev_header_hash, &pre_hash)
                        && crate::keccak::ct_eq_32(&proof.header_b.prev_header_hash, &rec_hash))
                        || (crate::keccak::ct_eq_32(&proof.header_a.prev_header_hash, &rec_hash)
                            && crate::keccak::ct_eq_32(
                                &proof.header_b.prev_header_hash,
                                &pre_hash,
                            )))
            },
        );
        if straddles_epoch_boundary || straddles_link_pair {
            return Err(RegistryError::FraudVerificationFailed(format!(
                "signatures at height {} (epochs {} and {}) straddle a Glass-Break recovery boundary",
                proof.height, proof.header_a.epoch, proof.header_b.epoch
            )));
        }
        proof
            .verify(verifier)
            .map_err(|e| RegistryError::FraudVerificationFailed(e.to_string()))?;
        let vid = proof.validator_id;
        let rec = self
            .records
            .get_mut(&vid)
            .ok_or(RegistryError::ValidatorNotFound(vid))?;
        if matches!(rec.lifecycle, ValidatorLifecycle::Ejected { .. }) {
            return Ok(0);
        }
        // M-18: Handle AlreadyEjected cleanly so registry and tokenomics never desync if
        // tokenomics already ejected the validator via another fraud path!
        let slashed_amount = match tokenomics.slash_validator(vid, SlashingOffense::Equivocation) {
            Ok(slash_rcpt) => {
                rec.bond_locked = slash_rcpt.remaining_bond;
                slash_rcpt.slashed_amount
            }
            Err(crate::tokenomics::TokenomicsError::AlreadyEjected(_)) => {
                rec.bond_locked = 0;
                0
            }
            Err(e) => return Err(RegistryError::TokenomicsError(e.to_string())),
        };
        rec.slashing_count = rec.slashing_count.saturating_add(1);
        rec.lifecycle = ValidatorLifecycle::Ejected {
            slashed_epoch: self.current_epoch,
        };
        Ok(slashed_amount)
    }

    /// Deterministically advance to `next_epoch` and promote probation-complete, PoP-verified,
    /// 4D-diverse candidates from `OuterPoolProbation` into `ActiveCore`, obeying slow-churn caps
    /// and verifiable selection seeded by `(beacon_output.gamma, locked_prev_header_hash)`.
    pub fn rotate_epoch_committee(
        &mut self,
        beacon: &EpochBeaconOutput,
        locked_prev_header_hash: Digest32,
    ) -> Result<CommitteeRotationReceipt, RegistryError> {
        self.rotate_epoch_committee_internal(beacon, locked_prev_header_hash, None)
    }

    fn rotate_epoch_committee_internal(
        &mut self,
        beacon: &EpochBeaconOutput,
        locked_prev_header_hash: Digest32,
        tokenomics: Option<&TokenomicsEngine>,
    ) -> Result<CommitteeRotationReceipt, RegistryError> {
        let next_epoch = self.current_epoch.saturating_add(1);
        // M-18: Enforce exact beacon.epoch binding before advancing current_epoch!
        if beacon.epoch != next_epoch {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "rotate_epoch_committee beacon.epoch {} does not match next_epoch {next_epoch}",
                beacon.epoch
            )));
        }
        self.current_epoch = next_epoch;
        self.last_epoch_beacon_gamma = beacon.gamma;
        let epoch = self.current_epoch;

        // H-27 & M-24: Synchronize BOTH OuterPoolProbation AND ActiveCore validators with
        // TokenomicsEngine BEFORE candidate selection so any validator slashed/ejected/jailed
        // in TokenomicsEngine is cleanly synced in ValidatorRegistry!
        if let Some(tok) = tokenomics {
            for (&vid, rec) in self.records.iter_mut() {
                if matches!(
                    rec.lifecycle,
                    ValidatorLifecycle::OuterPoolProbation { .. }
                        | ValidatorLifecycle::ActiveCore { .. }
                ) && let Some(v) = tok.vault(vid)
                {
                    match v.status {
                        crate::tokenomics::ValidatorStatus::Ejected => {
                            rec.bond_locked = 0;
                            rec.slashing_count = rec.slashing_count.saturating_add(1);
                            rec.lifecycle = ValidatorLifecycle::Ejected {
                                slashed_epoch: epoch,
                            };
                        }
                        crate::tokenomics::ValidatorStatus::Jailed => {
                            rec.bond_locked = v.bond;
                            rec.lifecycle = ValidatorLifecycle::Jailed {
                                slashed_epoch: epoch,
                            };
                        }
                        crate::tokenomics::ValidatorStatus::Offline => {
                            // H-05: Synchronize `ExtendedDowntime`-slashed / offline validators
                            // consistently with `reconstitute_after_glass_break` so they neither
                            // hold zombie ActiveCore/OuterPoolProbation seats nor lose the ability
                            // to top up and recover via `unjail_validator()`.
                            rec.bond_locked = v.bond;
                            rec.lifecycle = if let Some(unlock_epoch) = v.unbonding_unlock_epoch {
                                ValidatorLifecycle::Unbonding {
                                    exit_epoch: epoch,
                                    unlock_epoch,
                                }
                            } else {
                                ValidatorLifecycle::Jailed {
                                    slashed_epoch: epoch,
                                }
                            };
                        }
                        _ => {}
                    }
                }
            }
        }

        // Mix threshold beacon gamma with finality-locked header hash so even a biased beacon
        // cannot grind committee selection without rewriting locked finality history!
        let selection_seed = domain_digest_256(
            b"VRNM_COMMITTEE_SELECT_V1",
            &[
                &epoch.to_le_bytes(),
                &beacon.gamma.to_le_bytes(),
                &locked_prev_header_hash,
            ],
        );

        let current_core = self.active_core_ids();
        let bft = compute_bft_params(current_core.len().max(4))
            .map_err(|e| RegistryError::InvalidLifecycleTransition(e.to_string()))?;
        let window_start = epoch.saturating_sub(self.bond_policy.rotation_window_epochs);
        self.recent_rotations.retain(|&(ep, _)| ep >= window_start);
        let used_in_window: usize = self.recent_rotations.iter().map(|&(_, c)| c).sum();
        let max_rotations = max_core_rotations_per_window(bft);
        let remaining_churn = max_rotations.saturating_sub(used_in_window);
        let free_seats = self.max_core_seats.saturating_sub(current_core.len());
        let max_promote = remaining_churn.min(free_seats);

        // Gather eligible OuterPoolProbation candidates who finished probation + >=1 verified PoP
        // AND hold a valid, non-slashed Probation/Active vault in TokenomicsEngine when provided.
        let mut eligible: Vec<ValidatorId> = self
            .records
            .iter()
            .filter_map(|(&id, rec)| match rec.lifecycle {
                ValidatorLifecycle::OuterPoolProbation { joined_epoch }
                    if self.bond_policy.is_probation_complete(joined_epoch, epoch)
                        && rec.verified_pop_epochs >= 1 =>
                {
                    let tok_ok = match tokenomics {
                        Some(tok) => tok.vault(id).is_some_and(|v| {
                            v.bond >= v.required_bond
                                && v.bond == v.required_bond
                                && matches!(
                                    v.status,
                                    crate::tokenomics::ValidatorStatus::Probation
                                        | crate::tokenomics::ValidatorStatus::Active
                                )
                                // M-08: Verify `probation_end_epoch` matches `TokenomicsEngine` so
                                // misaligned epoch clocks can NEVER stall committee rotation!
                                && (v.promoted_to_core
                                    || epoch.max(tok.current_epoch()) >= v.probation_end_epoch)
                        }),
                        None => true,
                    };
                    if tok_ok { Some(id) } else { None }
                }
                _ => None,
            })
            .collect();

        // Deterministic priority ordering derived from `selection_seed`.
        eligible.sort_by_key(|&vid| {
            domain_digest_256(
                b"VRNM_CANDIDATE_RANK_V1",
                &[&selection_seed, &vid.to_le_bytes()],
            )
        });

        let mut promoted = Vec::new();
        let mut candidate_profiles: Vec<QuorumDiversityProfile> = current_core
            .iter()
            .filter_map(|id| self.records.get(id).map(|r| r.identity.diversity))
            .collect();

        // H-26: If slashing dropped ActiveCore below the minimum BFT size of 4 (e.g. < 3 seats),
        // single-candidate testing hits `compute_bft_params(<= 3) -> Err` and deadlocks forever.
        // Recover by atomically searching for the first diverse batch that restores size 4 before
        // resuming normal per-seat promotions.
        if candidate_profiles.len() < 4 && self.max_core_seats >= 4 {
            let needed = 4 - candidate_profiles.len();
            if eligible.len() >= needed {
                fn find_diverse_floor_batch(
                    eligible: &[ValidatorId],
                    start_idx: usize,
                    needed: usize,
                    base_profiles: &[QuorumDiversityProfile],
                    picked: &mut Vec<ValidatorId>,
                    picked_profiles: &mut Vec<QuorumDiversityProfile>,
                    records: &BTreeMap<ValidatorId, ValidatorRecord>,
                    policy: &QuorumDiversityPolicy,
                    bft4: crate::dynamic_quorum::BftParams,
                ) -> bool {
                    if picked.len() == needed {
                        let mut combined =
                            Vec::with_capacity(base_profiles.len() + picked_profiles.len());
                        combined.extend_from_slice(base_profiles);
                        combined.extend_from_slice(picked_profiles);
                        return policy.validate(&combined, bft4).is_ok();
                    }
                    let remaining_slots = needed - picked.len();
                    if eligible.len().saturating_sub(start_idx) < remaining_slots {
                        return false;
                    }
                    let search_end = eligible.len().min(start_idx + 32);
                    for i in start_idx..search_end {
                        let vid = eligible[i];
                        picked.push(vid);
                        picked_profiles.push(records[&vid].identity.diversity);
                        if find_diverse_floor_batch(
                            eligible,
                            i + 1,
                            needed,
                            base_profiles,
                            picked,
                            picked_profiles,
                            records,
                            policy,
                            bft4,
                        ) {
                            return true;
                        }
                        picked.pop();
                        picked_profiles.pop();
                    }
                    false
                }

                if let Ok(bft4) = compute_bft_params(4) {
                    let mut batch_ids = Vec::with_capacity(needed);
                    let mut batch_profiles = Vec::with_capacity(needed);
                    if find_diverse_floor_batch(
                        &eligible,
                        0,
                        needed,
                        &candidate_profiles,
                        &mut batch_ids,
                        &mut batch_profiles,
                        &self.records,
                        &self.diversity_policy,
                        bft4,
                    ) {
                        candidate_profiles.extend(batch_profiles);
                        for vid in batch_ids {
                            if let Some(rec) = self.records.get_mut(&vid) {
                                rec.lifecycle = ValidatorLifecycle::ActiveCore {
                                    admitted_epoch: epoch,
                                };
                            }
                            promoted.push(vid);
                        }
                    }
                }
            }
        }

        for vid in eligible {
            if promoted.len() >= max_promote {
                break;
            }
            if promoted.contains(&vid) {
                continue;
            }
            let div = self.records[&vid].identity.diversity;
            let mut trial_profiles = candidate_profiles.clone();
            trial_profiles.push(div);
            if let Ok(trial_bft) = compute_bft_params(trial_profiles.len())
                && self
                    .diversity_policy
                    .validate(&trial_profiles, trial_bft)
                    .is_ok()
            {
                candidate_profiles = trial_profiles;
                if let Some(rec) = self.records.get_mut(&vid) {
                    rec.lifecycle = ValidatorLifecycle::ActiveCore {
                        admitted_epoch: epoch,
                    };
                }
                promoted.push(vid);
            }
        }

        if !promoted.is_empty() {
            self.recent_rotations.push((epoch, promoted.len()));
        }

        let active_core = self.active_core_ids();
        self.epoch_core_committee = active_core.iter().copied().collect();
        self.voluntarily_unbonded_this_epoch.clear();
        let validator_set_root = self.validator_set_root();
        Ok(CommitteeRotationReceipt {
            epoch,
            selection_seed,
            promoted_to_core: promoted,
            active_core,
            validator_set_root,
        })
    }

    /// Deterministically advance to `next_epoch`, promote eligible `OuterPoolProbation` candidates
    /// into `ActiveCore`, AND synchronize their `Active` status in `tokenomics` atomically (H-23, H-27, M-18).
    pub fn rotate_epoch_committee_with_tokenomics(
        &mut self,
        beacon: &EpochBeaconOutput,
        locked_prev_header_hash: Digest32,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<CommitteeRotationReceipt, RegistryError> {
        // H-27, M-18 & M-08: Stage BOTH `ValidatorRegistry` and `TokenomicsEngine` mutations on
        // clones BEFORE committing so any error leaves BOTH engines 100% unchanged (zero partial
        // TokenomicsEngine desynchronization)!
        let mut staged = self.clone();
        let mut staged_tok = tokenomics.clone();
        let receipt = staged.rotate_epoch_committee_internal(
            beacon,
            locked_prev_header_hash,
            Some(&staged_tok),
        )?;
        for &vid in &receipt.promoted_to_core {
            staged_tok
                .promote_validator_from_probation_at_epoch(vid, receipt.epoch)
                .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
        }
        *tokenomics = staged_tok;
        *self = staged;
        Ok(receipt)
    }

    /// Construct a [`crate::glass_break::GlassBreakCoordinator`] pre-aligned with this registry's
    /// shard, epoch, active committee, beacon gamma, diversity policy, and
    /// `outer_pool_probation_epochs` PoP threshold (H-04).
    pub fn new_glass_break_coordinator(
        &self,
        last_safe_checkpoint: crate::safety_finality::SubjectiveCheckpoint,
    ) -> Result<crate::glass_break::GlassBreakCoordinator, crate::glass_break::GlassBreakError> {
        let mut coord = crate::glass_break::GlassBreakCoordinator::new_with_bond_policy(
            self.shard_id,
            self.current_epoch,
            self.active_core_ids(),
            last_safe_checkpoint,
            self.diversity_policy,
            &self.bond_policy,
        )?;
        coord.set_epoch_beacon_gamma(self.last_epoch_beacon_gamma);
        Ok(coord)
    }

    /// Build the canonical [`crate::glass_break::RecoveryCandidate`] slice matching this
    /// registry's active-bond and lifecycle rules for `GlassBreakCoordinator::propose_reconstitution` (H-04).
    pub fn recovery_candidates(
        &self,
        tokenomics: &TokenomicsEngine,
    ) -> Vec<crate::glass_break::RecoveryCandidate> {
        let required_bond = tokenomics.config().required_bond;
        let has_valid_bond = |vid: ValidatorId, rec: &ValidatorRecord| -> bool {
            rec.bond_locked >= required_bond
                && tokenomics.vault(vid).is_some_and(|v| {
                    v.bond >= required_bond
                        && v.bond == v.required_bond
                        && matches!(
                            v.status,
                            crate::tokenomics::ValidatorStatus::Active
                                | crate::tokenomics::ValidatorStatus::Probation
                        )
                })
        };
        self.records
            .iter()
            .filter_map(|(&vid, rec)| {
                if !has_valid_bond(vid, rec) {
                    return None;
                }
                match rec.lifecycle {
                    ValidatorLifecycle::ActiveCore { .. } => {
                        Some(crate::glass_break::RecoveryCandidate {
                            validator_id: vid,
                            was_honest_core_survivor: true,
                            verified_pop_epochs: rec.verified_pop_epochs,
                            diversity: rec.identity.diversity,
                        })
                    }
                    ValidatorLifecycle::OuterPoolProbation { .. } => {
                        Some(crate::glass_break::RecoveryCandidate {
                            validator_id: vid,
                            was_honest_core_survivor: false,
                            verified_pop_epochs: rec.verified_pop_epochs,
                            diversity: rec.identity.diversity,
                        })
                    }
                    _ => None,
                }
            })
            .collect()
    }

    /// Execute deterministic Glass-Break Honest-Minority committee reconstitution (C-06, H-23, H-26):
    /// 1. Cryptographically verifies EVERY supplied [`crate::glass_break::UniversalFraudCert`]
    ///    against `(verifier, fraud_ctx)`, proving strictly `> f` active Core offenders,
    /// 2. Verifies `plan.slashed_offenders` matches the exact proven offender set AND
    ///    `plan.fraud_bundle_root` matches `compute_fraud_bundle_root(&verified_offense_keys)`,
    /// 3. Enforces `plan.recovery_epoch == self.current_epoch + 1` and `4 <= target_set.len() <= max_core_seats`,
    /// 4. Verifies `>= 2f_new + 1` quorum signatures on `recovery_header` matching `plan`,
    /// 5. Requires `verified_pop_epochs >= outer_pool_probation_epochs.max(1)` for promoted Outer
    ///    Pool members, full demand-scaled bonds, and 4D `diversity_policy` compliance atomically
    ///    BEFORE mutating any state!
    #[allow(clippy::too_many_arguments)]
    pub fn reconstitute_after_glass_break(
        &mut self,
        plan: &crate::glass_break::RecoveryCommitteePlan,
        recovery_header: &crate::glass_break::RecoveryGenesisHeader,
        fraud_certs: &[crate::glass_break::UniversalFraudCert],
        fraud_ctx: &crate::glass_break::UniversalFraudVerifyContext<'_>,
        verifier: &dyn ConsensusAuthVerifier,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<Vec<ValidatorId>, RegistryError> {
        let recovery_epoch = plan.recovery_epoch;
        // R15-CRIT-04 & R16-HIGH-03: Bound every fraud cert epoch to `<= current_epoch + 1` and
        // `< u64::MAX`, then require `recovery_epoch` strictly greater than BOTH `current_epoch`
        // AND `max_cert_epoch` while capped at `current_epoch + 2` to block epoch-skip inflation.
        let max_allowed_cert_epoch = self.current_epoch.checked_add(1).ok_or_else(|| {
            RegistryError::InvalidLifecycleTransition("current_epoch overflow".into())
        })?;
        for cert in fraud_certs {
            if cert.epoch > max_allowed_cert_epoch || cert.epoch == u64::MAX {
                return Err(RegistryError::InvalidSignature(format!(
                    "R16-HIGH-03: fraud cert epoch {} exceeds allowed bound <= {}",
                    cert.epoch, max_allowed_cert_epoch
                )));
            }
        }
        let max_cert_epoch = fraud_certs
            .iter()
            .map(|c| c.epoch)
            .max()
            .unwrap_or(self.current_epoch);
        let base_epoch = self.current_epoch.max(max_cert_epoch);
        let min_recovery_epoch = base_epoch.checked_add(1).ok_or_else(|| {
            RegistryError::InvalidLifecycleTransition("current_epoch overflow".into())
        })?;
        let max_recovery_epoch = self.current_epoch.saturating_add(2);
        if recovery_epoch < min_recovery_epoch || recovery_epoch > max_recovery_epoch {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "Glass-Break recovery_epoch {recovery_epoch} must be in {min_recovery_epoch}..={max_recovery_epoch}"
            )));
        }
        if plan.compromised_epoch != self.current_epoch {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "Glass-Break compromised_epoch {} must equal current_epoch ({})",
                plan.compromised_epoch, self.current_epoch
            )));
        }
        let offender_set: std::collections::BTreeSet<ValidatorId> =
            plan.slashed_offenders.iter().copied().collect();
        let target_set: std::collections::BTreeSet<ValidatorId> =
            plan.reconstituted_committee.iter().copied().collect();
        if target_set.len() != plan.reconstituted_committee.len()
            || target_set.len() < 4
            || target_set.len() > self.max_core_seats
        {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "reconstituted committee must have 4..={} distinct validators (got {})",
                self.max_core_seats,
                target_set.len()
            )));
        }

        // C-06, H-16, H-19 & H-20: Enforce shard_id binding, verify underlying UniversalFraudCerts
        // on THIS shard proving > f compromised-epoch ActiveCore offenders, anchor
        // `plan.last_safe_checkpoint`, and match BOTH `plan.slashed_offenders` AND subset-invariant
        // `plan.fraud_bundle_root`!
        if plan.shard_id != self.shard_id {
            return Err(RegistryError::InvalidSignature(format!(
                "plan.shard_id ({}) does not match registry shard_id ({})",
                plan.shard_id, self.shard_id
            )));
        }
        if fraud_certs.is_empty() {
            return Err(RegistryError::InvalidSignature(
                "Glass-Break reconstitution requires verified UniversalFraudCerts".into(),
            ));
        }
        // C-12 & H-20: Strictly anchor `plan.last_safe_checkpoint` against ONLY locally recorded
        // safe checkpoints (NEVER caller-supplied `fraud_ctx.known_parent_headers`!):
        // - Once any checkpoint is anchored, strictly require `cp == latest` (`last_key_value()`),
        //   forbidding historical checkpoint rollback or height-0 resets.
        // - Only when `anchored_checkpoints` is empty, permit height-0 genesis strictly binding
        //   `header_hash`, `state_root`, AND `validator_set_root` to canonical genesis roots!
        let cp = &plan.last_safe_checkpoint;
        let checkpoint_anchored = if let Some((_, latest_cp)) = self.anchored_checkpoints.last_key_value() {
            latest_cp == cp
        } else {
            cp.height == 0
                && crate::keccak::ct_eq_32(&cp.header_hash, &self.genesis_hash)
                && crate::keccak::ct_eq_32(&cp.state_root, &self.genesis_state_root)
                && crate::keccak::ct_eq_32(&cp.validator_set_root, &self.genesis_validator_set_root)
        };
        if !checkpoint_anchored {
            return Err(RegistryError::InvalidSignature(
                "C-12/H-20: plan.last_safe_checkpoint is not anchored to latest verified checkpoint or canonical genesis"
                    .into(),
            ));
        }

        // H-19, C-06 & H-08: Precompute the epoch's compromised core universe BEFORE ingesting
        // `fraud_certs` so already-ejected historical validators, zero-bond `Exited` validators,
        // and non-core outsiders are rejected before they can pollute `proven_offenders` or
        // enable `2^k` `recovery_seed` grinding!
        let active_core = self.active_core_set();
        let epoch_core_universe: BTreeSet<ValidatorId> = self
            .epoch_core_committee
            .union(&active_core)
            .copied()
            .collect();

        let mut proven_offenders = BTreeSet::new();
        let mut verified_cert_keys = BTreeSet::new();
        for cert in fraud_certs {
            // H-20: Reject cross-shard fraud cert replay!
            if cert.shard_id != plan.shard_id {
                return Err(RegistryError::InvalidSignature(format!(
                    "H-20: fraud cert shard_id ({}) mismatches plan.shard_id ({})",
                    cert.shard_id, plan.shard_id
                )));
            }
            let is_consensus_fraud = matches!(
                cert.kind,
                crate::glass_break::UniversalFraudKind::Equivocation
                    | crate::glass_break::UniversalFraudKind::StateFraud
                    | crate::glass_break::UniversalFraudKind::SpdzBlame
                    | crate::glass_break::UniversalFraudKind::ShardDeltaFraud
            );
            if !is_consensus_fraud {
                return Err(RegistryError::InvalidSignature(
                    "non-consensus fraud cert cannot authorize Glass-Break reconstitution".into(),
                ));
            }
            // H-08: Reject any cert referencing non-core outsiders, Exited validators, or
            // validators already ejected in a strictly earlier epoch (preventing 2^k seed grinding).
            for &vid in &cert.offenders {
                if !epoch_core_universe.contains(&vid) {
                    return Err(RegistryError::InvalidSignature(format!(
                        "H-08: fraud cert offender {vid} is not in epoch compromised core committee"
                    )));
                }
                match self.records.get(&vid).map(|r| r.lifecycle) {
                    Some(ValidatorLifecycle::Exited { .. }) | None => {
                        return Err(RegistryError::InvalidSignature(format!(
                            "H-08: fraud cert offender {vid} is exited or unregistered"
                        )));
                    }
                    Some(ValidatorLifecycle::Ejected { slashed_epoch })
                        if slashed_epoch < self.current_epoch =>
                    {
                        return Err(RegistryError::InvalidSignature(format!(
                            "H-08: fraud cert offender {vid} was already ejected in prior epoch {slashed_epoch}"
                        )));
                    }
                    _ => {}
                }
            }
            // R16-HIGH-04: Check `self.recovery_link_pairs` on decoded EQP2/EQPF equivocation
            // certs identically to `apply_equivocation_proof`, preventing same-epoch pre-recovery
            // vs post-recovery parent-link equivocation certs from falsely slashing honest survivors!
            if cert.kind == crate::glass_break::UniversalFraudKind::Equivocation
                && (cert.evidence_bytes.starts_with(b"EQP2")
                    || cert.evidence_bytes.starts_with(b"EQPF"))
            {
                let eq = crate::safety_finality::EquivocationProof::from_compact_bytes(
                    &cert.evidence_bytes,
                )
                .ok_or_else(|| {
                    RegistryError::InvalidSignature(
                        "malformed EQP2/EQPF equivocation evidence".into(),
                    )
                })?;
                let straddles_link_pair = self.recovery_link_pairs.iter().any(
                    |&(rec_height, pre_hash, rec_hash)| {
                        rec_height.checked_add(1) == Some(eq.height)
                            && ((crate::keccak::ct_eq_32(&eq.header_a.prev_header_hash, &pre_hash)
                                && crate::keccak::ct_eq_32(
                                    &eq.header_b.prev_header_hash,
                                    &rec_hash,
                                ))
                                || (crate::keccak::ct_eq_32(
                                    &eq.header_a.prev_header_hash,
                                    &rec_hash,
                                ) && crate::keccak::ct_eq_32(
                                    &eq.header_b.prev_header_hash,
                                    &pre_hash,
                                )))
                    },
                );
                if straddles_link_pair {
                    return Err(RegistryError::InvalidSignature(format!(
                        "R16-HIGH-04: equivocation at height {} straddles a Glass-Break recovery link pair",
                        eq.height
                    )));
                }
            }
            let effective_ctx = crate::glass_break::UniversalFraudVerifyContext {
                genesis_hash: fraud_ctx.genesis_hash.or(Some(self.genesis_hash)),
                recovery_boundaries: fraud_ctx
                    .recovery_boundaries
                    .or(Some(&self.recovery_boundaries)),
                ..*fraud_ctx
            };
            cert.verify_with_context(verifier, &effective_ctx)
                .map_err(|e| RegistryError::InvalidSignature(e.to_string()))?;
            for &vid in &cert.offenders {
                proven_offenders.insert(vid);
            }
            // H-16: Canonicalize fraud_bundle_root per `(offender_vid, offense)`!
            for k in cert.canonical_offender_offense_keys() {
                verified_cert_keys.insert(k);
            }
        }
        if proven_offenders.is_empty() || proven_offenders != offender_set {
            return Err(RegistryError::InvalidSignature(
                "plan.slashed_offenders does not match cryptographically verified fraud cert offenders"
                    .into(),
            ));
        }
        // H-19 & C-06: Evaluate compromised ActiveCore offenders against `epoch_core_universe`
        // excluding ONLY *non-offending* voluntary exits (`voluntarily_unbonded_this_epoch \ proven_offenders`).
        // This preserves honest `3k + 1 -> 3k` shrink compatibility while ensuring Byzantine
        // equivocators who voluntarily unbond in the same epoch remain counted and cannot deadlock
        // Glass-Break reconstitution!
        let compromised_core: BTreeSet<ValidatorId> = epoch_core_universe
            .iter()
            .copied()
            .filter(|vid| {
                !self.voluntarily_unbonded_this_epoch.contains(vid)
                    || proven_offenders.contains(vid)
            })
            .collect();
        let active_core_offenders = proven_offenders
            .iter()
            .filter(|vid| compromised_core.contains(vid))
            .count();
        let core_max_faults = compromised_core.len().saturating_sub(1) / 3;
        if active_core_offenders <= core_max_faults {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "verified active Core offenders ({active_core_offenders}) do not exceed BFT fault bound f={core_max_faults}"
            )));
        }
        // R12 H-02: Harmonize with `GlassBreakCoordinator::activate_recovery` and
        // `FinalityGuard::apply_glass_break_recovery`: require verified `fraud_certs` covering
        // `offender_set` (`proven_offenders == offender_set` above) and non-zero
        // `fraud_bundle_root` so partitions proving identical `slashed_offenders` via different
        // cert subsets converge cleanly without split-brain deadlock!
        let expected_fbr = crate::glass_break::compute_fraud_bundle_root(&verified_cert_keys);
        if expected_fbr == [0u8; 32] || plan.fraud_bundle_root == [0u8; 32] {
            return Err(RegistryError::InvalidSignature(
                "plan.fraud_bundle_root must be non-zero and backed by verified UniversalFraudCerts"
                    .into(),
            ));
        }

        // CRIT-09, H-13, H-20 & C-12: Verify deterministic, ungrindable `VRNM_GLASS_BREAK_V3`
        // recovery_seed anchored strictly to immutable pre-freeze state + epoch beacon + sorted
        // unique offenders (omitting attacker-malleable `expected_fbr`!).
        let sorted_offenders: Vec<ValidatorId> = proven_offenders.iter().copied().collect();
        let mut off_raw = Vec::with_capacity(sorted_offenders.len() * 8);
        for &vid in &sorted_offenders {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let expected_recovery_seed = crate::safety_finality::domain_digest_256(
            b"VRNM_GLASS_BREAK_V3",
            &[
                &plan.shard_id.to_le_bytes()[..],
                &plan.compromised_epoch.to_le_bytes()[..],
                &self.last_epoch_beacon_gamma.to_le_bytes()[..],
                &plan.last_safe_checkpoint.height.to_le_bytes()[..],
                &plan.last_safe_checkpoint.header_hash[..],
                &plan.last_safe_checkpoint.state_root[..],
                &off_raw[..],
            ],
        );
        if !crate::keccak::ct_eq_32(&expected_recovery_seed, &plan.recovery_seed) {
            return Err(RegistryError::InvalidSignature(
                "plan.recovery_seed does not match deterministic VRNM_GLASS_BREAK_V3 derivation"
                    .into(),
            ));
        }

        // CRIT-09: Identify all surviving honest bonded ActiveCore validators.
        // Outer Pool Sybils can NEVER evict surviving honest ActiveCore validators!
        let required_bond = tokenomics.config().required_bond;
        let has_valid_bond = |vid: ValidatorId, rec: &ValidatorRecord| -> bool {
            rec.bond_locked >= required_bond
                && tokenomics.vault(vid).is_some_and(|v| {
                    v.bond >= required_bond
                        && v.bond == v.required_bond
                        && matches!(
                            v.status,
                            crate::tokenomics::ValidatorStatus::Active
                                | crate::tokenomics::ValidatorStatus::Probation
                        )
                })
        };
        let surviving_honest_core: BTreeSet<ValidatorId> = active_core
            .iter()
            .copied()
            .filter(|vid| {
                !offender_set.contains(vid)
                    && self
                        .records
                        .get(vid)
                        .is_some_and(|rec| has_valid_bond(*vid, rec))
            })
            .collect();

        // C-06, H-20, H-23, H-26, CRIT-09 & H-03: Pre-validate EVERY member of
        // `plan.reconstituted_committee`, probation eligibility (`outer_pool_probation_epochs`),
        // full demand-scaled bonds, and 4D diversity, then derive the canonical maximal diverse
        // committee BEFORE checking survivor retention and survivor endorsement quorum!
        let min_recovery_pop_epochs = self.bond_policy.outer_pool_probation_epochs.max(1);
        let mut target_profiles = Vec::with_capacity(plan.reconstituted_committee.len());
        for &vid in &plan.reconstituted_committee {
            if offender_set.contains(&vid) {
                return Err(RegistryError::InvalidLifecycleTransition(format!(
                    "slashed offender {vid} cannot appear in reconstituted_committee"
                )));
            }
            let Some(rec) = self.records.get(&vid) else {
                return Err(RegistryError::ValidatorNotFound(vid));
            };
            match rec.lifecycle {
                ValidatorLifecycle::ActiveCore { .. } => {}
                ValidatorLifecycle::OuterPoolProbation { .. } => {
                    if rec.verified_pop_epochs < min_recovery_pop_epochs {
                        return Err(RegistryError::InvalidLifecycleTransition(format!(
                            "reconstituted Outer Pool validator {vid} requires >= {min_recovery_pop_epochs} verified PoP epochs"
                        )));
                    }
                }
                _ => {
                    return Err(RegistryError::InvalidLifecycleTransition(format!(
                        "reconstituted validator {vid} has ineligible lifecycle {:?}",
                        rec.lifecycle
                    )));
                }
            }
            if !has_valid_bond(vid, rec) {
                return Err(RegistryError::TokenomicsError(format!(
                    "reconstituted validator {vid} lacks full demand-scaled bond in TokenomicsEngine"
                )));
            }
            target_profiles.push(rec.identity.diversity);
        }
        let target_bft = compute_bft_params(target_profiles.len())
            .map_err(|e| RegistryError::InvalidLifecycleTransition(e.to_string()))?;
        self.diversity_policy
            .validate(&target_profiles, target_bft)
            .map_err(|e| RegistryError::DiversityViolation(e.to_string()))?;

        let mut eligible: Vec<(ValidatorId, bool, QuorumDiversityProfile)> = self
            .records
            .iter()
            .filter_map(|(&vid, rec)| {
                if offender_set.contains(&vid) || !has_valid_bond(vid, rec) {
                    return None;
                }
                match rec.lifecycle {
                    ValidatorLifecycle::ActiveCore { .. } => {
                        Some((vid, true, rec.identity.diversity))
                    }
                    ValidatorLifecycle::OuterPoolProbation { .. }
                        if rec.verified_pop_epochs >= min_recovery_pop_epochs =>
                    {
                        Some((vid, false, rec.identity.diversity))
                    }
                    _ => None,
                }
            })
            .collect();
        eligible.sort_by(|a, b| {
            b.1.cmp(&a.1).then_with(|| {
                let ka = crate::safety_finality::domain_digest_256(
                    b"VRNM_GB_RANK_V1",
                    &[&expected_recovery_seed[..], &a.0.to_le_bytes()[..]],
                );
                let kb = crate::safety_finality::domain_digest_256(
                    b"VRNM_GB_RANK_V1",
                    &[&expected_recovery_seed[..], &b.0.to_le_bytes()[..]],
                );
                ka.cmp(&kb)
            })
        });
        // C-12 & CRIT-09: Enforce canonical MAXIMAL valid diverse committee sizing matching
        // `GlassBreakCoordinator::propose_reconstitution` (trying `try_size` from
        // `max_core_seats.min(eligible.len())` down to `4`), so an adversary can NEVER shrink
        // `reconstituted_committee` down to `4` to drop honest candidates!
        let select_for_size = |size: usize| -> Option<BTreeSet<ValidatorId>> {
            let bft = compute_bft_params(size).ok()?;
            let max_os = self
                .diversity_policy
                .max_per_os_family
                .unwrap_or(bft.max_faults)
                .min(bft.max_faults)
                .max(1);
            let max_isa = self
                .diversity_policy
                .max_per_cpu_isa
                .unwrap_or(bft.max_faults)
                .min(bft.max_faults)
                .max(1);
            let max_comp = self
                .diversity_policy
                .max_per_compiler_lineage
                .unwrap_or(bft.max_faults)
                .min(bft.max_faults)
                .max(1);
            let max_asn = self.diversity_policy.max_per_asn.max(1);
            let max_geo = self.diversity_policy.max_per_geo_cell;

            let mut chosen = BTreeSet::new();
            let mut chosen_profiles: Vec<QuorumDiversityProfile> = Vec::with_capacity(size);
            for (vid, _is_core, d) in &eligible {
                if chosen.len() >= size {
                    break;
                }
                let os_cnt = chosen_profiles
                    .iter()
                    .filter(|p| p.os_family == d.os_family)
                    .count();
                let isa_cnt = chosen_profiles
                    .iter()
                    .filter(|p| p.cpu_isa == d.cpu_isa)
                    .count();
                let comp_cnt = chosen_profiles
                    .iter()
                    .filter(|p| p.compiler_lineage == d.compiler_lineage)
                    .count();
                let asn_cnt = chosen_profiles.iter().filter(|p| p.asn == d.asn).count();
                if os_cnt >= max_os
                    || isa_cnt >= max_isa
                    || comp_cnt >= max_comp
                    || asn_cnt >= max_asn
                {
                    continue;
                }
                if let Some(mg) = max_geo {
                    let geo_cnt = chosen_profiles
                        .iter()
                        .filter(|p| p.geo_cell_id == d.geo_cell_id)
                        .count();
                    if geo_cnt >= mg {
                        continue;
                    }
                }
                chosen_profiles.push(*d);
                chosen.insert(*vid);
            }
            if chosen.len() != size {
                return None;
            }
            if self.diversity_policy.validate(&chosen_profiles, bft).is_err() {
                return None;
            }
            Some(chosen)
        };

        let max_possible = self.max_core_seats.min(eligible.len());
        let mut canonical_set: Option<BTreeSet<ValidatorId>> = None;
        if max_possible >= 4 {
            for try_size in (4..=max_possible).rev() {
                if let Some(res) = select_for_size(try_size) {
                    canonical_set = Some(res);
                    break;
                }
            }
        }
        let Some(canonical_set) = canonical_set else {
            return Err(RegistryError::InvalidLifecycleTransition(
                "C-12: insufficient diverse eligible candidates for Glass-Break reconstitution"
                    .into(),
            ));
        };
        // H-03 & CRIT-09: Retain every surviving honest ActiveCore validator that fits in the
        // diversity-valid `canonical_set` (`surviving_honest_core ∩ canonical_set`). When an
        // `N >= 7` committee shrinks under `QuorumDiversityPolicy` (e.g., 6 survivors -> size 4),
        // temporarily overflowed honest survivors are cleanly demoted to `OuterPoolProbation`
        // below with bond and PoP history intact instead of deadlocking recovery!
        let retained_surviving_core: BTreeSet<ValidatorId> = surviving_honest_core
            .intersection(&canonical_set)
            .copied()
            .collect();
        for &survivor_id in &retained_surviving_core {
            if !target_set.contains(&survivor_id) {
                return Err(RegistryError::InvalidLifecycleTransition(format!(
                    "CRIT-09: surviving honest ActiveCore validator {survivor_id} cannot be evicted by reconstitution"
                )));
            }
        }
        if canonical_set != target_set {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "C-12/CRIT-09: reconstituted_committee {:?} does not match canonical maximal deterministic VRNM_GB_RANK_V1 committee {:?}",
                target_set, canonical_set
            )));
        }

        // H-26, CRIT-09, H-03 & R12 C-04/H-02/H-03/M-03: Verify RecoveryGenesisHeader matches
        // plan deterministically (harmonized on non-zero `fraud_bundle_root`), bound signature
        // count and reject duplicate signers BEFORE non-repudiable WOTS+ verify, check
        // `>= 2f_new + 1` quorum over `target_set`, AND enforce honest-minority-compatible
        // surviving Core endorsement (`>= 1` when `retained_surviving_core` is non-empty)!
        let expected_genesis = plan.build_genesis_header();
        if recovery_header.shard_id != expected_genesis.shard_id
            || recovery_header.recovery_epoch != expected_genesis.recovery_epoch
            || recovery_header.parent_checkpoint_height
                != expected_genesis.parent_checkpoint_height
            || recovery_header.parent_checkpoint_hash != expected_genesis.parent_checkpoint_hash
            || recovery_header.parent_state_root != expected_genesis.parent_state_root
            || recovery_header.slashed_offenders_root != expected_genesis.slashed_offenders_root
            || recovery_header.new_validator_set_root != expected_genesis.new_validator_set_root
            || recovery_header.fraud_bundle_root == [0u8; 32]
        {
            return Err(RegistryError::InvalidSignature(
                "RecoveryGenesisHeader fields do not match RecoveryCommitteePlan".into(),
            ));
        }
        // R12 M-03: Bound signature count to `target_set.len()` and reject duplicate signers
        // BEFORE WOTS+ verification to block CPU DoS and bloated headers!
        if recovery_header.signatures.len() > target_set.len() {
            return Err(RegistryError::InvalidSignature(format!(
                "RecoveryGenesisHeader signature count {} exceeds reconstituted committee size {}",
                recovery_header.signatures.len(),
                target_set.len()
            )));
        }
        let required_quorum = crate::safety_finality::bft_quorum_size(target_set.len());
        let header_msg = recovery_header.sign_bytes();
        let mut seen_signers = BTreeSet::new();
        let mut valid_signers = BTreeSet::new();
        let mut valid_surviving_core_signers = BTreeSet::new();
        for sig in &recovery_header.signatures {
            if !seen_signers.insert(sig.validator_id) {
                return Err(RegistryError::InvalidSignature(format!(
                    "RecoveryGenesisHeader contains duplicate signer {}",
                    sig.validator_id
                )));
            }
            if !target_set.contains(&sig.validator_id) || offender_set.contains(&sig.validator_id) {
                continue;
            }
            if verifier.verify_validator_vote_non_repudiable(sig.validator_id, &header_msg, sig) {
                valid_signers.insert(sig.validator_id);
                if retained_surviving_core.contains(&sig.validator_id) {
                    valid_surviving_core_signers.insert(sig.validator_id);
                }
            }
        }
        if valid_signers.len() < required_quorum {
            return Err(RegistryError::InvalidSignature(format!(
                "RecoveryGenesisHeader has {} valid committee signatures, need >= {required_quorum}",
                valid_signers.len()
            )));
        }
        // R12 C-04: Honest-minority-compatible surviving Core endorsement threshold (`>= 1` when
        // `retained_surviving_core` is non-empty), matching `GlassBreakCoordinator::activate_recovery`.
        let min_core_anchors = usize::from(!retained_surviving_core.is_empty());
        if valid_surviving_core_signers.len() < min_core_anchors {
            return Err(RegistryError::InvalidSignature(format!(
                "C-04: RecoveryGenesisHeader has {} surviving honest ActiveCore endorsements, need >= {min_core_anchors}",
                valid_surviving_core_signers.len()
            )));
        }

        // All pre-checks passed; stage `tokenomics` mutations atomically before committing!
        let mut staged_tok = tokenomics.clone();
        for &offender in &plan.slashed_offenders {
            let _ = staged_tok.slash_validator(offender, SlashingOffense::Equivocation);
        }
        for &vid in &plan.reconstituted_committee {
            let eff_epoch = recovery_epoch.max(
                staged_tok
                    .vault(vid)
                    .map(|v| v.probation_end_epoch)
                    .unwrap_or(0),
            );
            staged_tok
                .promote_validator_from_probation_at_epoch(vid, eff_epoch)
                .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
        }

        // H-15: Transition ANY prior `ActiveCore` validator NOT in `target_set` and NOT in
        // `offender_set` (e.g., jailed or offline mid-epoch in `TokenomicsEngine`) OUT of
        // `ActiveCore` so post-recovery `active_core_set()` ALWAYS equals `target_set`!
        let stale_non_target_core: Vec<ValidatorId> = active_core
            .iter()
            .copied()
            .filter(|vid| !target_set.contains(vid) && !offender_set.contains(vid))
            .collect();
        for &vid in &stale_non_target_core {
            if let Some(v) = staged_tok.vault(vid)
                && v.status == crate::tokenomics::ValidatorStatus::Active
            {
                let _ = staged_tok.demote_validator_to_probation(vid);
            }
        }

        *tokenomics = staged_tok;

        for &offender in &plan.slashed_offenders {
            if let Some(rec) = self.records.get_mut(&offender) {
                rec.bond_locked = 0;
                // H-08: Do not double-increment `slashing_count` or overwrite `slashed_epoch`
                // on a validator already marked Ejected earlier in the current epoch.
                if !matches!(rec.lifecycle, ValidatorLifecycle::Ejected { .. }) {
                    rec.slashing_count = rec.slashing_count.saturating_add(1);
                    rec.lifecycle = ValidatorLifecycle::Ejected {
                        slashed_epoch: recovery_epoch,
                    };
                }
            }
        }
        for &vid in &stale_non_target_core {
            if let Some(rec) = self.records.get_mut(&vid) {
                match tokenomics.vault(vid) {
                    Some(v) => {
                        rec.bond_locked = v.bond;
                        rec.lifecycle = match v.status {
                            crate::tokenomics::ValidatorStatus::Jailed => {
                                ValidatorLifecycle::Jailed {
                                    slashed_epoch: recovery_epoch,
                                }
                            }
                            crate::tokenomics::ValidatorStatus::Ejected => {
                                ValidatorLifecycle::Ejected {
                                    slashed_epoch: recovery_epoch,
                                }
                            }
                            crate::tokenomics::ValidatorStatus::Offline => {
                                if let Some(unlock_epoch) = v.unbonding_unlock_epoch {
                                    ValidatorLifecycle::Unbonding {
                                        exit_epoch: recovery_epoch,
                                        unlock_epoch,
                                    }
                                } else {
                                    ValidatorLifecycle::Jailed {
                                        slashed_epoch: recovery_epoch,
                                    }
                                }
                            }
                            crate::tokenomics::ValidatorStatus::Probation
                            | crate::tokenomics::ValidatorStatus::Active => {
                                if v.bond < v.required_bond {
                                    ValidatorLifecycle::Jailed {
                                        slashed_epoch: recovery_epoch,
                                    }
                                } else {
                                    ValidatorLifecycle::OuterPoolProbation {
                                        joined_epoch: recovery_epoch,
                                    }
                                }
                            }
                        };
                    }
                    None => {
                        rec.bond_locked = 0;
                        rec.lifecycle = ValidatorLifecycle::Ejected {
                            slashed_epoch: recovery_epoch,
                        };
                    }
                }
            }
        }
        let mut activated = Vec::with_capacity(plan.reconstituted_committee.len());
        for &vid in &plan.reconstituted_committee {
            if let Some(rec) = self.records.get_mut(&vid) {
                if let Some(v) = tokenomics.vault(vid) {
                    rec.bond_locked = v.bond;
                }
                rec.lifecycle = ValidatorLifecycle::ActiveCore {
                    admitted_epoch: recovery_epoch,
                };
            }
            activated.push(vid);
        }
        debug_assert_eq!(self.active_core_set(), target_set);
        self.current_epoch = recovery_epoch;
        self.epoch_core_committee = target_set;
        self.voluntarily_unbonded_this_epoch.clear();
        // CRIT-16 & R15-CRIT-04: Record applied Glass-Break recovery boundary `(cp.height,
        // recovery_epoch)` AND parent-link pair `(cp.height, pre_parent_hash, recovery_hash)` so
        // pre-recovery vs post-recovery votes at heights `> cp.height` never falsely slash survivors.
        let rec_cp = recovery_header.to_subjective_checkpoint();
        self.recovery_boundaries
            .push((plan.last_safe_checkpoint.height, recovery_epoch));
        self.recovery_link_pairs.push((
            plan.last_safe_checkpoint.height,
            plan.last_safe_checkpoint.header_hash,
            rec_cp.header_hash,
        ));
        // R12 H-05: Anchor the activated recovery checkpoint so consecutive Glass-Break recoveries
        // (anchored to `recovery_header.to_subjective_checkpoint()`) never deadlock in ValidatorRegistry!
        self.record_safe_checkpoint(rec_cp);
        Ok(activated)
    }
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dynamic_quorum::{
        COMPILER_GCCRS, COMPILER_MRUSTC, COMPILER_RUSTC_CRANELIFT, COMPILER_RUSTC_LLVM,
        CPU_ISA_AARCH64, CPU_ISA_POWERPC64, CPU_ISA_RISCV64, CPU_ISA_X86_64, OS_FAMILY_FREEBSD,
        OS_FAMILY_LINUX, OS_FAMILY_MACOS, OS_FAMILY_OPENBSD,
    };
    use crate::p2p_mesh::derive_node_id;
    use crate::safety_finality::{
        BlockHeader, GENESIS_HEADER_HASH, HashOtsValidatorKey, ValidatorAuthRegistry, VotePhase,
    };
    use crate::tokenomics::{DEFAULT_REQUIRED_BOND, VERN_PER_VRNM};

    fn diverse_profile(idx: usize) -> QuorumDiversityProfile {
        let os = match idx {
            0 => OS_FAMILY_LINUX,
            1 => OS_FAMILY_FREEBSD,
            2 => OS_FAMILY_OPENBSD,
            3 => OS_FAMILY_MACOS,
            other => (10 + other) as u8,
        };
        let isa = match idx {
            0 => CPU_ISA_X86_64,
            1 => CPU_ISA_AARCH64,
            2 => CPU_ISA_RISCV64,
            3 => CPU_ISA_POWERPC64,
            other => (10 + other) as u8,
        };
        let comp = match idx {
            0 => COMPILER_RUSTC_LLVM,
            1 => COMPILER_RUSTC_CRANELIFT,
            2 => COMPILER_GCCRS,
            3 => COMPILER_MRUSTC,
            other => (10 + other) as u8,
        };
        QuorumDiversityProfile {
            os_family: os,
            cpu_isa: isa,
            compiler_lineage: comp,
            asn: 64_500 + idx as u32,
            geo_cell_id: (idx % 16) as u16,
        }
    }

    fn make_identity(id: u64, key: &HashOtsValidatorKey) -> ValidatorIdentity {
        ValidatorIdentity {
            validator_id: id,
            node_id: derive_node_id(b"validator", id),
            ots_merkle_root: key.public_key().key_root(),
            uss_commitment: None,
            diversity: diverse_profile(id.saturating_sub(1) as usize),
        }
    }

    #[test]
    fn test_permissionless_admission_probation_unbonding_and_post_exit_equivocation_slashing() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();

        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        let mut genesis_vals = Vec::new();
        for id in 1..=4u64 {
            let mut seed = [0u8; 32];
            seed[0] = id as u8;
            let k = HashOtsValidatorKey::from_seed(id, seed);
            auth.register_public_key(k.public_key());
            genesis_vals.push(make_identity(id, &k));
            keys.push(k);
        }

        let mut bond_policy = CoreBondPolicy::default();
        bond_policy.outer_pool_probation_epochs = 2;
        bond_policy.unbonding_epochs = 3;
        bond_policy.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);

        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-mainnet-1".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: genesis_vals,
                bond_policy,
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: false,
                max_core_seats: 16,
            },
            &mut tok,
        )
        .expect("init genesis registry");

        // Candidate V5 joins permissionlessly with signed BondValidatorTx.
        let k5 = HashOtsValidatorKey::from_seed(5, [0x44; 32]);
        auth.register_public_key(k5.public_key());
        let id5 = make_identity(5, &k5);
        let mut bond_tx = BondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            identity: id5,
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 0,
            sig: ValidatorVoteSig {
                validator_id: 5,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        bond_tx.sig = k5.sign_message(&bond_tx.sign_bytes());
        reg.submit_bond_tx(&bond_tx, &auth, &mut tok).unwrap();
        // H-23: Probation validator has 0 voting power in TokenomicsEngine until promoted!
        assert_eq!(tok.vault(5).unwrap().voting_power(), 0);

        // Mainnet rejects SimulatedDevnet PoP provenance and future-epoch griefing (M-25)!
        assert!(matches!(
            reg.record_verified_pop(5, 0, PopTransportProvenance::SimulatedDevnet),
            Err(RegistryError::SimulatedPopForbidden)
        ));
        assert!(reg.record_verified_pop(5, u64::MAX, PopTransportProvenance::Tier1EtsiQkd).is_err());
        // Real Tier-1 ETSI QKD PoP at current_epoch (0) succeeds.
        reg.record_verified_pop(5, 0, PopTransportProvenance::Tier1EtsiQkd)
            .unwrap();

        let mut beacon = EpochBeaconOutput {
            epoch: 1,
            gamma: 0x1234_5678_9ABC_DEF1u128,
            qualified_validators: vec![1, 2, 3, 4],
            reconstructed_validators: Vec::new(),
            disqualified_validators: Vec::new(),
        };

        // Epoch 1: probation not yet complete (joined 0, need 2 epochs).
        let r1 = reg
            .rotate_epoch_committee_with_tokenomics(&beacon, [0x11; 32], &mut tok)
            .unwrap();
        assert!(r1.promoted_to_core.is_empty());
        assert_eq!(tok.vault(5).unwrap().voting_power(), 0);

        // Epoch 2: probation complete -> V5 promoted to ActiveCore & Tokenomics Active!
        beacon.epoch = 2;
        let r2 = reg
            .rotate_epoch_committee_with_tokenomics(&beacon, [0x22; 32], &mut tok)
            .unwrap();
        assert_eq!(r2.promoted_to_core, vec![5]);
        assert!(reg.active_core_ids().contains(&5));
        assert_eq!(tok.vault(5).unwrap().voting_power(), 1);

        // H-23: OuterPoolProbation validator (V6) can permissionlessly unbond without lockup!
        let k6 = HashOtsValidatorKey::from_seed(6, [0x55; 32]);
        auth.register_public_key(k6.public_key());
        let mut bond_tx6 = BondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            identity: make_identity(6, &k6),
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 2,
            sig: ValidatorVoteSig {
                validator_id: 6,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        bond_tx6.sig = k6.sign_message(&bond_tx6.sign_bytes());
        reg.submit_bond_tx(&bond_tx6, &auth, &mut tok).unwrap();
        let mut unbond_tx6 = UnbondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            validator_id: 6,
            epoch: 2,
            sig: ValidatorVoteSig {
                validator_id: 6,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        unbond_tx6.sig = k6.sign_message(&unbond_tx6.sign_bytes());
        assert_eq!(reg.submit_unbond_tx(&unbond_tx6, &auth, &mut tok).unwrap(), 5);

        // V5 initiates permissionless unbonding (locked for 3 epochs).
        let mut unbond_tx = UnbondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            validator_id: 5,
            epoch: 2,
            sig: ValidatorVoteSig {
                validator_id: 5,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        unbond_tx.sig = k5.sign_message(&unbond_tx.sign_bytes());
        let unlock_ep = reg.submit_unbond_tx(&unbond_tx, &auth, &mut tok).unwrap();
        assert_eq!(unlock_ep, 5);

        // During unbonding lockup, V5 attempts a post-exit equivocation -> 100% SLASHED!
        let h_a = BlockHeader {
            shard_id: 0,
            height: 10,
            epoch: 2,
            view: 0,
            proposer_id: 5,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0xAA; 32],
            state_root: [0xAA; 32],
            validator_set_root: [0x01; 32],
            nullifier_root: [0x02; 32],
            total_minted: 1_000,
            total_burned: 0,
            circulating_supply: 1_000,
            timestamp_secs: 1_700_000_010,
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0xBB; 32];
        let proof = EquivocationProof {
            validator_id: 5,
            height: 10,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::HeaderFinality,
            phase_b: None,
            sig_a: k5.sign_message(&h_a.vote_sign_bytes(VotePhase::HeaderFinality)),
            header_a: h_a,
            sig_b: k5.sign_message(&h_b.vote_sign_bytes(VotePhase::HeaderFinality)),
            header_b: h_b,
        };
        let burned = reg.apply_equivocation_proof(&proof, &auth, &mut tok).unwrap();
        assert_eq!(burned, DEFAULT_REQUIRED_BOND);
        assert!(matches!(
            reg.record(5).unwrap().lifecycle,
            ValidatorLifecycle::Ejected { .. }
        ));
    }

    #[test]
    fn test_h27_slashed_probation_candidate_skipped_and_unbond_enforces_diversity_and_churn() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();

        let mut auth = ValidatorAuthRegistry::new();
        let mut genesis_vals = Vec::new();
        for id in 1..=4u64 {
            let mut seed = [0u8; 32];
            seed[0] = (id + 10) as u8;
            let k = HashOtsValidatorKey::from_seed(id, seed);
            auth.register_public_key(k.public_key());
            genesis_vals.push(make_identity(id, &k));
        }

        let mut bond_policy = CoreBondPolicy::default();
        bond_policy.outer_pool_probation_epochs = 1;
        bond_policy.unbonding_epochs = 3;
        bond_policy.rotation_window_epochs = 10;
        bond_policy.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);

        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-h27-1".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: genesis_vals,
                bond_policy,
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: false,
                max_core_seats: 16,
            },
            &mut tok,
        )
        .unwrap();

        // Register two probation candidates V5 and V6 at epoch 0.
        let mut keys_cand = Vec::new();
        for id in [5u64, 6u64] {
            let mut seed = [0u8; 32];
            seed[0] = (id + 40) as u8;
            let k = HashOtsValidatorKey::from_seed(id, seed);
            auth.register_public_key(k.public_key());
            let mut btx = BondValidatorTx {
                chain_id: "vernam-h27-1".into(),
                identity: make_identity(id, &k),
                bond_amount: DEFAULT_REQUIRED_BOND,
                epoch: 0,
                sig: ValidatorVoteSig {
                    validator_id: id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            btx.sig = k.sign_message(&btx.sign_bytes());
            reg.submit_bond_tx(&btx, &auth, &mut tok).unwrap();
            reg.record_verified_pop(id, 0, PopTransportProvenance::Tier1EtsiQkd)
                .unwrap();
            keys_cand.push(k);
        }

        // Slash & eject probation candidate V5 directly in TokenomicsEngine!
        tok.slash_validator(5, SlashingOffense::Equivocation).unwrap();

        // H-27: rotate_epoch_committee_with_tokenomics MUST skip/evict V5, advance epoch to 1,
        // and promote honest V6 cleanly instead of freezing epoch advancement!
        let beacon1 = EpochBeaconOutput {
            epoch: 1,
            gamma: 0xABCDEF1234567891u128,
            qualified_validators: vec![1, 2, 3, 4],
            reconstructed_validators: Vec::new(),
            disqualified_validators: Vec::new(),
        };
        let r1 = reg
            .rotate_epoch_committee_with_tokenomics(&beacon1, [0x33; 32], &mut tok)
            .unwrap();
        assert_eq!(r1.epoch, 1);
        assert_eq!(r1.promoted_to_core, vec![6]);
        assert!(matches!(
            reg.record(5).unwrap().lifecycle,
            ValidatorLifecycle::Ejected { .. }
        ));

        // Promote a 6th validator V7 (in epoch 11 after window) so ActiveCore has 6 seats,
        // then prove slow-churn exit cap allows 1 exit in window and rejects a 2nd ActiveCore exit.
        let k7 = HashOtsValidatorKey::from_seed(7, [0x66; 32]);
        auth.register_public_key(k7.public_key());
        let mut btx7 = BondValidatorTx {
            chain_id: "vernam-h27-1".into(),
            identity: make_identity(7, &k7),
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 1,
            sig: ValidatorVoteSig {
                validator_id: 7,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        btx7.sig = k7.sign_message(&btx7.sign_bytes());
        reg.submit_bond_tx(&btx7, &auth, &mut tok).unwrap();
        reg.record_verified_pop(7, 1, PopTransportProvenance::Tier1EtsiQkd)
            .unwrap();

        for ep in 2..=12u64 {
            let b = EpochBeaconOutput {
                epoch: ep,
                gamma: 0x1000 + ep as u128,
                qualified_validators: vec![1, 2, 3, 4],
                reconstructed_validators: Vec::new(),
                disqualified_validators: Vec::new(),
            };
            reg.rotate_epoch_committee_with_tokenomics(&b, [ep as u8; 32], &mut tok)
                .unwrap();
        }
        assert_eq!(reg.active_core_ids().len(), 6);

        // First ActiveCore exit (V6) succeeds.
        let mut utx6 = UnbondValidatorTx {
            chain_id: "vernam-h27-1".into(),
            validator_id: 6,
            epoch: 12,
            sig: ValidatorVoteSig {
                validator_id: 6,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        utx6.sig = keys_cand[1].sign_message(&utx6.sign_bytes());
        reg.submit_unbond_tx(&utx6, &auth, &mut tok).unwrap();

        // Second ActiveCore exit (V7) in same rotation window MUST fail slow-churn exit cap!
        let mut utx7 = UnbondValidatorTx {
            chain_id: "vernam-h27-1".into(),
            validator_id: 7,
            epoch: 12,
            sig: ValidatorVoteSig {
                validator_id: 7,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        utx7.sig = k7.sign_message(&utx7.sign_bytes());
        assert!(matches!(
            reg.submit_unbond_tx(&utx7, &auth, &mut tok),
            Err(RegistryError::InvalidLifecycleTransition(_))
        ));
    }

    #[test]
    fn test_h26_reconstitution_enforces_quorum_sigs_and_diversity_and_under_quorum_rotation_recovers() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(1_000_000 * VERN_PER_VRNM).unwrap();

        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        let mut genesis_vals = Vec::new();
        for id in 1..=4u64 {
            let k = HashOtsValidatorKey::from_seed(id, [id as u8 + 10; 32]);
            auth.register_public_key(k.public_key());
            genesis_vals.push(make_identity(id, &k));
            keys.push(k);
        }

        let mut bond_policy = CoreBondPolicy::default();
        bond_policy.outer_pool_probation_epochs = 1;
        bond_policy.unbonding_epochs = 3;
        bond_policy.rotation_window_epochs = 10;
        bond_policy.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);

        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-h26-1".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: genesis_vals,
                bond_policy,
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: false,
                max_core_seats: 16,
            },
            &mut tok,
        )
        .unwrap();

        // Enroll 4 OuterPoolProbation candidates (V5..=V8):
        // V5, V6 have diverse profiles (matching V1/V2 niches),
        // V7, V8 share V3's exact diversity profile for testing 4D diversity rejection.
        for id in 5..=8u64 {
            let k = HashOtsValidatorKey::from_seed(id, [id as u8 + 50; 32]);
            auth.register_public_key(k.public_key());
            let mut ident = make_identity(id, &k);
            if id >= 7 {
                ident.diversity = make_identity(3, &keys[2]).diversity;
            }
            let mut btx = BondValidatorTx {
                chain_id: "vernam-h26-1".into(),
                identity: ident,
                bond_amount: DEFAULT_REQUIRED_BOND,
                epoch: 0,
                sig: ValidatorVoteSig {
                    validator_id: id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            btx.sig = k.sign_message(&btx.sign_bytes());
            reg.submit_bond_tx(&btx, &auth, &mut tok).unwrap();
            reg.record_verified_pop(id, 0, PopTransportProvenance::Tier1EtsiQkd)
                .unwrap();
            keys.push(k);
        }

        // 1. Test reconstitute_after_glass_break (C-06 + H-26 + H-20):
        // Build real verified UniversalFraudCerts proving > f (2 of 4) active Core offenders (V1, V2).
        let eq_h_a = BlockHeader {
            shard_id: 0,
            height: 10,
            epoch: 0,
            view: 0,
            proposer_id: 1,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x11; 32],
            state_root: [0x11; 32],
            validator_set_root: [0x01; 32],
            nullifier_root: [0x02; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_010,
        };
        let mut eq_h_b = eq_h_a.clone();
        eq_h_b.state_root = [0x99; 32];
        let mut verified_certs = Vec::new();
        let mut cert_keys = BTreeSet::new();
        for offender in [1u64, 2u64] {
            let eq = EquivocationProof {
                validator_id: offender,
                height: 10,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[(offender - 1) as usize]
                    .sign_message(&eq_h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: eq_h_a.clone(),
                sig_b: keys[(offender - 1) as usize]
                    .sign_message(&eq_h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: eq_h_b.clone(),
            };
            let cert =
                crate::glass_break::UniversalFraudCert::from_verified_equivocation(0, &eq, &auth)
                    .unwrap();
            for k in cert.canonical_offender_offense_keys() {
                cert_keys.insert(k);
            }
            verified_certs.push(cert);
        }
        let verified_fbr = crate::glass_break::compute_fraud_bundle_root(&cert_keys);
        let fraud_ctx = crate::glass_break::UniversalFraudVerifyContext::default();

        // Anchor the verified safe checkpoint locally (H-20).
        let last_safe_checkpoint = crate::safety_finality::SubjectiveCheckpoint {
            height: 5,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        reg.record_safe_checkpoint(last_safe_checkpoint.clone());
        let mut off_raw = Vec::new();
        for vid in [1u64, 2u64] {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let expected_recovery_seed = crate::safety_finality::domain_digest_256(
            b"VRNM_GLASS_BREAK_V3",
            &[
                &0u16.to_le_bytes()[..],
                &0u64.to_le_bytes()[..],
                &0u128.to_le_bytes()[..],
                &last_safe_checkpoint.height.to_le_bytes()[..],
                &last_safe_checkpoint.header_hash[..],
                &last_safe_checkpoint.state_root[..],
                &off_raw[..],
            ],
        );
        let valid_plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint,
            slashed_offenders: vec![1, 2],
            reconstituted_committee: vec![3, 4, 5, 6],
            recovery_seed: expected_recovery_seed,
            fraud_bundle_root: verified_fbr,
        };
        let unsigned_hdr = valid_plan.build_genesis_header();
        assert!(
            matches!(
                reg.reconstitute_after_glass_break(
                    &valid_plan,
                    &unsigned_hdr,
                    &verified_certs,
                    &fraud_ctx,
                    &auth,
                    &mut tok
                ),
                Err(RegistryError::InvalidSignature(_))
            ),
            "H-26: unsigned RecoveryGenesisHeader MUST be rejected"
        );

        // (a2) C-06 Attack: Unauthenticated self-appointing Sybil takeover with empty fraud_certs
        // OR fabricated fraud_bundle_root OR framing honest Core V3 MUST be rejected!
        let mut sybil_signed_hdr = valid_plan.build_genesis_header();
        let s_msg = sybil_signed_hdr.sign_bytes();
        sybil_signed_hdr.signatures = [2usize, 3, 4]
            .iter()
            .map(|&i| keys[i].sign_message(&s_msg))
            .collect();
        assert!(
            reg.reconstitute_after_glass_break(
                &valid_plan,
                &sybil_signed_hdr,
                &[],
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .is_err(),
            "C-06: empty fraud_certs MUST be rejected"
        );
        // Only 1 offender (<= f = 1) MUST be rejected!
        let mut single_key = BTreeSet::new();
        for k in verified_certs[0].canonical_offender_offense_keys() {
            single_key.insert(k);
        }
        let single_plan = crate::glass_break::RecoveryCommitteePlan {
            slashed_offenders: vec![1],
            fraud_bundle_root: crate::glass_break::compute_fraud_bundle_root(&single_key),
            ..valid_plan.clone()
        };
        let mut single_hdr = single_plan.build_genesis_header();
        let smsg = single_hdr.sign_bytes();
        single_hdr.signatures = [2usize, 3, 4].iter().map(|&i| keys[i].sign_message(&smsg)).collect();
        assert!(
            reg.reconstitute_after_glass_break(
                &single_plan,
                &single_hdr,
                &verified_certs[0..1],
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .is_err(),
            "C-06: <= f active Core offenders MUST NOT authorize Glass-Break reconstitution"
        );
        // Epoch jump to u64::MAX MUST be rejected!
        let jump_plan = crate::glass_break::RecoveryCommitteePlan {
            recovery_epoch: u64::MAX,
            ..valid_plan.clone()
        };
        let mut jump_hdr = jump_plan.build_genesis_header();
        let jmsg = jump_hdr.sign_bytes();
        jump_hdr.signatures = [2usize, 3, 4].iter().map(|&i| keys[i].sign_message(&jmsg)).collect();
        assert!(
            reg.reconstitute_after_glass_break(
                &jump_plan,
                &jump_hdr,
                &verified_certs,
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .is_err(),
            "C-06: recovery_epoch != current_epoch + 1 MUST be rejected"
        );

        // (b) Signed RecoveryGenesisHeader with non-diverse committee {3, 4, 7, 8} MUST fail DiversityViolation!
        let bad_div_plan = crate::glass_break::RecoveryCommitteePlan {
            reconstituted_committee: vec![3, 4, 7, 8],
            ..valid_plan.clone()
        };
        let mut bad_div_hdr = bad_div_plan.build_genesis_header();
        let bad_msg = bad_div_hdr.sign_bytes();
        bad_div_hdr.signatures = [2usize, 3, 6]
            .iter()
            .map(|&i| keys[i].sign_message(&bad_msg))
            .collect();
        assert!(
            matches!(
                reg.reconstitute_after_glass_break(
                    &bad_div_plan,
                    &bad_div_hdr,
                    &verified_certs,
                    &fraud_ctx,
                    &auth,
                    &mut tok
                ),
                Err(RegistryError::DiversityViolation(_))
            ),
            "H-26: reconstituted committee violating 4D diversity MUST be rejected"
        );

        // (b2) CRIT-09 Attack: 4 self-signing Outer Pool Sybils trying to evict honest Core
        // survivors V3 & V4 MUST be rejected even with valid fraud certs and 3-of-4 self-signatures!
        let mut sybil_evict_plan = valid_plan.clone();
        sybil_evict_plan.reconstituted_committee = vec![5, 6, 7, 8];
        let mut sybil_evict_hdr = sybil_evict_plan.build_genesis_header();
        let evict_msg = sybil_evict_hdr.sign_bytes();
        sybil_evict_hdr.signatures = [4usize, 5, 6]
            .iter()
            .map(|&i| keys[i].sign_message(&evict_msg))
            .collect();
        assert!(
            reg.reconstitute_after_glass_break(
                &sybil_evict_plan,
                &sybil_evict_hdr,
                &verified_certs,
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .is_err(),
            "CRIT-09: Outer Pool Sybils MUST NEVER evict surviving honest ActiveCore validators"
        );

        // (b3) CRIT-09 Attack: Forged/grinded recovery_seed MUST be rejected!
        let mut bad_seed_plan = valid_plan.clone();
        bad_seed_plan.recovery_seed = [0x44; 32];
        let mut bad_seed_hdr = bad_seed_plan.build_genesis_header();
        let bad_seed_msg = bad_seed_hdr.sign_bytes();
        bad_seed_hdr.signatures = [2usize, 3, 4]
            .iter()
            .map(|&i| keys[i].sign_message(&bad_seed_msg))
            .collect();
        assert!(
            reg.reconstitute_after_glass_break(
                &bad_seed_plan,
                &bad_seed_hdr,
                &verified_certs,
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .is_err(),
            "CRIT-09: mismatched recovery_seed MUST be rejected"
        );

        // (c) Properly quorum-signed, fraud-verified, AND 4D-diverse plan {3, 4, 5, 6} succeeds!
        let mut reg_for_reconst = reg.clone();
        let mut tok_for_reconst = tok.clone();
        let mut signed_hdr = valid_plan.build_genesis_header();
        let msg = signed_hdr.sign_bytes();
        signed_hdr.signatures = [2usize, 3, 4]
            .iter()
            .map(|&i| keys[i].sign_message(&msg))
            .collect();
        let activated = reg_for_reconst
            .reconstitute_after_glass_break(
                &valid_plan,
                &signed_hdr,
                &verified_certs,
                &fraud_ctx,
                &auth,
                &mut tok_for_reconst,
            )
            .expect("C-06/H-26: fraud-verified quorum-signed diverse reconstitution must succeed");
        assert_eq!(activated, vec![3, 4, 5, 6]);

        // 2. Test under-quorum rotation recovery when slashing drops active_core.len() to 2 (< 3)!
        // Slash V1 and V2 via equivocation proofs so only {3, 4} remain in ActiveCore.
        for offender in [1u64, 2u64] {
            let h_a = BlockHeader {
                shard_id: 0,
                height: 20,
                epoch: 0,
                view: 0,
                proposer_id: offender,
                prev_header_hash: GENESIS_HEADER_HASH,
                tx_root: [0xAA; 32],
                state_root: [0xAA; 32],
                validator_set_root: [0x01; 32],
                nullifier_root: [0x02; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 1_700_000_020,
            };
            let mut h_b = h_a.clone();
            h_b.state_root = [0xBB; 32];
            let eq = EquivocationProof {
                validator_id: offender,
                height: 20,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[(offender - 1) as usize]
                    .sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a,
                sig_b: keys[(offender - 1) as usize]
                    .sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b,
            };
            reg.apply_equivocation_proof(&eq, &auth, &mut tok).unwrap();
        }
        assert_eq!(reg.active_core_ids(), vec![3, 4]);

        // Rotate at epoch 1: MUST NOT deadlock at len=2; batch-promotes {5, 6} to restore 4 diverse seats!
        let beacon1 = EpochBeaconOutput {
            epoch: 1,
            gamma: 0x9988_7766_5544_3321u128,
            qualified_validators: vec![3, 4],
            reconstructed_validators: Vec::new(),
            disqualified_validators: Vec::new(),
        };
        let receipt = reg
            .rotate_epoch_committee_with_tokenomics(&beacon1, [0x77; 32], &mut tok)
            .expect("H-26: rotation from active_core.len() == 2 must recover without deadlocking");
        assert_eq!(receipt.active_core.len(), 4);
        assert!(receipt.promoted_to_core.contains(&5));
        assert!(receipt.promoted_to_core.contains(&6));
    }

    #[test]
    fn test_h24_m22_recovery_bond_below_4_core_and_uss_commitment_genesis_binding() {
        // H-24: When slashing drops active_core_ids().len() below 4 (e.g. 3), submit_bond_tx MUST
        // STILL succeed (never fail with invalid committee size 3)!
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        let mut gen_vals = Vec::new();
        for id in 1..=4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(id, [(id + 220) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            gen_vals.push(ValidatorIdentity {
                validator_id: id,
                node_id: derive_node_id(b"h24-gen", id),
                ots_merkle_root: k.public_key().key_root(),
                uss_commitment: Some([id as u8; 16]),
                diversity: diverse_profile((id - 1) as usize),
            });
            keys.push(k);
        }
        let cfg = GenesisConfig {
            chain_id: "vernam-h24-test".into(),
            genesis_timestamp_secs: 1_700_000_000,
            genesis_validators: gen_vals,
            bond_policy: CoreBondPolicy {
                min_bond_per_seat: DEFAULT_REQUIRED_BOND,
                ..CoreBondPolicy::default()
            },
            diversity_policy: QuorumDiversityPolicy::default(),
            allow_simulated_pop: false,
            max_core_seats: 16,
        };
        // M-22: Changing uss_commitment, bond_policy, or diversity_policy MUST change genesis_hash!
        let h_base = cfg.genesis_hash();
        let mut cfg_uss = cfg.clone();
        cfg_uss.genesis_validators[0].uss_commitment = None;
        assert_ne!(h_base, cfg_uss.genesis_hash(), "M-22: genesis_hash must bind uss_commitment");
        let mut cfg_bp = cfg.clone();
        cfg_bp.bond_policy.unbonding_epochs += 1;
        assert_ne!(h_base, cfg_bp.genesis_hash(), "M-22: genesis_hash must bind bond_policy");
        let mut cfg_dp = cfg.clone();
        cfg_dp.diversity_policy.max_per_asn = 2;
        assert_ne!(h_base, cfg_dp.genesis_hash(), "M-22: genesis_hash must bind diversity_policy");

        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(DEFAULT_REQUIRED_BOND * 20).unwrap();
        let mut reg = ValidatorRegistry::from_genesis(cfg, &mut tok).unwrap();

        // Slash V1 so active_core drops from 4 to 3 (< MIN_BFT_COMMITTEE_SIZE = 4).
        let h_a = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 1,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x11; 32],
            state_root: [0x11; 32],
            validator_set_root: [0x01; 32],
            nullifier_root: [0x02; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_001,
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0x99; 32];
        let eq1 = EquivocationProof {
            validator_id: 1,
            height: 1,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[0].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: h_a,
            sig_b: keys[0].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
            header_b: h_b,
        };
        reg.apply_equivocation_proof(&eq1, &auth, &mut tok).unwrap();
        assert_eq!(reg.active_core_ids().len(), 3);

        // Now new honest candidate V5 bonds while active_core.len() == 3!
        let k5 = HashOtsValidatorKey::from_seed_with_height(5, [0x44; 32], 5);
        auth.register_public_key(k5.public_key());
        let req_bond = reg
            .bond_policy
            .demand_scaled_bond(tok.circulating_supply(), 4, 0)
            .unwrap();
        let mut btx = BondValidatorTx {
            chain_id: "vernam-h24-test".into(),
            identity: ValidatorIdentity {
                validator_id: 5,
                node_id: derive_node_id(b"h24-cand", 5),
                ots_merkle_root: k5.public_key().key_root(),
                uss_commitment: Some([0x77; 16]),
                diversity: diverse_profile(0),
            },
            bond_amount: req_bond,
            epoch: 0,
            sig: ValidatorVoteSig {
                validator_id: 5,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        btx.sig = k5.sign_message(&btx.sign_bytes());
        // M-22: Relayer stripping uss_commitment MUST invalidate BondValidatorTx signature!
        let mut stripped_tx = btx.clone();
        stripped_tx.identity.uss_commitment = None;
        assert!(
            reg.submit_bond_tx(&stripped_tx, &auth, &mut tok).is_err(),
            "M-22: stripping uss_commitment MUST invalidate BondValidatorTx signature"
        );
        // Valid signed bond tx MUST succeed even with active_core.len() == 3!
        reg.submit_bond_tx(&btx, &auth, &mut tok)
            .expect("H-24: submit_bond_tx must NOT deadlock when active_core < 4");
    }

    #[test]
    fn test_r9_h19_h20_m23_m24_post_slash_reconstitution_and_registry_hardening() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(1_000_000 * VERN_PER_VRNM).unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for id in 1..=8u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(id, [(id + 210) as u8; 32], 6);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        // M-23: validator_id == 0 MUST be rejected in both from_genesis and submit_bond_tx!
        let k0 = HashOtsValidatorKey::from_seed_with_height(0, [0x99; 32], 4);
        auth.register_public_key(k0.public_key());
        let bad_gen_vals = vec![
            make_identity(0, &k0),
            make_identity(1, &keys[0]),
            make_identity(2, &keys[1]),
            make_identity(3, &keys[2]),
        ];
        let mut bond_policy = CoreBondPolicy::default();
        bond_policy.outer_pool_probation_epochs = 1;
        bond_policy.unbonding_epochs = 2;
        bond_policy.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);
        assert!(
            ValidatorRegistry::from_genesis(
                GenesisConfig {
                    chain_id: "vernam-r9".into(),
                    genesis_timestamp_secs: 1_700_000_000,
                    genesis_validators: bad_gen_vals,
                    bond_policy,
                    diversity_policy: QuorumDiversityPolicy::default(),
                    allow_simulated_pop: false,
                    max_core_seats: 16,
                },
                &mut tok,
            )
            .is_err(),
            "M-23: validator_id == 0 MUST be rejected in from_genesis"
        );

        let genesis_vals: Vec<_> = (1..=4u64).map(|id| make_identity(id, &keys[(id - 1) as usize])).collect();
        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-r9".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: genesis_vals,
                bond_policy,
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: false,
                max_core_seats: 16,
            },
            &mut tok,
        )
        .unwrap();
        let mut btx0 = BondValidatorTx {
            chain_id: "vernam-r9".into(),
            identity: make_identity(0, &k0),
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 0,
            sig: ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        btx0.sig = k0.sign_message(&btx0.sign_bytes());
        assert!(
            reg.submit_bond_tx(&btx0, &auth, &mut tok).is_err(),
            "M-23: validator_id == 0 MUST be rejected in submit_bond_tx"
        );

        // Bond Outer Pool candidates 5..=8 and record 1 PoP epoch (meeting probation = 1).
        for id in 5..=8u64 {
            let k = &keys[(id - 1) as usize];
            let mut btx = BondValidatorTx {
                chain_id: "vernam-r9".into(),
                identity: make_identity(id, k),
                bond_amount: DEFAULT_REQUIRED_BOND,
                epoch: 0,
                sig: ValidatorVoteSig {
                    validator_id: id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            btx.sig = k.sign_message(&btx.sign_bytes());
            reg.submit_bond_tx(&btx, &auth, &mut tok).unwrap();
            reg.record_verified_pop(id, 0, PopTransportProvenance::Tier1EtsiQkd)
                .unwrap();
        }

        // M-24 & H-14: Jailed probation validator (V8) can unjail via signed UnjailValidatorTx
        // (strictly into OuterPoolProbation) OR initiate unbonding (not permanently stuck!).
        let slash_rcpt = tok.slash_validator(8, SlashingOffense::ExtendedDowntime).unwrap();
        reg.records.get_mut(&8).unwrap().lifecycle = ValidatorLifecycle::Jailed { slashed_epoch: 0 };
        let mut unjail_tx8 = UnjailValidatorTx {
            chain_id: "vernam-r9".into(),
            validator_id: 8,
            top_up_amount: slash_rcpt.slashed_amount,
            epoch: 0,
            sig: ValidatorVoteSig {
                validator_id: 8,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        unjail_tx8.sig = keys[7].sign_message(&unjail_tx8.sign_bytes());
        reg.unjail_validator(&unjail_tx8, &auth, &mut tok).unwrap();
        assert!(matches!(
            reg.record(8).unwrap().lifecycle,
            ValidatorLifecycle::OuterPoolProbation { .. }
        ));
        let _ = tok.slash_validator(8, SlashingOffense::ExtendedDowntime).unwrap();
        reg.records.get_mut(&8).unwrap().lifecycle = ValidatorLifecycle::Jailed { slashed_epoch: 0 };
        let mut utx8 = UnbondValidatorTx {
            chain_id: "vernam-r9".into(),
            validator_id: 8,
            epoch: 0,
            sig: ValidatorVoteSig {
                validator_id: 8,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        utx8.sig = keys[7].sign_message(&utx8.sign_bytes());
        reg.submit_unbond_tx(&utx8, &auth, &mut tok)
            .expect("M-24: Jailed validator MUST be allowed to unbond cleanly");

        // H-19 & H-20: Anchor safe checkpoint & epoch beacon, then SLASH equivocators V1 and V2
        // via apply_equivocation_proof BEFORE calling reconstitute_after_glass_break!
        let cp = crate::safety_finality::SubjectiveCheckpoint {
            height: 1,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        reg.record_safe_checkpoint(cp.clone());
        reg.set_epoch_beacon_gamma(0x1234_5678_9ABC_DEF0);

        let h_a = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 0,
            view: 0,
            proposer_id: 1,
            prev_header_hash: cp.header_hash,
            tx_root: [0x11; 32],
            state_root: [0x11; 32],
            validator_set_root: [0x33; 32],
            nullifier_root: [0x44; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_002,
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0x99; 32];
        let mut certs = Vec::new();
        for vid in [1u64, 2u64] {
            let k = &keys[(vid - 1) as usize];
            let eq = EquivocationProof {
                validator_id: vid,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: k.sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a.clone(),
                sig_b: k.sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b.clone(),
            };
            // Slash BEFORE reconstitution (previously deadlocked Glass-Break in H-19!).
            reg.apply_equivocation_proof(&eq, &auth, &mut tok).unwrap();
            certs.push(
                crate::glass_break::UniversalFraudCert::from_verified_equivocation(0, &eq, &auth)
                    .unwrap(),
            );
        }
        assert_eq!(reg.active_core_ids().len(), 2);

        let mut fbr_keys = BTreeSet::new();
        for c in &certs {
            for k in c.canonical_offender_offense_keys() {
                fbr_keys.insert(k);
            }
        }
        let fbr = crate::glass_break::compute_fraud_bundle_root(&fbr_keys);
        // C-12: Canonical maximal diverse committee from surviving {3, 4} + outer {5, 6, 7} is size 5.
        let new_comm = vec![3u64, 4, 5, 6, 7];
        let mut off_raw = Vec::new();
        for vid in [1u64, 2u64] {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let seed_v3 = crate::safety_finality::domain_digest_256(
            b"VRNM_GLASS_BREAK_V3",
            &[
                &0u16.to_le_bytes(),
                &0u64.to_le_bytes(),
                &0x1234_5678_9ABC_DEF0u128.to_le_bytes(),
                &cp.height.to_le_bytes(),
                &cp.header_hash,
                &cp.state_root,
                &off_raw,
            ],
        );
        let mut plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: cp.clone(),
            slashed_offenders: vec![1, 2],
            reconstituted_committee: new_comm.clone(),
            recovery_seed: seed_v3,
            fraud_bundle_root: fbr,
        };
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &new_comm {
            rec_hdr
                .signatures
                .push(keys[(vid - 1) as usize].sign_message(&rmsg));
        }
        let fraud_ctx = crate::glass_break::UniversalFraudVerifyContext::default();

        // H-20: Unanchored checkpoint MUST be rejected!
        let mut unanchored_plan = plan.clone();
        unanchored_plan.last_safe_checkpoint.height = 999;
        assert!(
            reg.reconstitute_after_glass_break(
                &unanchored_plan,
                &rec_hdr,
                &certs,
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .is_err(),
            "H-20: unanchored checkpoint must be rejected"
        );
        // H-20: Grinded / mismatched recovery_seed MUST be rejected!
        let mut grinded_plan = plan.clone();
        grinded_plan.recovery_seed[0] ^= 0xFF;
        assert!(
            reg.reconstitute_after_glass_break(
                &grinded_plan,
                &rec_hdr,
                &certs,
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .is_err(),
            "H-20: grinded recovery_seed must be rejected"
        );
        // H-20: Cross-shard plan MUST be rejected!
        plan.shard_id = 7;
        assert!(
            reg.reconstitute_after_glass_break(
                &plan,
                &rec_hdr,
                &certs,
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .is_err(),
            "H-20: cross-shard RecoveryPlan must be rejected"
        );
        plan.shard_id = 0;

        // H-19: Genuine anchored recovery AFTER pre-slashing V1 and V2 MUST SUCCEED cleanly!
        let rec = reg
            .reconstitute_after_glass_break(&plan, &rec_hdr, &certs, &fraud_ctx, &auth, &mut tok)
            .expect("H-19: reconstitution MUST succeed even after equivocators were already slashed");
        assert_eq!(rec, new_comm);
        assert_eq!(reg.active_core_ids(), new_comm);
    }

    #[test]
    fn test_c12_h14_h15_m08_validator_registry_adversarial_regressions() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * crate::tokenomics::VERN_PER_VRNM)
            .unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        let mut genesis_vals = Vec::new();
        for id in 1..=4u64 {
            let k = HashOtsValidatorKey::from_seed(id, [id as u8 + 30; 32]);
            auth.register_public_key(k.public_key());
            genesis_vals.push(make_identity(id, &k));
            keys.push(k);
        }
        let mut bond_policy = CoreBondPolicy::default();
        bond_policy.outer_pool_probation_epochs = 1;
        bond_policy.unbonding_epochs = 2;
        bond_policy.rotation_window_epochs = 10;
        bond_policy.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);
        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-r10".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: genesis_vals,
                bond_policy,
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: false,
                max_core_seats: 7,
            },
            &mut tok,
        )
        .unwrap();

        // Enroll 6 OuterPoolProbation candidates V5..=V10 with diverse profiles.
        for id in 5..=10u64 {
            let k = HashOtsValidatorKey::from_seed(id, [id as u8 + 80; 32]);
            auth.register_public_key(k.public_key());
            let ident = make_identity(id, &k);
            let mut btx = BondValidatorTx {
                chain_id: "vernam-r10".into(),
                identity: ident,
                bond_amount: DEFAULT_REQUIRED_BOND,
                epoch: 0,
                sig: ValidatorVoteSig {
                    validator_id: id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            btx.sig = k.sign_message(&btx.sign_bytes());
            reg.submit_bond_tx(&btx, &auth, &mut tok).unwrap();
            reg.record_verified_pop(id, 0, PopTransportProvenance::Tier1EtsiQkd)
                .unwrap();
            keys.push(k);
        }

        // 1. H-14: Unjail requires valid signature AND strictly demotes a jailed ActiveCore
        // validator into OuterPoolProbation (and Probation in TokenomicsEngine), NEVER directly
        // jumping back into ActiveCore!
        let mut reg_h14 = reg.clone();
        let mut tok_h14 = tok.clone();
        let slash_v1 = tok_h14
            .slash_validator(1, SlashingOffense::InconsistentMpcShare)
            .unwrap();
        reg_h14.records.get_mut(&1).unwrap().lifecycle =
            ValidatorLifecycle::Jailed { slashed_epoch: 0 };
        // Forged signature (signed by V2 instead of V1) MUST be rejected!
        let mut bad_unjail = UnjailValidatorTx {
            chain_id: "vernam-r10".into(),
            validator_id: 1,
            top_up_amount: slash_v1.slashed_amount,
            epoch: 0,
            sig: ValidatorVoteSig {
                validator_id: 1,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        bad_unjail.sig = keys[1].sign_message(&bad_unjail.sign_bytes());
        assert!(
            reg_h14.unjail_validator(&bad_unjail, &auth, &mut tok_h14).is_err(),
            "H-14: forged UnjailValidatorTx MUST be rejected"
        );
        // Valid V1-signed UnjailValidatorTx demotes V1 to OuterPoolProbation (NOT ActiveCore)!
        let mut ok_unjail = bad_unjail;
        ok_unjail.sig = keys[0].sign_message(&ok_unjail.sign_bytes());
        reg_h14
            .unjail_validator(&ok_unjail, &auth, &mut tok_h14)
            .expect("H-14: valid signed UnjailValidatorTx must succeed");
        assert!(
            matches!(
                reg_h14.record(1).unwrap().lifecycle,
                ValidatorLifecycle::OuterPoolProbation { .. }
            ),
            "H-14: unjailed ActiveCore validator MUST re-enter OuterPoolProbation, NOT ActiveCore"
        );
        assert_eq!(
            tok_h14.vault(1).unwrap().status,
            crate::tokenomics::ValidatorStatus::Probation
        );

        // 2. M-08: Misaligned tokenomics epoch (`probation_end_epoch > epoch`) MUST NOT stall
        // `rotate_epoch_committee_with_tokenomics` or partially mutate `TokenomicsEngine`!
        let mut reg_m08 = reg.clone();
        let mut tok_m08 = tok.clone();
        // Advance tok_m08 to epoch 1 while reg_m08 is still at epoch 0, then bond V11.
        let _ = tok_m08.settle_epoch();
        let k11 = HashOtsValidatorKey::from_seed(11, [0xB1; 32]);
        auth.register_public_key(k11.public_key());
        let mut btx11 = BondValidatorTx {
            chain_id: "vernam-r10".into(),
            identity: make_identity(11, &k11),
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 0,
            sig: ValidatorVoteSig {
                validator_id: 11,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        btx11.sig = k11.sign_message(&btx11.sign_bytes());
        reg_m08.submit_bond_tx(&btx11, &auth, &mut tok_m08).unwrap();
        reg_m08
            .record_verified_pop(11, 0, PopTransportProvenance::Tier1EtsiQkd)
            .unwrap();
        let beacon_e1 = EpochBeaconOutput {
            epoch: 1,
            gamma: 42u128,
            qualified_validators: vec![1, 2, 3, 4],
            reconstructed_validators: Vec::new(),
            disqualified_validators: Vec::new(),
        };
        // Rotation to epoch 1 must succeed cleanly without stalling on V11's probation_end_epoch!
        let rot = reg_m08
            .rotate_epoch_committee_with_tokenomics(&beacon_e1, [0x22; 32], &mut tok_m08)
            .expect("M-08: misaligned probation_end_epoch must not stall epoch rotation");
        assert!(
            !rot.promoted_to_core.contains(&11),
            "M-08: V11 whose tokenomics probation has not elapsed must be skipped cleanly"
        );

        // 3. C-12 + H-15:
        //    (a) Forged height-0 `state_root` MUST be rejected (eliminates recovery-seed grinding).
        //    (b) Once checkpoint H=10 is anchored, rolling back to H=0 or H=5 MUST be rejected.
        //    (c) Shrinking reconstituted_committee to 4 when canonical maximal diverse size is 7
        //        MUST be rejected.
        //    (d) H-15: Jailed non-offender ActiveCore V1 MUST be transitioned out of ActiveCore
        //        during Glass-Break so `active_core_ids()` matches `reconstituted_committee`!
        let mut reg_gb = reg.clone();
        let mut tok_gb = tok.clone();

        // Build verified equivocation certs for V3, V4 (> f = 1 of 4).
        let eq_a = BlockHeader {
            shard_id: 0,
            height: 11,
            epoch: 0,
            view: 0,
            proposer_id: 3,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x11; 32],
            state_root: [0xA1; 32],
            validator_set_root: [0x33; 32],
            nullifier_root: [0x44; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 11,
        };
        let mut eq_b = eq_a.clone();
        eq_b.state_root = [0xB2; 32];
        let mut certs = Vec::new();
        let mut fbr_keys = BTreeSet::new();
        for vid in [3u64, 4u64] {
            let eq = EquivocationProof {
                validator_id: vid,
                height: 11,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[(vid - 1) as usize]
                    .sign_message(&eq_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: eq_a.clone(),
                sig_b: keys[(vid - 1) as usize]
                    .sign_message(&eq_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: eq_b.clone(),
            };
            let c =
                crate::glass_break::UniversalFraudCert::from_verified_equivocation(0, &eq, &auth)
                    .unwrap();
            for k in c.canonical_offender_offense_keys() {
                fbr_keys.insert(k);
            }
            certs.push(c);
        }
        let fbr = crate::glass_break::compute_fraud_bundle_root(&fbr_keys);
        let fraud_ctx = crate::glass_break::UniversalFraudVerifyContext::default();

        // (a) C-12: Unanchored height-0 with grinded state_root MUST be rejected!
        let forged_cp0 = crate::safety_finality::SubjectiveCheckpoint {
            height: 0,
            header_hash: reg_gb.genesis_hash(),
            state_root: [0xDE; 32], // Forged / grinded state_root != genesis_state_root!
            validator_set_root: reg_gb.genesis_validator_set_root(),
        };
        let mut off_raw = Vec::new();
        for vid in [3u64, 4u64] {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let make_seed = |cp: &crate::safety_finality::SubjectiveCheckpoint| {
            crate::safety_finality::domain_digest_256(
                b"VRNM_GLASS_BREAK_V3",
                &[
                    &0u16.to_le_bytes(),
                    &0u64.to_le_bytes(),
                    &0u128.to_le_bytes(),
                    &cp.height.to_le_bytes(),
                    &cp.header_hash,
                    &cp.state_root,
                    &off_raw,
                ],
            )
        };
        let bad_cp0_plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: forged_cp0.clone(),
            slashed_offenders: vec![3, 4],
            reconstituted_committee: vec![1, 2, 5, 6],
            recovery_seed: make_seed(&forged_cp0),
            fraud_bundle_root: fbr,
        };
        let mut bad_cp0_hdr = bad_cp0_plan.build_genesis_header();
        let m0 = bad_cp0_hdr.sign_bytes();
        for &vid in &bad_cp0_plan.reconstituted_committee {
            bad_cp0_hdr
                .signatures
                .push(keys[(vid - 1) as usize].sign_message(&m0));
        }
        assert!(
            reg_gb
                .reconstitute_after_glass_break(
                    &bad_cp0_plan,
                    &bad_cp0_hdr,
                    &certs,
                    &fraud_ctx,
                    &auth,
                    &mut tok_gb,
                )
                .is_err(),
            "C-12: forged height-0 state_root MUST be rejected"
        );

        // (b) C-12: Anchor checkpoints at H=5 and H=10; rolling back to H=5 MUST be rejected!
        let cp5 = crate::safety_finality::SubjectiveCheckpoint {
            height: 5,
            header_hash: [0x55; 32],
            state_root: [0x56; 32],
            validator_set_root: [0x57; 32],
        };
        let cp10 = crate::safety_finality::SubjectiveCheckpoint {
            height: 10,
            header_hash: [0xAA; 32],
            state_root: [0xAB; 32],
            validator_set_root: [0xAC; 32],
        };
        reg_gb.record_safe_checkpoint(cp5.clone());
        reg_gb.record_safe_checkpoint(cp10.clone());

        let rollback_plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: cp5.clone(),
            slashed_offenders: vec![3, 4],
            reconstituted_committee: vec![1, 2, 5, 6],
            recovery_seed: make_seed(&cp5),
            fraud_bundle_root: fbr,
        };
        let mut rb_hdr = rollback_plan.build_genesis_header();
        let m_rb = rb_hdr.sign_bytes();
        for &vid in &rollback_plan.reconstituted_committee {
            rb_hdr
                .signatures
                .push(keys[(vid - 1) as usize].sign_message(&m_rb));
        }
        assert!(
            reg_gb
                .reconstitute_after_glass_break(
                    &rollback_plan,
                    &rb_hdr,
                    &certs,
                    &fraud_ctx,
                    &auth,
                    &mut tok_gb,
                )
                .is_err(),
            "C-12: historical checkpoint rollback to H=5 when latest is H=10 MUST be rejected"
        );

        // (c) & (d): Jail ActiveCore V1 mid-epoch in TokenomicsEngine (H-15) while V1's registry
        // record is still ActiveCore! Eligible pool is now {2 (core), 5, 6, 7, 8, 9, 10} = 7
        // diverse candidates -> canonical maximal committee size is 7 (all of {2, 5, 6, 7, 8, 9, 10})!
        let _ = tok_gb
            .slash_validator(1, SlashingOffense::InconsistentMpcShare)
            .unwrap();
        let seed10 = make_seed(&cp10);

        // C-12: Trying to shrink committee to size 4 when canonical maximal size is 7 MUST fail!
        let shrunk_plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: cp10.clone(),
            slashed_offenders: vec![3, 4],
            reconstituted_committee: vec![2, 5, 6, 7],
            recovery_seed: seed10,
            fraud_bundle_root: fbr,
        };
        let mut sh_hdr = shrunk_plan.build_genesis_header();
        let m_sh = sh_hdr.sign_bytes();
        for &vid in &shrunk_plan.reconstituted_committee {
            sh_hdr
                .signatures
                .push(keys[(vid - 1) as usize].sign_message(&m_sh));
        }
        assert!(
            reg_gb
                .reconstitute_after_glass_break(
                    &shrunk_plan,
                    &sh_hdr,
                    &certs,
                    &fraud_ctx,
                    &auth,
                    &mut tok_gb,
                )
                .is_err(),
            "C-12: shrinking committee size below canonical maximal diverse size MUST be rejected"
        );

        // Canonical maximal diverse committee of size 7: {2, 5, 6, 7, 8, 9, 10} (all 7 eligible!).
        let canonical_7 = vec![2u64, 5, 6, 7, 8, 9, 10];
        let full_plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: cp10,
            slashed_offenders: vec![3, 4],
            reconstituted_committee: canonical_7.clone(),
            recovery_seed: seed10,
            fraud_bundle_root: fbr,
        };
        let mut full_hdr = full_plan.build_genesis_header();
        let m_full = full_hdr.sign_bytes();
        for &vid in &canonical_7 {
            full_hdr
                .signatures
                .push(keys[(vid - 1) as usize].sign_message(&m_full));
        }
        let activated = reg_gb
            .reconstitute_after_glass_break(
                &full_plan,
                &full_hdr,
                &certs,
                &fraud_ctx,
                &auth,
                &mut tok_gb,
            )
            .expect("C-12 & H-15: canonical maximal reconstitution must succeed");
        assert_eq!(activated, canonical_7);
        assert_eq!(
            reg_gb.active_core_ids(),
            canonical_7,
            "H-15: jailed non-offender V1 MUST be transitioned out of ActiveCore (no committee split!)"
        );
        assert!(
            matches!(
                reg_gb.record(1).unwrap().lifecycle,
                ValidatorLifecycle::Jailed { .. }
            ),
            "H-15: jailed V1 lifecycle must be synced to Jailed"
        );
    }

    #[test]
    fn test_r11_h03_h05_l04_registry_diversity_shrink_offline_sync_and_shard_isolation() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for i in 1..=12u64 {
            let mut seed = [0u8; 32];
            seed[0..8].copy_from_slice(&i.to_le_bytes());
            seed[8] = 0x77;
            let k = HashOtsValidatorKey::from_seed_with_height(i, seed, 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        // H-03: N = 10 committee (f = 3) with valid 4D diversity:
        // 3 Linux (1,2,3), 3 FreeBSD (4,5,6), 2 OpenBSD (7,8), 2 macOS (9,10) and ZERO Outer Pool backups.
        // 4 colluding validators (1 per OS: 1, 4, 7, 9) equivocate -> 6 honest survivors (2L, 2F, 1O, 1M).
        // canonical_set shrinks to size 4 (1L, 1F, 1O, 1M), and the 2 overflowed honest survivors
        // MUST be cleanly demoted to OuterPoolProbation with bond intact instead of deadlocking!
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(5_000_000 * VERN_PER_VRNM).unwrap();
        let mut genesis_ids = Vec::new();
        let os_slots = [0usize, 0, 0, 1, 1, 1, 2, 2, 3, 3];
        for (idx, &os_idx) in os_slots.iter().enumerate() {
            let vid = (idx + 1) as u64;
            let mut d = diverse_profile(os_idx);
            d.asn = 65_100 + idx as u32;
            d.geo_cell_id = idx as u16;
            let mut ident = make_identity(vid, &keys[idx]);
            ident.diversity = d;
            genesis_ids.push(ident);
        }
        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-mainnet-1".to_string(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: genesis_ids,
                diversity_policy: QuorumDiversityPolicy::default(),
                bond_policy: CoreBondPolicy::default(),
                max_core_seats: 10,
                allow_simulated_pop: true,
            },
            &mut tok,
        )
        .unwrap();

        let empty_merkle = crate::state_validity::compute_merkle_root::<
            crate::protocol_bridge::Sha3StateHash256,
        >(&[]);
        let genesis_cp = crate::safety_finality::SubjectiveCheckpoint {
            height: 0,
            header_hash: reg.genesis_hash(),
            state_root: crate::state_validity::bind_state_and_supply_root(
                &empty_merkle,
                &crate::state_validity::SupplySnapshot::default(),
            ),
            validator_set_root: reg.validator_set_root(),
        };

        let mut coord = reg.new_glass_break_coordinator(genesis_cp).unwrap();
        let mut certs = Vec::new();
        for &evil in &[1u64, 4, 7, 9] {
            let k = &keys[(evil - 1) as usize];
            let mut ha = BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: 0,
                view: 0,
                proposer_id: evil,
                prev_header_hash: crate::safety_finality::GENESIS_HEADER_HASH,
                tx_root: [0x11; 32],
                state_root: [0x22; 32],
                validator_set_root: [0x33; 32],
                nullifier_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 1,
            };
            let mut hb = ha.clone();
            hb.state_root = [0x99; 32];
            ha.tx_root = [0xAA; 32];
            let eq = EquivocationProof {
                validator_id: evil,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: k.sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: k.sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            let cert =
                crate::glass_break::UniversalFraudCert::from_verified_equivocation(0, &eq, &auth)
                    .unwrap();
            let mut tok_coord = tok.clone();
            coord.ingest_fraud_cert(cert.clone(), &auth, &mut tok_coord).unwrap();
            certs.push(cert);
        }
        assert!(coord.is_frozen());

        let cands = reg.recovery_candidates(&tok);
        let plan = coord.propose_reconstitution(&cands, 10).unwrap();
        assert_eq!(
            plan.reconstituted_committee.len(),
            4,
            "H-03: 6 survivors (2L, 2F, 1O, 1M) must shrink cleanly to diverse size-4 committee"
        );
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &plan.reconstituted_committee {
            rec_hdr
                .signatures
                .push(keys[(vid - 1) as usize].sign_message(&rmsg));
        }
        let fraud_ctx = crate::glass_break::UniversalFraudVerifyContext::default();
        let activated = reg
            .reconstitute_after_glass_break(&plan, &rec_hdr, &certs, &fraud_ctx, &auth, &mut tok)
            .expect("H-03: diversity-shrunk N>=7 reconstitution MUST NOT deadlock");
        assert_eq!(activated, plan.reconstituted_committee);
        assert_eq!(reg.active_core_ids(), plan.reconstituted_committee);
        // The 2 overflowed honest survivors MUST be in OuterPoolProbation with full bond preserved!
        let mut demoted_honest = 0usize;
        for &vid in &[2u64, 3, 5, 6, 8, 10] {
            if !activated.contains(&vid) {
                demoted_honest += 1;
                let rec = reg.record(vid).unwrap();
                assert!(
                    matches!(rec.lifecycle, ValidatorLifecycle::OuterPoolProbation { .. }),
                    "H-03: overflowed honest survivor {vid} must demote cleanly to OuterPoolProbation"
                );
                assert_eq!(rec.bond_locked, tok.config().required_bond);
            }
        }
        assert_eq!(demoted_honest, 2);

        // L-04: apply_equivocation_proof MUST reject a proof from a different shard_id (shard 1 != 0)!
        let victim = activated[0];
        let vk = &keys[(victim - 1) as usize];
        let mut ha_s1 = BlockHeader {
            shard_id: 1,
            height: 2,
            epoch: 1,
            view: 0,
            proposer_id: victim,
            prev_header_hash: [0x11; 32],
            tx_root: [0x21; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x23; 32],
            nullifier_root: [0x24; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 2,
        };
        let mut hb_s1 = ha_s1.clone();
        hb_s1.state_root = [0xEE; 32];
        ha_s1.tx_root = [0xFF; 32];
        let eq_s1 = EquivocationProof {
            validator_id: victim,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: vk.sign_message(&ha_s1.vote_sign_bytes(VotePhase::Commit)),
            header_a: ha_s1,
            sig_b: vk.sign_message(&hb_s1.vote_sign_bytes(VotePhase::Commit)),
            header_b: hb_s1,
        };
        assert!(
            reg.apply_equivocation_proof(&eq_s1, &auth, &mut tok).is_err(),
            "L-04: cross-shard EquivocationProof MUST be rejected by apply_equivocation_proof"
        );

        // H-05: ExtendedDowntime slashing sets ValidatorStatus::Offline in TokenomicsEngine;
        // rotate_epoch_committee_with_tokenomics MUST sync BOTH ActiveCore and OuterPoolProbation
        // Offline validators to Jailed with updated bond_locked so unjail_validator() works!
        let down_core = activated[0];
        let down_outer = [2u64, 3, 5, 6, 8, 10]
            .into_iter()
            .find(|v| !activated.contains(v))
            .unwrap();
        let rcpt_core = tok
            .slash_validator(down_core, SlashingOffense::ExtendedDowntime)
            .unwrap();
        let rcpt_outer = tok
            .slash_validator(down_outer, SlashingOffense::ExtendedDowntime)
            .unwrap();
        assert_eq!(rcpt_core.new_status, crate::tokenomics::ValidatorStatus::Offline);
        assert_eq!(rcpt_outer.new_status, crate::tokenomics::ValidatorStatus::Offline);

        let next_ep = reg.current_epoch() + 1;
        let beacon = EpochBeaconOutput {
            epoch: next_ep,
            gamma: 0xBEEF,
            qualified_validators: vec![0, 1, 2, 3],
            reconstructed_validators: vec![0, 1, 2, 3],
            disqualified_validators: Vec::new(),
        };
        reg.rotate_epoch_committee_with_tokenomics(&beacon, [0x42; 32], &mut tok)
            .unwrap();
        assert!(
            matches!(
                reg.record(down_core).unwrap().lifecycle,
                ValidatorLifecycle::Jailed { .. }
            ),
            "H-05: ExtendedDowntime ActiveCore validator MUST transition to Jailed"
        );
        assert_eq!(reg.record(down_core).unwrap().bond_locked, rcpt_core.remaining_bond);
        assert!(
            matches!(
                reg.record(down_outer).unwrap().lifecycle,
                ValidatorLifecycle::Jailed { .. }
            ),
            "H-05: ExtendedDowntime OuterPoolProbation validator MUST transition to Jailed"
        );
        assert_eq!(reg.record(down_outer).unwrap().bond_locked, rcpt_outer.remaining_bond);

        // Unjailing the downtime-slashed validator via top-up now succeeds cleanly!
        let top_up = tok.config().required_bond - rcpt_core.remaining_bond;
        let mut unjail_tx = UnjailValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            epoch: reg.current_epoch(),
            validator_id: down_core,
            top_up_amount: top_up,
            sig: keys[(down_core - 1) as usize].sign_message(&[0u8]),
        };
        unjail_tx.sig = keys[(down_core - 1) as usize].sign_message(&unjail_tx.sign_bytes());
        reg.unjail_validator(&unjail_tx, &auth, &mut tok)
            .expect("H-05: downtime-slashed validator MUST recover via unjail_validator");
        assert!(matches!(
            reg.record(down_core).unwrap().lifecycle,
            ValidatorLifecycle::OuterPoolProbation { .. }
        ));
    }

    #[test]
    fn test_r12_c04_h02_h03_h05_m03_reconstitution_adversarial_regressions() {
        use crate::glass_break::{
            RecoveryCommitteePlan, UniversalFraudCert, UniversalFraudVerifyContext,
            compute_fraud_bundle_root,
        };
        use crate::ots_sig::OtsSecretSeed;
        use crate::ots_wal::OtsKeystoreWal;
        use crate::protocol_bridge::WotsConsensusAuthVerifier;
        use crate::safety_finality::{EquivocationProof, SubjectiveCheckpoint, domain_digest_256};

        // Setup N = 7 ActiveCore ({1..=7}) + 6 OuterPool ({8..=13}) + 7 more OuterPool ({14..=20}) for recovery #2.
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 1..=20u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 140) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(2_000_000 * VERN_PER_VRNM).unwrap();
        let genesis_ids: Vec<ValidatorIdentity> = (1..=7u64)
            .map(|id| make_identity(id, &keys[(id - 1) as usize]))
            .collect();
        let mut policy = CoreBondPolicy::default();
        policy.outer_pool_probation_epochs = 1;
        policy.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);
        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-mainnet-1".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: genesis_ids,
                bond_policy: policy,
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: true,
                max_core_seats: 10,
            },
            &mut tok,
        )
        .unwrap();

        // Bond OuterPool validators 8..=20 and give them verified PoP credit.
        for id in 8..=20u64 {
            let ident = make_identity(id, &keys[(id - 1) as usize]);
            let mut btx = BondValidatorTx {
                chain_id: "vernam-mainnet-1".to_string(),
                identity: ident,
                bond_amount: DEFAULT_REQUIRED_BOND,
                epoch: 0,
                sig: keys[(id - 1) as usize].sign_message(&[0u8]),
            };
            btx.sig = keys[(id - 1) as usize].sign_message(&btx.sign_bytes());
            reg.submit_bond_tx(&btx, &auth, &mut tok).unwrap();
            reg.record_verified_pop(id, 0, PopTransportProvenance::SimulatedDevnet)
                .unwrap();
        }
        let cp0 = SubjectiveCheckpoint {
            height: 0,
            header_hash: reg.genesis_hash(),
            state_root: reg.genesis_state_root(),
            validator_set_root: reg.genesis_validator_set_root(),
        };
        let beacon_gamma = 0xCAFE_BABEu128;
        reg.set_epoch_beacon_gamma(beacon_gamma);

        // Helper to build equivocation UniversalFraudCert at height/epoch.
        let make_eq = |vid: u64, height: u64, epoch: u64, salt: u8, keys: &[HashOtsValidatorKey], auth: &ValidatorAuthRegistry| {
            let h_a = BlockHeader {
                shard_id: 0,
                height,
                epoch,
                view: 0,
                proposer_id: vid,
                prev_header_hash: GENESIS_HEADER_HASH,
                tx_root: [salt; 32],
                state_root: [0x22; 32],
                validator_set_root: [0x33; 32],
                nullifier_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 100 + height,
            };
            let mut h_b = h_a.clone();
            h_b.tx_root = [salt.wrapping_add(1); 32];
            let eq = EquivocationProof {
                validator_id: vid,
                height,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[(vid - 1) as usize].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a,
                sig_b: keys[(vid - 1) as usize].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b,
            };
            UniversalFraudCert::from_verified_equivocation(0, &eq, auth).unwrap()
        };

        // Cartel {1..=6}: {1,2,3} equivocate (> f = 2), {4,5,6} stay silent, {7} is lone honest Core survivor!
        let c1a = make_eq(1, 1, 0, 0x10, &keys, &auth);
        let c1b = make_eq(1, 2, 0, 0x12, &keys, &auth); // Extra cert on Partition B for H-02!
        let c2 = make_eq(2, 1, 0, 0x20, &keys, &auth);
        let c3 = make_eq(3, 1, 0, 0x30, &keys, &auth);
        let certs_a = vec![c1a.clone(), c2.clone(), c3.clone()];
        let certs_b = vec![c1a, c1b, c2, c3];
        let mut keys_a = BTreeSet::new();
        for c in &certs_a {
            for k in c.canonical_offender_offense_keys() {
                keys_a.insert(k);
            }
        }
        let mut keys_b = BTreeSet::new();
        for c in &certs_b {
            for k in c.canonical_offender_offense_keys() {
                keys_b.insert(k);
            }
        }
        let fbr_a = compute_fraud_bundle_root(&keys_a);
        let fbr_b = compute_fraud_bundle_root(&keys_b);
        assert_ne!(fbr_a, fbr_b);

        let mut off_raw = Vec::new();
        for vid in [1u64, 2, 3] {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let seed1 = domain_digest_256(
            b"VRNM_GLASS_BREAK_V3",
            &[
                &0u16.to_le_bytes()[..],
                &0u64.to_le_bytes()[..],
                &beacon_gamma.to_le_bytes()[..],
                &cp0.height.to_le_bytes()[..],
                &cp0.header_hash[..],
                &cp0.state_root[..],
                &off_raw[..],
            ],
        );
        // Compute canonical 10-validator committee matching VRNM_GB_RANK_V1 (4 survivors + top 6 OuterPool).
        let mut outer_ranked: Vec<u64> = (8..=20u64).collect();
        outer_ranked.sort_by_key(|&vid| {
            domain_digest_256(b"VRNM_GB_RANK_V1", &[&seed1[..], &vid.to_le_bytes()[..]])
        });
        let mut chosen1: Vec<u64> = vec![4, 5, 6, 7];
        chosen1.extend_from_slice(&outer_ranked[..6]);
        chosen1.sort_unstable();

        let plan_a = RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: cp0.clone(),
            slashed_offenders: vec![1, 2, 3],
            reconstituted_committee: chosen1.clone(),
            recovery_seed: seed1,
            fraud_bundle_root: fbr_a,
        };
        let plan_b = RecoveryCommitteePlan {
            fraud_bundle_root: fbr_b,
            ..plan_a.clone()
        };

        // Partition A signs header_A with ONLY 1 honest Core survivor ({7}) + 6 OuterPool = 7 >= quorum(10)=7!
        // (Silent cartel {4, 5, 6} refuse to sign; old div_ceil(2) = 2 deadlocked!)
        let mut header_a = plan_a.build_genesis_header();
        let msg_a = header_a.sign_bytes();
        let mut signers_7: Vec<u64> = vec![7];
        signers_7.extend_from_slice(&outer_ranked[..6]);
        for &vid in &signers_7 {
            header_a
                .signatures
                .push(keys[(vid - 1) as usize].sign_message(&msg_a));
        }
        let fraud_ctx = UniversalFraudVerifyContext::default();

        // R12 M-03: Duplicate signer or oversized signatures MUST be rejected!
        let mut dup_hdr = header_a.clone();
        dup_hdr.signatures.push(dup_hdr.signatures[0].clone());
        assert!(
            reg.clone()
                .reconstitute_after_glass_break(&plan_a, &dup_hdr, &certs_a, &fraud_ctx, &auth, &mut tok.clone())
                .is_err(),
            "R12 M-03: duplicate signer in RecoveryGenesisHeader MUST be rejected"
        );
        let mut bloated_hdr = header_a.clone();
        while bloated_hdr.signatures.len() <= chosen1.len() {
            bloated_hdr.signatures.push(keys[0].sign_message(&msg_a));
        }
        assert!(
            reg.clone()
                .reconstitute_after_glass_break(&plan_a, &bloated_hdr, &certs_a, &fraud_ctx, &auth, &mut tok.clone())
                .is_err(),
            "R12 M-03: RecoveryGenesisHeader with signatures.len() > target_set.len() MUST be rejected"
        );

        // R12 C-04 + H-02: Partition B receives header_A (fbr_A) while holding plan_B + certs_B (fbr_B != fbr_A),
        // with only 1 surviving honest Core endorsement ({7}) -> MUST SUCCEED cleanly!
        let mut reg_r1 = reg.clone();
        let mut tok_r1 = tok.clone();
        let act1 = reg_r1
            .reconstitute_after_glass_break(&plan_b, &header_a, &certs_b, &fraud_ctx, &auth, &mut tok_r1)
            .expect("R12 C-04 + H-02: 1 honest Core survivor + cross-partition fbr MUST succeed");
        assert_eq!(act1, chosen1);

        // R12 H-05: Consecutive Glass-Break recovery #2 immediately after recovery #1 (anchored to
        // `header_a.to_subjective_checkpoint()`, with ZERO new blocks finalized) MUST SUCCEED!
        let rec_cp1 = header_a.to_subjective_checkpoint();
        // Slash 4 members of chosen1 (> f = 3 for N = 10): {4, 5, 6, 7}.
        let mut certs2 = Vec::new();
        let mut keys2 = BTreeSet::new();
        for &evil in &[4u64, 5, 6, 7] {
            let c = make_eq(evil, 1, 1, (0x60 + evil) as u8, &keys, &auth);
            for k in c.canonical_offender_offense_keys() {
                keys2.insert(k);
            }
            certs2.push(c);
        }
        let mut off_raw2 = Vec::new();
        for vid in [4u64, 5, 6, 7] {
            off_raw2.extend_from_slice(&vid.to_le_bytes());
        }
        let seed2 = domain_digest_256(
            b"VRNM_GLASS_BREAK_V3",
            &[
                &0u16.to_le_bytes()[..],
                &1u64.to_le_bytes()[..],
                &beacon_gamma.to_le_bytes()[..],
                &rec_cp1.height.to_le_bytes()[..],
                &rec_cp1.header_hash[..],
                &rec_cp1.state_root[..],
                &off_raw2[..],
            ],
        );
        let mut remaining_outer: Vec<u64> = outer_ranked[6..].to_vec();
        remaining_outer.sort_by_key(|&vid| {
            domain_digest_256(b"VRNM_GB_RANK_V1", &[&seed2[..], &vid.to_le_bytes()[..]])
        });
        let mut chosen2: Vec<u64> = outer_ranked[..6].to_vec();
        chosen2.extend_from_slice(&remaining_outer[..4]);
        chosen2.sort_unstable();
        let plan2 = RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 1,
            recovery_epoch: 2,
            last_safe_checkpoint: rec_cp1,
            slashed_offenders: vec![4, 5, 6, 7],
            reconstituted_committee: chosen2.clone(),
            recovery_seed: seed2,
            fraud_bundle_root: compute_fraud_bundle_root(&keys2),
        };
        let mut hdr2 = plan2.build_genesis_header();
        let msg2 = hdr2.sign_bytes();
        for &vid in &chosen2[..7] {
            hdr2.signatures
                .push(keys[(vid - 1) as usize].sign_message(&msg2));
        }
        let act2 = reg_r1
            .reconstitute_after_glass_break(&plan2, &hdr2, &certs2, &fraud_ctx, &auth, &mut tok_r1)
            .expect("R12 H-05: consecutive Glass-Break recovery #2 MUST succeed without checkpoint deadlock");
        assert_eq!(act2, chosen2);

        // R12 H-03: Hybrid-Dual WotsConsensusAuthVerifier (require_hybrid_dual = true, ZERO local
        // IT shares) MUST allow submit_bond_tx and submit_unbond_tx cleanly!
        let tmp = std::env::temp_dir().join("vernam_r12_h03_reg");
        let _ = std::fs::remove_dir_all(&tmp);
        let mut wots_auth = WotsConsensusAuthVerifier::new(1);
        wots_auth.require_hybrid_dual = true;
        let mut wals = BTreeMap::new();
        for vid in 1..=5u64 {
            let d = tmp.join(format!("v{vid}"));
            let mut seed = [0u8; 32];
            seed[0] = (vid + 50) as u8;
            let wal = OtsKeystoreWal::create_from_seed_with_kdf(
                &d,
                OtsSecretSeed::from_master_seed(&seed),
                crate::address::Network::Mainnet,
                4,
                None,
                0,
            )
            .unwrap();
            wots_auth.register_validator(vid, wal.public_key().clone());
            wals.insert(vid, wal);
        }
        let mut tok_hd = TokenomicsEngine::with_defaults();
        tok_hd.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        let gen_hd: Vec<ValidatorIdentity> = (1..=4u64)
            .map(|id| ValidatorIdentity {
                validator_id: id,
                node_id: derive_node_id(b"validator", id),
                ots_merkle_root: wals[&id].public_key().root,
                uss_commitment: None,
                diversity: diverse_profile((id - 1) as usize),
            })
            .collect();
        let mut policy_hd = CoreBondPolicy::default();
        policy_hd.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);
        let mut reg_hd = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-mainnet-1".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: gen_hd,
                bond_policy: policy_hd,
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: true,
                max_core_seats: 8,
            },
            &mut tok_hd,
        )
        .unwrap();
        let id5 = ValidatorIdentity {
            validator_id: 5,
            node_id: derive_node_id(b"validator", 5),
            ots_merkle_root: wals[&5].public_key().root,
            uss_commitment: None,
            diversity: diverse_profile(4),
        };
        let mut btx5 = BondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            identity: id5,
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 0,
            sig: WotsConsensusAuthVerifier::sign_vote_wots(wals.get_mut(&5).unwrap(), 5, 1, &[0u8]).unwrap(),
        };
        btx5.sig = WotsConsensusAuthVerifier::sign_vote_wots(wals.get_mut(&5).unwrap(), 5, 1, &btx5.sign_bytes()).unwrap();
        reg_hd
            .submit_bond_tx(&btx5, &wots_auth, &mut tok_hd)
            .expect("R12 H-03: Hybrid-Dual submit_bond_tx MUST succeed without pairwise IT shares");

        let mut utx5 = UnbondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            validator_id: 5,
            epoch: 0,
            sig: WotsConsensusAuthVerifier::sign_vote_wots(wals.get_mut(&5).unwrap(), 5, 1, &[0u8]).unwrap(),
        };
        utx5.sig = WotsConsensusAuthVerifier::sign_vote_wots(wals.get_mut(&5).unwrap(), 5, 1, &utx5.sign_bytes()).unwrap();
        reg_hd
            .submit_unbond_tx(&utx5, &wots_auth, &mut tok_hd)
            .expect("R12 H-03: Hybrid-Dual submit_unbond_tx MUST succeed without pairwise IT shares");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_r13_crit16_and_high12_post_recovery_equivocation_and_unbond_shrink_recovery() {
        use crate::glass_break::{GlassBreakCoordinator, UniversalFraudCert, UniversalFraudVerifyContext};
        use crate::safety_finality::{BlockHeader, EquivocationProof, SubjectiveCheckpoint, VotePhase};

        // 1. HIGH-12: Start with N = 7 (3k + 1, f = 2) ActiveCore validators + 3 OuterPool candidates.
        //    Cleanly unbond validator 7 via submit_unbond_tx (7 -> 6, lowering f from 2 to 1),
        //    then prove 2 (> 1, <= 2) active offenders equivocating and reconstitute!
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = BTreeMap::new();
        for vid in 1..=10u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 60) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }
        let gen_vals: Vec<ValidatorIdentity> = (1..=7u64)
            .map(|id| ValidatorIdentity {
                validator_id: id,
                node_id: derive_node_id(b"r13_val", id),
                ots_merkle_root: keys[&id].public_key().key_root(),
                uss_commitment: None,
                diversity: diverse_profile((id - 1) as usize),
            })
            .collect();
        let mut bond_policy = CoreBondPolicy::default();
        bond_policy.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);
        bond_policy.outer_pool_probation_epochs = 1;
        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-r13-test".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: gen_vals,
                bond_policy: bond_policy.clone(),
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: true,
                max_core_seats: 10,
            },
            &mut tok,
        )
        .unwrap();

        // Bond OuterPool candidates 8, 9, 10 with 1 verified PoP epoch each.
        for vid in 8..=10u64 {
            let ident = ValidatorIdentity {
                validator_id: vid,
                node_id: derive_node_id(b"r13_val", vid),
                ots_merkle_root: keys[&vid].public_key().key_root(),
                uss_commitment: None,
                diversity: diverse_profile((vid - 1) as usize),
            };
            let mut btx = BondValidatorTx {
                chain_id: "vernam-r13-test".into(),
                identity: ident,
                bond_amount: DEFAULT_REQUIRED_BOND,
                epoch: 0,
                sig: keys[&vid].sign_message(&[0u8]),
            };
            btx.sig = keys[&vid].sign_message(&btx.sign_bytes());
            reg.submit_bond_tx(&btx, &auth, &mut tok).unwrap();
            reg.record_verified_pop(vid, 0, PopTransportProvenance::SimulatedDevnet)
                .unwrap();
        }

        // Voluntarily unbond ActiveCore validator 7 (7 -> 6, f drops from 2 to 1).
        let mut utx7 = UnbondValidatorTx {
            chain_id: "vernam-r13-test".into(),
            validator_id: 7,
            epoch: 0,
            sig: keys[&7].sign_message(&[0u8]),
        };
        utx7.sig = keys[&7].sign_message(&utx7.sign_bytes());
        reg.submit_unbond_tx(&utx7, &auth, &mut tok).unwrap();
        assert_eq!(reg.active_core_ids(), vec![1, 2, 3, 4, 5, 6]);

        // Anchor checkpoint at height 1.
        let cp1 = SubjectiveCheckpoint {
            height: 1,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: reg.validator_set_root(),
        };
        reg.record_safe_checkpoint(cp1.clone());

        let mut gb = GlassBreakCoordinator::new_with_bond_policy(
            0,
            0,
            reg.active_core_ids(),
            cp1.clone(),
            QuorumDiversityPolicy::default(),
            &bond_policy,
        )
        .unwrap();

        // Honest survivors {1, 2, 3, 4} legitimately vote on pre-recovery block (height 2, epoch 0).
        let pre_h2 = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 0,
            view: 0,
            proposer_id: 1,
            prev_header_hash: cp1.header_hash,
            tx_root: [0xA0; 32],
            state_root: [0xB0; 32],
            validator_set_root: cp1.validator_set_root,
            nullifier_root: [0xC0; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 100,
        };
        let pre_msg = pre_h2.vote_sign_bytes(VotePhase::Commit);
        let survivor1_pre_sig = keys[&1].sign_message(&pre_msg);

        // Cartel {5, 6} (2 > f=1 for active size 6!) equivocate at height 2, epoch 0.
        let mut evil_h2 = pre_h2.clone();
        evil_h2.tx_root = [0xEE; 32];
        let evil_msg = evil_h2.vote_sign_bytes(VotePhase::Commit);
        let mut tok_gb = tok.clone();
        let mut fraud_certs = Vec::new();
        for &evil in &[5u64, 6u64] {
            let eq = EquivocationProof {
                validator_id: evil,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                header_a: pre_h2.clone(),
                sig_a: keys[&evil].sign_message(&pre_msg),
                header_b: evil_h2.clone(),
                sig_b: keys[&evil].sign_message(&evil_msg),
            };
            let cert = UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap();
            gb.ingest_fraud_cert(cert.clone(), &auth, &mut tok_gb).unwrap();
            fraud_certs.push(cert);
        }
        assert!(gb.is_frozen(), "HIGH-12: 2 offenders > f=1 MUST freeze 6-validator shard");

        let candidates = reg.recovery_candidates(&tok);
        let plan = gb.propose_reconstitution(&candidates, 10).unwrap();
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &plan.reconstituted_committee {
            rec_hdr.signatures.push(keys[&vid].sign_message(&rmsg));
        }
        gb.activate_recovery(rec_hdr.clone(), &auth).unwrap();

        let fraud_ctx = UniversalFraudVerifyContext::default();
        let activated = reg
            .reconstitute_after_glass_break(&plan, &rec_hdr, &fraud_certs, &fraud_ctx, &auth, &mut tok)
            .expect("HIGH-12: reconstitute_after_glass_break MUST succeed after 7 -> 6 unbond shrink");
        assert!(activated.contains(&1));
        assert_eq!(reg.current_epoch(), 1);
        assert_eq!(reg.recovery_boundaries(), &[(1, 1)]);

        // 2. CRIT-16: Honest surviving Core validator 1 now votes on post-recovery block
        //    (height 2, epoch 1, view 0). Zero-stake attacker pairs survivor 1's valid pre-recovery
        //    (epoch 0) and post-recovery (epoch 1) votes into an EquivocationProof -> MUST BE REJECTED!
        let rec_cp = rec_hdr.to_subjective_checkpoint();
        let post_h2 = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 1,
            view: 0,
            proposer_id: 1,
            prev_header_hash: rec_cp.header_hash,
            tx_root: [0xD0; 32],
            state_root: [0xE0; 32],
            validator_set_root: reg.validator_set_root(),
            nullifier_root: [0xF0; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 200,
        };
        let post_msg = post_h2.vote_sign_bytes(VotePhase::Commit);
        let survivor1_post_sig = keys[&1].sign_message(&post_msg);
        let cross_epoch_eq = EquivocationProof {
            validator_id: 1,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: Some(VotePhase::Commit),
            header_a: pre_h2,
            sig_a: survivor1_pre_sig,
            header_b: post_h2.clone(),
            sig_b: survivor1_post_sig,
        };
        assert!(
            matches!(
                reg.apply_equivocation_proof(&cross_epoch_eq, &auth, &mut tok),
                Err(RegistryError::FraudVerificationFailed(_))
            ),
            "CRIT-16: cross-epoch EquivocationProof straddling Glass-Break recovery MUST NOT slash honest survivor"
        );
        assert!(matches!(
            reg.record(1).unwrap().lifecycle,
            ValidatorLifecycle::ActiveCore { .. }
        ));
        assert!(reg.record(1).unwrap().bond_locked >= DEFAULT_REQUIRED_BOND);

        // Soundness: genuine same-epoch equivocation at height 2, epoch 1 IS STILL slashed!
        let mut post_h2_evil = post_h2.clone();
        post_h2_evil.tx_root = [0x99; 32];
        let post_evil_msg = post_h2_evil.vote_sign_bytes(VotePhase::Commit);
        let same_epoch_eq = EquivocationProof {
            validator_id: 2,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            header_a: post_h2,
            sig_a: keys[&2].sign_message(&post_msg),
            header_b: post_h2_evil,
            sig_b: keys[&2].sign_message(&post_evil_msg),
        };
        let slashed = reg
            .apply_equivocation_proof(&same_epoch_eq, &auth, &mut tok)
            .expect("genuine same-epoch equivocation MUST still slash");
        assert!(slashed > 0);
        assert!(matches!(
            reg.record(2).unwrap().lifecycle,
            ValidatorLifecycle::Ejected { .. }
        ));
    }

    #[test]
    fn test_r14_c06_h08_m04_unbond_deadlock_outsider_grinding_and_key_root_binding() {
        use crate::glass_break::{
            GlassBreakCoordinator, UniversalFraudCert, UniversalFraudVerifyContext,
        };
        use crate::safety_finality::{
            BlockHeader, EquivocationProof, GENESIS_HEADER_HASH, SubjectiveCheckpoint, VotePhase,
        };

        // 1. C-06 (N = 5, f = 1): Offenders {4, 5} equivocate (> f=1), then offender 5 voluntarily
        //    unbonds (5 -> 4). Reconstitution MUST STILL SUCCEED (no voluntary-unbond deadlock)!
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = BTreeMap::new();
        for vid in 1..=12u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 80) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }
        let gen_vals: Vec<ValidatorIdentity> = (1..=5u64)
            .map(|id| ValidatorIdentity {
                validator_id: id,
                node_id: derive_node_id(b"r14_c06_val", id),
                ots_merkle_root: keys[&id].public_key().key_root(),
                uss_commitment: None,
                diversity: diverse_profile((id - 1) as usize),
            })
            .collect();
        let mut bond_policy = CoreBondPolicy::default();
        bond_policy.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);
        bond_policy.outer_pool_probation_epochs = 1;
        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-r14-c06".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: gen_vals,
                bond_policy: bond_policy.clone(),
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: true,
                max_core_seats: 12,
            },
            &mut tok,
        )
        .unwrap();

        // M-04: Spoofed ots_merkle_root MUST be rejected by submit_bond_tx!
        let spoofed_ident = ValidatorIdentity {
            validator_id: 6,
            node_id: derive_node_id(b"r14_c06_val", 6),
            ots_merkle_root: [0xFE; 32], // does NOT match keys[&6].public_key().key_root()!
            uss_commitment: None,
            diversity: diverse_profile(5),
        };
        let mut bad_btx = BondValidatorTx {
            chain_id: "vernam-r14-c06".into(),
            identity: spoofed_ident,
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 0,
            sig: keys[&6].sign_message(&[0u8]),
        };
        bad_btx.sig = keys[&6].sign_message(&bad_btx.sign_bytes());
        assert!(
            reg.submit_bond_tx(&bad_btx, &auth, &mut tok).is_err(),
            "M-04: submit_bond_tx MUST reject spoofed ots_merkle_root mismatching verifier key root"
        );

        // Bond honest OuterPool candidates 6, 7, 8, 9 with exact verifier key roots.
        for vid in 6..=9u64 {
            let ident = ValidatorIdentity {
                validator_id: vid,
                node_id: derive_node_id(b"r14_c06_val", vid),
                ots_merkle_root: keys[&vid].public_key().key_root(),
                uss_commitment: None,
                diversity: diverse_profile((vid - 1) as usize),
            };
            let mut btx = BondValidatorTx {
                chain_id: "vernam-r14-c06".into(),
                identity: ident,
                bond_amount: DEFAULT_REQUIRED_BOND,
                epoch: 0,
                sig: keys[&vid].sign_message(&[0u8]),
            };
            btx.sig = keys[&vid].sign_message(&btx.sign_bytes());
            reg.submit_bond_tx(&btx, &auth, &mut tok).unwrap();
            reg.record_verified_pop(vid, 0, PopTransportProvenance::SimulatedDevnet)
                .unwrap();
        }

        // Offender 5 voluntarily unbonds in the same epoch after equivocating!
        let mut utx5 = UnbondValidatorTx {
            chain_id: "vernam-r14-c06".into(),
            validator_id: 5,
            epoch: 0,
            sig: keys[&5].sign_message(&[0u8]),
        };
        utx5.sig = keys[&5].sign_message(&utx5.sign_bytes());
        reg.submit_unbond_tx(&utx5, &auth, &mut tok).unwrap();

        let cp1 = SubjectiveCheckpoint {
            height: 1,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: reg.validator_set_root(),
        };
        reg.record_safe_checkpoint(cp1.clone());

        let make_eq_cert = |vid: u64, h: u64, salt: u8| {
            let ha = BlockHeader {
                shard_id: 0,
                height: h,
                epoch: 0,
                view: 0,
                proposer_id: vid,
                prev_header_hash: cp1.header_hash,
                tx_root: [salt; 32],
                state_root: [0x22; 32],
                validator_set_root: cp1.validator_set_root,
                nullifier_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 100 + h,
            };
            let mut hb = ha.clone();
            hb.tx_root = [salt.wrapping_add(1); 32];
            let eq = EquivocationProof {
                validator_id: vid,
                height: h,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[&vid].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: keys[&vid].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap()
        };

        let cert4 = make_eq_cert(4, 2, 0x40);
        let cert5 = make_eq_cert(5, 2, 0x50);
        // Build GlassBreak plan over the pre-unbond epoch committee {1, 2, 3, 4, 5}.
        let mut gb = GlassBreakCoordinator::new_with_bond_policy(
            0,
            0,
            vec![1, 2, 3, 4, 5],
            cp1.clone(),
            QuorumDiversityPolicy::default(),
            &bond_policy,
        )
        .unwrap();
        let mut tok_gb = tok.clone();
        gb.ingest_fraud_cert(cert4.clone(), &auth, &mut tok_gb)
            .unwrap();
        gb.ingest_fraud_cert(cert5.clone(), &auth, &mut tok_gb)
            .unwrap();
        let cands = reg.recovery_candidates(&tok);
        let plan = gb.propose_reconstitution(&cands, 12).unwrap();
        let mut rec_hdr = plan.build_genesis_header();
        let rec_msg = rec_hdr.sign_bytes();
        for &vid in &plan.reconstituted_committee {
            rec_hdr.signatures.push(keys[&vid].sign_message(&rec_msg));
        }

        // H-08: Injecting a non-core OuterPool/outsider fraud cert (vid = 9 or unregistered 12)
        // to grind recovery_seed MUST be rejected by reconstitute_after_glass_break!
        let cert_outsider = make_eq_cert(12, 2, 0xC0);
        let cert_outer = make_eq_cert(9, 2, 0x90);
        let fraud_ctx = UniversalFraudVerifyContext::default();
        assert!(
            reg.reconstitute_after_glass_break(
                &plan,
                &rec_hdr,
                &[cert4.clone(), cert5.clone(), cert_outsider],
                &fraud_ctx,
                &auth,
                &mut tok.clone(),
            )
            .is_err(),
            "H-08: unregistered outsider fraud cert MUST be rejected in reconstitute_after_glass_break"
        );
        assert!(
            reg.reconstitute_after_glass_break(
                &plan,
                &rec_hdr,
                &[cert4.clone(), cert5.clone(), cert_outer],
                &fraud_ctx,
                &auth,
                &mut tok.clone(),
            )
            .is_err(),
            "H-08: non-core OuterPool fraud cert MUST be rejected in reconstitute_after_glass_break"
        );

        // C-06: Clean reconstitution with {cert4, cert5} MUST SUCCEED even though offender 5 unbonded!
        let activated = reg
            .reconstitute_after_glass_break(
                &plan,
                &rec_hdr,
                &[cert4, cert5],
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .expect("C-06: voluntary unbond by equivocator 5 MUST NOT deadlock Glass-Break reconstitution");
        assert!(activated.len() >= 4);
        assert!(matches!(
            reg.record(4).unwrap().lifecycle,
            ValidatorLifecycle::Ejected { .. }
        ));
        assert!(matches!(
            reg.record(5).unwrap().lifecycle,
            ValidatorLifecycle::Ejected { .. }
        ));

        // H-08 (prior-epoch ejected): Replaying cert4 from epoch 0 in epoch 1 MUST be rejected!
        let _ = GENESIS_HEADER_HASH;
        let cert4_stale = make_eq_cert(4, 3, 0x44);
        assert!(
            reg.reconstitute_after_glass_break(
                &plan,
                &rec_hdr,
                &[cert4_stale],
                &fraud_ctx,
                &auth,
                &mut tok.clone(),
            )
            .is_err(),
            "H-08: already-ejected prior-epoch validator cert MUST be rejected"
        );
    }

    #[test]
    fn test_r15_low01_pop_lifecycle_guard_and_unjail_resets_pop_epochs() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = BTreeMap::new();
        for vid in 1..=6u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 170) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }
        let gen_vals: Vec<ValidatorIdentity> = (1..=6u64)
            .map(|id| ValidatorIdentity {
                validator_id: id,
                node_id: derive_node_id(b"r15_low01", id),
                ots_merkle_root: keys[&id].public_key().key_root(),
                uss_commitment: None,
                diversity: diverse_profile((id - 1) as usize),
            })
            .collect();
        let mut bond_policy = CoreBondPolicy::default();
        bond_policy.max_bond_per_seat = Some(DEFAULT_REQUIRED_BOND);
        bond_policy.outer_pool_probation_epochs = 2;
        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-r15-low01".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: gen_vals,
                bond_policy,
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: true,
                max_core_seats: 8,
            },
            &mut tok,
        )
        .unwrap();

        // Give validator 1 verified PoP credit in epoch 0 while ActiveCore.
        reg.record_verified_pop(1, 0, PopTransportProvenance::SimulatedDevnet)
            .unwrap();
        assert_eq!(reg.record(1).unwrap().verified_pop_epochs, 1);

        // Jail validator 1 via ExtendedDowntime + epoch sync (advances to epoch 1).
        let rcpt = tok
            .slash_validator(1, SlashingOffense::ExtendedDowntime)
            .unwrap();
        let beacon = EpochBeaconOutput {
            epoch: 1,
            gamma: 0xBEEF,
            qualified_validators: vec![2, 3, 4, 5],
            reconstructed_validators: vec![2, 3, 4, 5],
            disqualified_validators: Vec::new(),
        };
        reg.rotate_epoch_committee_with_tokenomics(&beacon, [0x42; 32], &mut tok)
            .unwrap();
        assert!(matches!(
            reg.record(1).unwrap().lifecycle,
            ValidatorLifecycle::Jailed { .. }
        ));

        // R15-LOW-01: Jailed validator MUST NOT accumulate verified_pop_epochs!
        assert!(
            reg.record_verified_pop(1, 1, PopTransportProvenance::SimulatedDevnet)
                .is_err(),
            "R15-LOW-01: Jailed validator MUST be rejected by record_verified_pop"
        );

        // Unbond validator 5 -> Unbonding validator MUST NOT accumulate verified_pop_epochs!
        let mut utx5 = UnbondValidatorTx {
            chain_id: "vernam-r15-low01".into(),
            validator_id: 5,
            epoch: 1,
            sig: keys[&5].sign_message(&[0u8]),
        };
        utx5.sig = keys[&5].sign_message(&utx5.sign_bytes());
        reg.submit_unbond_tx(&utx5, &auth, &mut tok).unwrap();
        assert!(
            reg.record_verified_pop(5, 1, PopTransportProvenance::SimulatedDevnet)
                .is_err(),
            "R15-LOW-01: Unbonding validator MUST be rejected by record_verified_pop"
        );

        // Unjail validator 1 -> verified_pop_epochs MUST reset to 0!
        let top_up = tok.config().required_bond - rcpt.remaining_bond;
        let mut unjail_tx = UnjailValidatorTx {
            chain_id: "vernam-r15-low01".into(),
            epoch: reg.current_epoch(),
            validator_id: 1,
            top_up_amount: top_up,
            sig: keys[&1].sign_message(&[0u8]),
        };
        unjail_tx.sig = keys[&1].sign_message(&unjail_tx.sign_bytes());
        reg.unjail_validator(&unjail_tx, &auth, &mut tok).unwrap();
        assert_eq!(
            reg.record(1).unwrap().verified_pop_epochs,
            0,
            "R15-LOW-01: unjail_validator MUST reset verified_pop_epochs to 0"
        );
    }

    #[test]
    fn test_r16_high03_high04_epoch_skip_bound_and_recovery_link_pairs_in_reconstitute() {
        use crate::glass_break::{
            GlassBreakCoordinator, RecoveryCandidate, RecoveryCommitteePlan, UniversalFraudCert,
            UniversalFraudVerifyContext,
        };
        use crate::safety_finality::{
            BlockHeader, EquivocationProof, GENESIS_HEADER_HASH, SubjectiveCheckpoint, VotePhase,
        };

        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = BTreeMap::new();
        for vid in 1..=10u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid as u8) + 81; 32], 6);
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }

        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(1_000_000 * VERN_PER_VRNM).unwrap();
        let prof = |i: usize| QuorumDiversityProfile {
            os_family: (i % 4) as u8,
            cpu_isa: (i % 4) as u8,
            compiler_lineage: (i % 4) as u8,
            asn: 65_300 + i as u32,
            geo_cell_id: (400 + i) as u16,
        };
        let gen_vals: Vec<ValidatorIdentity> = (1..=4u64)
            .map(|vid| ValidatorIdentity {
                validator_id: vid,
                node_id: derive_node_id(b"r16_high03_04", vid),
                ots_merkle_root: keys[&vid].public_key().key_root(),
                uss_commitment: None,
                diversity: prof(vid as usize),
            })
            .collect();
        let mut bond_policy = CoreBondPolicy::default();
        bond_policy.outer_pool_probation_epochs = 1;
        let bond_policy_ref = bond_policy.clone();
        let mut reg = ValidatorRegistry::from_genesis(
            GenesisConfig {
                chain_id: "vernam-r16-high03-04".into(),
                genesis_timestamp_secs: 1_700_000_000,
                genesis_validators: gen_vals,
                bond_policy,
                diversity_policy: QuorumDiversityPolicy::default(),
                allow_simulated_pop: true,
                max_core_seats: 16,
            },
            &mut tok,
        )
        .unwrap();

        // Admit outer pool validators 5..=10 with full demand-scaled bond and PoP epochs.
        for vid in 5..=10u64 {
            let req_bond = bond_policy_ref
                .demand_scaled_bond(tok.circulating_supply(), 4, (vid - 5) as usize)
                .unwrap()
                .max(tok.config().required_bond);
            let mut btx = BondValidatorTx {
                chain_id: "vernam-r16-high03-04".into(),
                identity: ValidatorIdentity {
                    validator_id: vid,
                    node_id: derive_node_id(b"r16_high03_04", vid),
                    ots_merkle_root: keys[&vid].public_key().key_root(),
                    uss_commitment: None,
                    diversity: prof(vid as usize),
                },
                bond_amount: req_bond,
                epoch: 0,
                sig: keys[&vid].sign_message(&[0u8]),
            };
            btx.sig = keys[&vid].sign_message(&btx.sign_bytes());
            reg.submit_bond_tx(&btx, &auth, &mut tok).unwrap();
            reg.record_verified_pop(vid, 0, PopTransportProvenance::SimulatedDevnet)
                .unwrap();
        }

        let make_eq = |vid: u64, height: u64, ep: u64, prev_a: [u8; 32], prev_b: [u8; 32], tag: u8| {
            let ha = BlockHeader {
                shard_id: 0,
                height,
                epoch: ep,
                view: 0,
                proposer_id: vid,
                prev_header_hash: prev_a,
                tx_root: [tag; 32],
                state_root: [0x11; 32],
                validator_set_root: [0x22; 32],
                nullifier_root: [0x33; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 1_000,
            };
            let mut hb = ha.clone();
            hb.prev_header_hash = prev_b;
            hb.tx_root = [tag ^ 0xFF; 32];
            let eq = EquivocationProof {
                validator_id: vid,
                height,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[&vid].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: keys[&vid].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap()
        };

        let genesis_cp = SubjectiveCheckpoint {
            height: 0,
            header_hash: reg.genesis_hash(),
            state_root: reg.genesis_state_root(),
            validator_set_root: reg.genesis_validator_set_root(),
        };

        // 1. HIGH-03: Byzantine offenders {3, 4} sign dummy conflicting headers at epoch = 1_000_000
        //    to jump current_epoch from 0 -> 1_000_001 -> MUST be rejected!
        let c3_far = make_eq(3, 1, 1_000_000, GENESIS_HEADER_HASH, GENESIS_HEADER_HASH, 0x10);
        let c4_far = make_eq(4, 1, 1_000_000, GENESIS_HEADER_HASH, GENESIS_HEADER_HASH, 0x20);
        let mut far_keys_set: BTreeSet<[u8; 32]> = BTreeSet::new();
        for c in [&c3_far, &c4_far] {
            for k in c.canonical_offender_offense_keys() {
                far_keys_set.insert(k);
            }
        }
        let far_bundle_root = {
            let mut h = crate::keccak::Sha3_256::new();
            h.update(b"VRNM_GB_FRAUD_BUNDLE_V3");
            h.update(&(far_keys_set.len() as u64).to_le_bytes());
            for k in &far_keys_set {
                h.update(k);
            }
            h.finalize()
        };
        let far_plan = RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1_000_001,
            last_safe_checkpoint: genesis_cp.clone(),
            slashed_offenders: vec![3, 4],
            reconstituted_committee: vec![1, 2, 5, 6],
            recovery_seed: [0xAA; 32],
            fraud_bundle_root: far_bundle_root,
        };
        let mut far_hdr = far_plan.build_genesis_header();
        let fmsg = far_hdr.sign_bytes();
        for &vid in &far_plan.reconstituted_committee {
            far_hdr.signatures.push(keys[&vid].sign_message(&fmsg));
        }
        let fraud_ctx = UniversalFraudVerifyContext {
            chain_id: 1,
            ..Default::default()
        };
        assert!(
            reg.reconstitute_after_glass_break(
                &far_plan,
                &far_hdr,
                &[c3_far, c4_far],
                &fraud_ctx,
                &auth,
                &mut tok,
            )
            .is_err(),
            "R16-HIGH-03: far-future cert.epoch (1_000_000) MUST NOT jump current_epoch!"
        );
        assert_eq!(reg.current_epoch(), 0);

        // 2. HIGH-04: Perform a legitimate first Glass-Break recovery (0 -> 1) recording
        //    `recovery_link_pairs` at height 0 -> (genesis_hash, rec_hash_1).
        let mut coord1 = GlassBreakCoordinator::new(
            0,
            0,
            vec![1, 2, 3, 4],
            genesis_cp.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        let mut tok_c1 = tok.clone();
        let c3_ok = make_eq(3, 1, 0, reg.genesis_hash(), reg.genesis_hash(), 0x30);
        let c4_ok = make_eq(4, 1, 0, reg.genesis_hash(), reg.genesis_hash(), 0x40);
        coord1
            .ingest_fraud_cert(c3_ok.clone(), &auth, &mut tok_c1)
            .unwrap();
        coord1
            .ingest_fraud_cert(c4_ok.clone(), &auth, &mut tok_c1)
            .unwrap();
        let cands1: Vec<RecoveryCandidate> = [1u64, 2, 5, 6, 7, 8, 9, 10]
            .into_iter()
            .map(|vid| RecoveryCandidate {
                validator_id: vid,
                was_honest_core_survivor: vid <= 4,
                verified_pop_epochs: 4,
                diversity: prof(vid as usize),
            })
            .collect();
        let plan1 = coord1.propose_reconstitution(&cands1, 4).unwrap();
        let mut hdr1 = plan1.build_genesis_header();
        let msg1 = hdr1.sign_bytes();
        for &vid in &plan1.reconstituted_committee {
            hdr1.signatures.push(keys[&vid].sign_message(&msg1));
        }
        reg.reconstitute_after_glass_break(
            &plan1,
            &hdr1,
            &[c3_ok, c4_ok],
            &fraud_ctx,
            &auth,
            &mut tok,
        )
        .unwrap();
        assert_eq!(reg.current_epoch(), 1);
        let rec_cp1 = hdr1.to_subjective_checkpoint();

        // Now construct a same-epoch EQP2 UniversalFraudCert for honest survivor `1` pairing
        // pre-recovery parent (reg.genesis_hash()) vs post-recovery parent (rec_cp1.header_hash)
        // at height = 1 (`cp_height + 1`) and pass it to `reconstitute_after_glass_break` with
        // `fraud_ctx.recovery_parent_anchors = None`!
        let straddle_cert_v1 =
            make_eq(1, 1, 1, reg.genesis_hash(), rec_cp1.header_hash, 0x55);
        let real_offender = plan1
            .reconstituted_committee
            .iter()
            .copied()
            .find(|&v| v != 1 && v != 2)
            .unwrap();
        let real_cert =
            make_eq(real_offender, 1, 1, rec_cp1.header_hash, rec_cp1.header_hash, 0x66);
        let mut bkeys2: BTreeSet<[u8; 32]> = BTreeSet::new();
        for c in [&straddle_cert_v1, &real_cert] {
            for k in c.canonical_offender_offense_keys() {
                bkeys2.insert(k);
            }
        }
        let bundle_root_2 = {
            let mut h = crate::keccak::Sha3_256::new();
            h.update(b"VRNM_GB_FRAUD_BUNDLE_V3");
            h.update(&(bkeys2.len() as u64).to_le_bytes());
            for k in &bkeys2 {
                h.update(k);
            }
            h.finalize()
        };
        let mut slashed2 = vec![1, real_offender];
        slashed2.sort_unstable();
        let mut new_comm2: Vec<ValidatorId> = plan1
            .reconstituted_committee
            .iter()
            .copied()
            .filter(|v| !slashed2.contains(v))
            .collect();
        for vid in 5..=10u64 {
            if new_comm2.len() == 4 {
                break;
            }
            if !new_comm2.contains(&vid) && !slashed2.contains(&vid) {
                new_comm2.push(vid);
            }
        }
        new_comm2.sort_unstable();
        let plan2 = RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 1,
            recovery_epoch: 2,
            last_safe_checkpoint: rec_cp1,
            slashed_offenders: slashed2,
            reconstituted_committee: new_comm2.clone(),
            recovery_seed: [0xBB; 32],
            fraud_bundle_root: bundle_root_2,
        };
        let mut hdr2 = plan2.build_genesis_header();
        let msg2 = hdr2.sign_bytes();
        for &vid in &new_comm2 {
            hdr2.signatures.push(keys[&vid].sign_message(&msg2));
        }
        assert!(
            reg.reconstitute_after_glass_break(
                &plan2,
                &hdr2,
                &[straddle_cert_v1, real_cert],
                &fraud_ctx, // Note: recovery_parent_anchors is None!
                &auth,
                &mut tok,
            )
            .is_err(),
            "R16-HIGH-04: reconstitute_after_glass_break MUST check self.recovery_link_pairs and reject straddling EQP2 certs!"
        );
        assert!(
            !matches!(
                reg.record(1).unwrap().lifecycle,
                ValidatorLifecycle::Ejected { .. }
            ),
            "R16-HIGH-04: honest survivor 1 MUST NOT be falsely slashed!"
        );
    }
}
