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
    genesis_hash: Digest32,
    current_epoch: u64,
    bond_policy: CoreBondPolicy,
    diversity_policy: QuorumDiversityPolicy,
    allow_simulated_pop: bool,
    max_core_seats: usize,
    records: BTreeMap<ValidatorId, ValidatorRecord>,
    /// Tracks recent Core promotions `(epoch, count)` to enforce slow-churn rotation caps.
    recent_rotations: Vec<(u64, usize)>,
    /// Tracks recent ActiveCore unbond exits `(epoch, count)` to enforce slow-churn exit caps (H-27).
    recent_exits: Vec<(u64, usize)>,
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
        for v in cfg.genesis_validators {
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

        Ok(Self {
            chain_id: cfg.chain_id,
            genesis_hash,
            current_epoch: 0,
            bond_policy: cfg.bond_policy,
            diversity_policy: cfg.diversity_policy,
            allow_simulated_pop: cfg.allow_simulated_pop,
            max_core_seats: cfg.max_core_seats,
            records,
            recent_rotations: Vec::new(),
            recent_exits: Vec::new(),
        })
    }

    pub fn chain_id(&self) -> &str {
        &self.chain_id
    }

    pub fn genesis_hash(&self) -> Digest32 {
        self.genesis_hash
    }

    pub fn current_epoch(&self) -> u64 {
        self.current_epoch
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
        let msg = tx.sign_bytes();
        if !verifier.verify_validator_vote(vid, &msg, &tx.sig) {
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
        if matches!(
            rec.lifecycle,
            ValidatorLifecycle::Ejected { .. } | ValidatorLifecycle::Exited { .. }
        ) {
            return Err(RegistryError::InvalidLifecycleTransition(
                "ejected/exited validator cannot earn PoP credit".into(),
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
        if !verifier.verify_validator_vote(tx.validator_id, &msg, &tx.sig) {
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
                ValidatorLifecycle::OuterPoolProbation { .. } => false,
                _ => {
                    return Err(RegistryError::InvalidLifecycleTransition(
                        "only ActiveCore or OuterPoolProbation validators can unbond".into(),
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

    /// Verify an [`EquivocationProof`] and immediately burn 100% of the offending validator's
    /// bond + permanently eject them — works during BOTH `ActiveCore` AND `Unbonding` lockup!
    pub fn apply_equivocation_proof(
        &mut self,
        proof: &EquivocationProof,
        verifier: &dyn ConsensusAuthVerifier,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<u64, RegistryError> {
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
        let epoch = self.current_epoch;

        // H-27: Synchronize slashed/ejected/jailed probation candidates with TokenomicsEngine
        // BEFORE candidate selection so a slashed probation candidate is cleanly evicted/skipped
        // instead of permanently freezing epoch advancement!
        if let Some(tok) = tokenomics {
            for (&vid, rec) in self.records.iter_mut() {
                if matches!(rec.lifecycle, ValidatorLifecycle::OuterPoolProbation { .. })
                    && let Some(v) = tok.vault(vid)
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
        // H-27 & M-18: Stage rotation on a clone first, filtering/evicting slashed probation
        // candidates against `tokenomics` BEFORE committing mutations!
        let mut staged = self.clone();
        let receipt =
            staged.rotate_epoch_committee_internal(beacon, locked_prev_header_hash, Some(tokenomics))?;
        for &vid in &receipt.promoted_to_core {
            tokenomics
                .promote_validator_from_probation_at_epoch(vid, receipt.epoch)
                .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
        }
        *self = staged;
        Ok(receipt)
    }

    /// Execute deterministic Glass-Break Honest-Minority committee reconstitution (C-06, H-23, H-26):
    /// 1. Cryptographically verifies EVERY supplied [`crate::glass_break::UniversalFraudCert`]
    ///    against `(verifier, fraud_ctx)`, proving strictly `> f` active Core offenders,
    /// 2. Verifies `plan.slashed_offenders` matches the exact proven offender set AND
    ///    `plan.fraud_bundle_root` matches `compute_fraud_bundle_root(&verified_offense_keys)`,
    /// 3. Enforces `plan.recovery_epoch == self.current_epoch + 1` and `4 <= target_set.len() <= max_core_seats`,
    /// 4. Verifies `>= 2f_new + 1` quorum signatures on `recovery_header` matching `plan`,
    /// 5. Requires `verified_pop_epochs >= 1` for promoted Outer Pool members, full demand-scaled
    ///    bonds, and 4D `diversity_policy` compliance atomically BEFORE mutating any state!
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
        let expected_next_epoch = self.current_epoch.checked_add(1).ok_or_else(|| {
            RegistryError::InvalidLifecycleTransition("current_epoch overflow".into())
        })?;
        if recovery_epoch != expected_next_epoch {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "Glass-Break recovery_epoch {recovery_epoch} must equal current_epoch + 1 ({expected_next_epoch})"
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

        // C-06: Cryptographically verify underlying UniversalFraudCerts proving > f active Core
        // offenders AND matching BOTH plan.slashed_offenders AND plan.fraud_bundle_root!
        if fraud_certs.is_empty() {
            return Err(RegistryError::InvalidSignature(
                "Glass-Break reconstitution requires verified UniversalFraudCerts".into(),
            ));
        }
        let mut proven_offenders = BTreeSet::new();
        let mut verified_cert_keys = BTreeSet::new();
        for cert in fraud_certs {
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
            cert.verify_with_context(verifier, fraud_ctx)
                .map_err(|e| RegistryError::InvalidSignature(e.to_string()))?;
            for &vid in &cert.offenders {
                proven_offenders.insert(vid);
            }
            verified_cert_keys.insert(cert.canonical_offense_key());
        }
        if proven_offenders.is_empty() || proven_offenders != offender_set {
            return Err(RegistryError::InvalidSignature(
                "plan.slashed_offenders does not match cryptographically verified fraud cert offenders"
                    .into(),
            ));
        }
        let active_core = self.active_core_set();
        let active_core_offenders = proven_offenders
            .iter()
            .filter(|vid| active_core.contains(vid))
            .count();
        let core_max_faults = active_core.len().saturating_sub(1) / 3;
        if active_core_offenders <= core_max_faults {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "verified active Core offenders ({active_core_offenders}) do not exceed BFT fault bound f={core_max_faults}"
            )));
        }
        let expected_fbr = crate::glass_break::compute_fraud_bundle_root(&verified_cert_keys);
        if !crate::keccak::ct_eq_32(&expected_fbr, &plan.fraud_bundle_root) {
            return Err(RegistryError::InvalidSignature(
                "plan.fraud_bundle_root does not match verified UniversalFraudCert bundle".into(),
            ));
        }

        // CRIT-09: Verify deterministic, ungrindable `VRNM_GLASS_BREAK_V2` recovery_seed matching
        // `GlassBreakCoordinator::propose_reconstitution`.
        let sorted_offenders: Vec<ValidatorId> = proven_offenders.iter().copied().collect();
        let mut off_raw = Vec::with_capacity(sorted_offenders.len() * 8);
        for &vid in &sorted_offenders {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let expected_recovery_seed = crate::safety_finality::domain_digest_256(
            b"VRNM_GLASS_BREAK_V2",
            &[
                &plan.shard_id.to_le_bytes()[..],
                &plan.compromised_epoch.to_le_bytes()[..],
                &plan.last_safe_checkpoint.height.to_le_bytes()[..],
                &plan.last_safe_checkpoint.header_hash[..],
                &plan.last_safe_checkpoint.state_root[..],
                &off_raw[..],
            ],
        );
        if !crate::keccak::ct_eq_32(&expected_recovery_seed, &plan.recovery_seed) {
            return Err(RegistryError::InvalidSignature(
                "plan.recovery_seed does not match deterministic VRNM_GLASS_BREAK_V2 derivation"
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

        // H-26 & CRIT-09: Verify RecoveryGenesisHeader matches plan deterministically, carries a
        // valid >= 2f_new + 1 quorum of signatures from distinct non-offender members of
        // `target_set`, AND is cryptographically anchored to surviving honest ActiveCore!
        let expected_genesis = plan.build_genesis_header();
        if recovery_header.shard_id != expected_genesis.shard_id
            || recovery_header.recovery_epoch != expected_genesis.recovery_epoch
            || recovery_header.parent_checkpoint_height
                != expected_genesis.parent_checkpoint_height
            || recovery_header.parent_checkpoint_hash != expected_genesis.parent_checkpoint_hash
            || recovery_header.parent_state_root != expected_genesis.parent_state_root
            || recovery_header.slashed_offenders_root != expected_genesis.slashed_offenders_root
            || recovery_header.new_validator_set_root != expected_genesis.new_validator_set_root
            || recovery_header.fraud_bundle_root != expected_genesis.fraud_bundle_root
        {
            return Err(RegistryError::InvalidSignature(
                "RecoveryGenesisHeader fields do not match RecoveryCommitteePlan".into(),
            ));
        }
        let required_quorum = crate::safety_finality::bft_quorum_size(target_set.len());
        let header_msg = recovery_header.sign_bytes();
        let mut valid_signers = BTreeSet::new();
        let mut valid_surviving_core_signers = BTreeSet::new();
        for sig in &recovery_header.signatures {
            if !target_set.contains(&sig.validator_id) || offender_set.contains(&sig.validator_id) {
                continue;
            }
            if verifier.verify_validator_vote(sig.validator_id, &header_msg, sig) {
                valid_signers.insert(sig.validator_id);
                if surviving_honest_core.contains(&sig.validator_id) {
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
        let min_core_anchors = surviving_honest_core.len().div_ceil(2);
        if valid_surviving_core_signers.len() < min_core_anchors {
            return Err(RegistryError::InvalidSignature(format!(
                "CRIT-09: RecoveryGenesisHeader has {} surviving honest ActiveCore endorsements, need >= {min_core_anchors}",
                valid_surviving_core_signers.len()
            )));
        }

        // C-06, H-23, H-26 & CRIT-09: Pre-validate EVERY member of `plan.reconstituted_committee`,
        // PoP eligibility for Outer Pool promotions, full demand-scaled bonds, and 4D diversity!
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
                    if rec.verified_pop_epochs < 1 {
                        return Err(RegistryError::InvalidLifecycleTransition(format!(
                            "reconstituted Outer Pool validator {vid} requires >= 1 verified PoP epoch"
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

        // CRIT-09: Enforce surviving honest ActiveCore retention AND canonical deterministic
        // `VRNM_GB_RANK_V1` selection matching `GlassBreakCoordinator::propose_reconstitution`!
        for &survivor_id in &surviving_honest_core {
            if !target_set.contains(&survivor_id) {
                return Err(RegistryError::InvalidLifecycleTransition(format!(
                    "CRIT-09: surviving honest ActiveCore validator {survivor_id} cannot be evicted by reconstitution"
                )));
            }
        }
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
                        if rec.verified_pop_epochs >= 1 =>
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
        let max_os = self
            .diversity_policy
            .max_per_os_family
            .unwrap_or(target_bft.max_faults)
            .min(target_bft.max_faults)
            .max(1);
        let max_isa = self
            .diversity_policy
            .max_per_cpu_isa
            .unwrap_or(target_bft.max_faults)
            .min(target_bft.max_faults)
            .max(1);
        let max_comp = self
            .diversity_policy
            .max_per_compiler_lineage
            .unwrap_or(target_bft.max_faults)
            .min(target_bft.max_faults)
            .max(1);
        let max_asn = self.diversity_policy.max_per_asn.max(1);
        let max_geo = self.diversity_policy.max_per_geo_cell;

        let mut canonical_set = BTreeSet::new();
        let mut canonical_profiles: Vec<QuorumDiversityProfile> =
            Vec::with_capacity(target_set.len());
        for (vid, _is_core, d) in &eligible {
            if canonical_set.len() >= target_set.len() {
                break;
            }
            let os_cnt = canonical_profiles
                .iter()
                .filter(|p| p.os_family == d.os_family)
                .count();
            let isa_cnt = canonical_profiles
                .iter()
                .filter(|p| p.cpu_isa == d.cpu_isa)
                .count();
            let comp_cnt = canonical_profiles
                .iter()
                .filter(|p| p.compiler_lineage == d.compiler_lineage)
                .count();
            let asn_cnt = canonical_profiles
                .iter()
                .filter(|p| p.asn == d.asn)
                .count();
            if os_cnt >= max_os
                || isa_cnt >= max_isa
                || comp_cnt >= max_comp
                || asn_cnt >= max_asn
            {
                continue;
            }
            if let Some(mg) = max_geo {
                let geo_cnt = canonical_profiles
                    .iter()
                    .filter(|p| p.geo_cell_id == d.geo_cell_id)
                    .count();
                if geo_cnt >= mg {
                    continue;
                }
            }
            canonical_profiles.push(*d);
            canonical_set.insert(*vid);
        }
        if canonical_set != target_set {
            return Err(RegistryError::InvalidLifecycleTransition(format!(
                "CRIT-09: reconstituted_committee {:?} does not match canonical deterministic VRNM_GB_RANK_V1 committee {:?}",
                target_set, canonical_set
            )));
        }

        // All pre-checks passed; apply reconstitution atomically (surviving honest ActiveCore
        // members are NEVER demoted; only slashed offenders are ejected).
        for &offender in &plan.slashed_offenders {
            let _ = tokenomics.slash_validator(offender, SlashingOffense::Equivocation);
            if let Some(rec) = self.records.get_mut(&offender) {
                rec.bond_locked = 0;
                rec.slashing_count = rec.slashing_count.saturating_add(1);
                rec.lifecycle = ValidatorLifecycle::Ejected {
                    slashed_epoch: recovery_epoch,
                };
            }
        }
        let mut activated = Vec::with_capacity(plan.reconstituted_committee.len());
        for &vid in &plan.reconstituted_committee {
            let eff_epoch = recovery_epoch.max(
                tokenomics
                    .vault(vid)
                    .map(|v| v.probation_end_epoch)
                    .unwrap_or(0),
            );
            tokenomics
                .promote_validator_from_probation_at_epoch(vid, eff_epoch)
                .map_err(|e| RegistryError::TokenomicsError(e.to_string()))?;
            if let Some(rec) = self.records.get_mut(&vid) {
                rec.lifecycle = ValidatorLifecycle::ActiveCore {
                    admitted_epoch: recovery_epoch,
                };
            }
            activated.push(vid);
        }
        self.current_epoch = recovery_epoch;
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
            diversity: diverse_profile(id as usize),
        }
    }

    #[test]
    fn test_permissionless_admission_probation_unbonding_and_post_exit_equivocation_slashing() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();

        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        let mut genesis_vals = Vec::new();
        for id in 0..4u64 {
            let mut seed = [0u8; 32];
            seed[0] = (id + 1) as u8;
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

        // Candidate V4 joins permissionlessly with signed BondValidatorTx.
        let k4 = HashOtsValidatorKey::from_seed(4, [0x44; 32]);
        auth.register_public_key(k4.public_key());
        let id4 = make_identity(4, &k4);
        let mut bond_tx = BondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            identity: id4,
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 0,
            sig: ValidatorVoteSig {
                validator_id: 4,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        bond_tx.sig = k4.sign_message(&bond_tx.sign_bytes());
        reg.submit_bond_tx(&bond_tx, &auth, &mut tok).unwrap();
        // H-23: Probation validator has 0 voting power in TokenomicsEngine until promoted!
        assert_eq!(tok.vault(4).unwrap().voting_power(), 0);

        // Mainnet rejects SimulatedDevnet PoP provenance and future-epoch griefing (M-25)!
        assert!(matches!(
            reg.record_verified_pop(4, 0, PopTransportProvenance::SimulatedDevnet),
            Err(RegistryError::SimulatedPopForbidden)
        ));
        assert!(reg.record_verified_pop(4, u64::MAX, PopTransportProvenance::Tier1EtsiQkd).is_err());
        // Real Tier-1 ETSI QKD PoP at current_epoch (0) succeeds.
        reg.record_verified_pop(4, 0, PopTransportProvenance::Tier1EtsiQkd)
            .unwrap();

        let mut beacon = EpochBeaconOutput {
            epoch: 1,
            gamma: 0x1234_5678_9ABC_DEF1u128,
            qualified_validators: vec![0, 1, 2, 3],
            reconstructed_validators: Vec::new(),
            disqualified_validators: Vec::new(),
        };

        // Epoch 1: probation not yet complete (joined 0, need 2 epochs).
        let r1 = reg
            .rotate_epoch_committee_with_tokenomics(&beacon, [0x11; 32], &mut tok)
            .unwrap();
        assert!(r1.promoted_to_core.is_empty());
        assert_eq!(tok.vault(4).unwrap().voting_power(), 0);

        // Epoch 2: probation complete -> V4 promoted to ActiveCore & Tokenomics Active!
        beacon.epoch = 2;
        let r2 = reg
            .rotate_epoch_committee_with_tokenomics(&beacon, [0x22; 32], &mut tok)
            .unwrap();
        assert_eq!(r2.promoted_to_core, vec![4]);
        assert!(reg.active_core_ids().contains(&4));
        assert_eq!(tok.vault(4).unwrap().voting_power(), 1);

        // H-23: OuterPoolProbation validator (V5) can permissionlessly unbond without lockup!
        let k5 = HashOtsValidatorKey::from_seed(5, [0x55; 32]);
        auth.register_public_key(k5.public_key());
        let mut bond_tx5 = BondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            identity: make_identity(5, &k5),
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 2,
            sig: ValidatorVoteSig {
                validator_id: 5,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        bond_tx5.sig = k5.sign_message(&bond_tx5.sign_bytes());
        reg.submit_bond_tx(&bond_tx5, &auth, &mut tok).unwrap();
        let mut unbond_tx5 = UnbondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            validator_id: 5,
            epoch: 2,
            sig: ValidatorVoteSig {
                validator_id: 5,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        unbond_tx5.sig = k5.sign_message(&unbond_tx5.sign_bytes());
        assert_eq!(reg.submit_unbond_tx(&unbond_tx5, &auth, &mut tok).unwrap(), 5);

        // V4 initiates permissionless unbonding (locked for 3 epochs).
        let mut unbond_tx = UnbondValidatorTx {
            chain_id: "vernam-mainnet-1".to_string(),
            validator_id: 4,
            epoch: 2,
            sig: ValidatorVoteSig {
                validator_id: 4,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        unbond_tx.sig = k4.sign_message(&unbond_tx.sign_bytes());
        let unlock_ep = reg.submit_unbond_tx(&unbond_tx, &auth, &mut tok).unwrap();
        assert_eq!(unlock_ep, 5);

        // During unbonding lockup, V4 attempts a post-exit equivocation -> 100% SLASHED!
        let h_a = BlockHeader {
            shard_id: 0,
            height: 10,
            epoch: 2,
            view: 0,
            proposer_id: 4,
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
            validator_id: 4,
            height: 10,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::HeaderFinality,
            phase_b: None,
            sig_a: k4.sign_message(&h_a.vote_sign_bytes(VotePhase::HeaderFinality)),
            header_a: h_a,
            sig_b: k4.sign_message(&h_b.vote_sign_bytes(VotePhase::HeaderFinality)),
            header_b: h_b,
        };
        let burned = reg.apply_equivocation_proof(&proof, &auth, &mut tok).unwrap();
        assert_eq!(burned, DEFAULT_REQUIRED_BOND);
        assert!(matches!(
            reg.record(4).unwrap().lifecycle,
            ValidatorLifecycle::Ejected { .. }
        ));
    }

    #[test]
    fn test_h27_slashed_probation_candidate_skipped_and_unbond_enforces_diversity_and_churn() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();

        let mut auth = ValidatorAuthRegistry::new();
        let mut genesis_vals = Vec::new();
        for id in 0..4u64 {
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

        // Register two probation candidates V4 and V5 at epoch 0.
        let mut keys_cand = Vec::new();
        for id in [4u64, 5u64] {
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

        // Slash & eject probation candidate V4 directly in TokenomicsEngine!
        tok.slash_validator(4, SlashingOffense::Equivocation).unwrap();

        // H-27: rotate_epoch_committee_with_tokenomics MUST skip/evict V4, advance epoch to 1,
        // and promote honest V5 cleanly instead of freezing epoch advancement!
        let beacon1 = EpochBeaconOutput {
            epoch: 1,
            gamma: 0xABCDEF1234567891u128,
            qualified_validators: vec![0, 1, 2, 3],
            reconstructed_validators: Vec::new(),
            disqualified_validators: Vec::new(),
        };
        let r1 = reg
            .rotate_epoch_committee_with_tokenomics(&beacon1, [0x33; 32], &mut tok)
            .unwrap();
        assert_eq!(r1.epoch, 1);
        assert_eq!(r1.promoted_to_core, vec![5]);
        assert!(matches!(
            reg.record(4).unwrap().lifecycle,
            ValidatorLifecycle::Ejected { .. }
        ));

        // Promote a 6th validator V6 (in epoch 11 after window) so ActiveCore has 6 seats,
        // then prove slow-churn exit cap allows 1 exit in window and rejects a 2nd ActiveCore exit.
        let k6 = HashOtsValidatorKey::from_seed(6, [0x66; 32]);
        auth.register_public_key(k6.public_key());
        let mut btx6 = BondValidatorTx {
            chain_id: "vernam-h27-1".into(),
            identity: make_identity(6, &k6),
            bond_amount: DEFAULT_REQUIRED_BOND,
            epoch: 1,
            sig: ValidatorVoteSig {
                validator_id: 6,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        btx6.sig = k6.sign_message(&btx6.sign_bytes());
        reg.submit_bond_tx(&btx6, &auth, &mut tok).unwrap();
        reg.record_verified_pop(6, 1, PopTransportProvenance::Tier1EtsiQkd)
            .unwrap();

        for ep in 2..=12u64 {
            let b = EpochBeaconOutput {
                epoch: ep,
                gamma: 0x1000 + ep as u128,
                qualified_validators: vec![0, 1, 2, 3],
                reconstructed_validators: Vec::new(),
                disqualified_validators: Vec::new(),
            };
            reg.rotate_epoch_committee_with_tokenomics(&b, [ep as u8; 32], &mut tok)
                .unwrap();
        }
        assert_eq!(reg.active_core_ids().len(), 6);

        // First ActiveCore exit (V5) succeeds.
        let mut utx5 = UnbondValidatorTx {
            chain_id: "vernam-h27-1".into(),
            validator_id: 5,
            epoch: 12,
            sig: ValidatorVoteSig {
                validator_id: 5,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        utx5.sig = keys_cand[1].sign_message(&utx5.sign_bytes());
        reg.submit_unbond_tx(&utx5, &auth, &mut tok).unwrap();

        // Second ActiveCore exit (V6) in same rotation window MUST fail slow-churn exit cap!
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
        utx6.sig = k6.sign_message(&utx6.sign_bytes());
        assert!(matches!(
            reg.submit_unbond_tx(&utx6, &auth, &mut tok),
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
        for id in 0..4u64 {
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

        // Enroll 4 OuterPoolProbation candidates:
        // V4, V5 have diverse profiles (indices 4%4=0, 5%4=1 -> match V0/V1 niches),
        // V6, V7 have identical OS/ISA/ASN to V2 so a non-diverse committee fails 4D diversity.
        for id in 4..8u64 {
            let k = HashOtsValidatorKey::from_seed(id, [id as u8 + 50; 32]);
            auth.register_public_key(k.public_key());
            let mut ident = make_identity(id, &k);
            if id >= 6 {
                // Make V6 and V7 share V2's exact diversity profile for testing 4D diversity rejection.
                ident.diversity = make_identity(2, &keys[2]).diversity;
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

        // 1. Test reconstitute_after_glass_break (C-06 + H-26):
        // Build real verified UniversalFraudCerts proving > f (2 of 4) active Core offenders (V0, V1).
        let eq_h_a = BlockHeader {
            shard_id: 0,
            height: 10,
            epoch: 0,
            view: 0,
            proposer_id: 0,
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
        for offender in [0u64, 1u64] {
            let eq = EquivocationProof {
                validator_id: offender,
                height: 10,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[offender as usize].sign_message(&eq_h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: eq_h_a.clone(),
                sig_b: keys[offender as usize].sign_message(&eq_h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: eq_h_b.clone(),
            };
            let cert = crate::glass_break::UniversalFraudCert::from_verified_equivocation(0, &eq, &auth)
                .unwrap();
            cert_keys.insert(cert.canonical_offense_key());
            verified_certs.push(cert);
        }
        let verified_fbr = crate::glass_break::compute_fraud_bundle_root(&cert_keys);
        let fraud_ctx = crate::glass_break::UniversalFraudVerifyContext::default();

        // (a) Unsigned RecoveryGenesisHeader MUST be rejected!
        let last_safe_checkpoint = crate::safety_finality::SubjectiveCheckpoint {
            height: 5,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        let mut off_raw = Vec::new();
        for vid in [0u64, 1u64] {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let expected_recovery_seed = crate::safety_finality::domain_digest_256(
            b"VRNM_GLASS_BREAK_V2",
            &[
                &0u16.to_le_bytes()[..],
                &0u64.to_le_bytes()[..],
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
            slashed_offenders: vec![0, 1],
            reconstituted_committee: vec![2, 3, 4, 5],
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
        // OR fabricated fraud_bundle_root OR framing honest Core V2 MUST be rejected!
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
        single_key.insert(verified_certs[0].canonical_offense_key());
        let single_plan = crate::glass_break::RecoveryCommitteePlan {
            slashed_offenders: vec![0],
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

        // (b) Signed RecoveryGenesisHeader with non-diverse committee {2, 3, 6, 7} MUST fail DiversityViolation!
        let bad_div_plan = crate::glass_break::RecoveryCommitteePlan {
            reconstituted_committee: vec![2, 3, 6, 7],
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
        // survivors V2 & V3 MUST be rejected even with valid fraud certs and 3-of-4 self-signatures!
        let mut sybil_evict_plan = valid_plan.clone();
        sybil_evict_plan.reconstituted_committee = vec![4, 5, 6, 7];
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

        // (c) Properly quorum-signed, fraud-verified, AND 4D-diverse plan {2, 3, 4, 5} succeeds!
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
        assert_eq!(activated, vec![2, 3, 4, 5]);

        // 2. Test under-quorum rotation recovery when slashing drops active_core.len() to 2 (< 3)!
        // Slash V0 and V1 via equivocation proofs so only {2, 3} remain in ActiveCore.
        for offender in [0u64, 1u64] {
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
                sig_a: keys[offender as usize].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a,
                sig_b: keys[offender as usize].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b,
            };
            reg.apply_equivocation_proof(&eq, &auth, &mut tok).unwrap();
        }
        assert_eq!(reg.active_core_ids(), vec![2, 3]);

        // Rotate at epoch 1: MUST NOT deadlock at len=2; batch-promotes {4, 5} to restore 4 diverse seats!
        let beacon1 = EpochBeaconOutput {
            epoch: 1,
            gamma: 0x9988_7766_5544_3321u128,
            qualified_validators: vec![2, 3],
            reconstructed_validators: Vec::new(),
            disqualified_validators: Vec::new(),
        };
        let receipt = reg
            .rotate_epoch_committee_with_tokenomics(&beacon1, [0x77; 32], &mut tok)
            .expect("H-26: rotation from active_core.len() == 2 must recover without deadlocking");
        assert_eq!(receipt.active_core.len(), 4);
        assert!(receipt.promoted_to_core.contains(&4));
        assert!(receipt.promoted_to_core.contains(&5));
    }

    #[test]
    fn test_h24_m22_recovery_bond_below_4_core_and_uss_commitment_genesis_binding() {
        // H-24: When slashing drops active_core_ids().len() below 4 (e.g. 3), submit_bond_tx MUST
        // STILL succeed (never fail with invalid committee size 3)!
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        let mut gen_vals = Vec::new();
        for id in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(id, [(id + 220) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            gen_vals.push(ValidatorIdentity {
                validator_id: id,
                node_id: derive_node_id(b"h24-gen", id),
                ots_merkle_root: k.public_key().key_root(),
                uss_commitment: Some([id as u8; 16]),
                diversity: diverse_profile(id as usize),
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

        // Slash V0 so active_core drops from 4 to 3 (< MIN_BFT_COMMITTEE_SIZE = 4).
        let h_a = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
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
        let eq0 = EquivocationProof {
            validator_id: 0,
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
        reg.apply_equivocation_proof(&eq0, &auth, &mut tok).unwrap();
        assert_eq!(reg.active_core_ids().len(), 3);

        // Now new honest candidate V4 bonds while active_core.len() == 3!
        let k4 = HashOtsValidatorKey::from_seed_with_height(4, [0x44; 32], 5);
        auth.register_public_key(k4.public_key());
        let req_bond = reg
            .bond_policy
            .demand_scaled_bond(tok.circulating_supply(), 4, 0)
            .unwrap();
        let mut btx = BondValidatorTx {
            chain_id: "vernam-h24-test".into(),
            identity: ValidatorIdentity {
                validator_id: 4,
                node_id: derive_node_id(b"h24-cand", 4),
                ots_merkle_root: k4.public_key().key_root(),
                uss_commitment: Some([0x77; 16]),
                diversity: diverse_profile(0),
            },
            bond_amount: req_bond,
            epoch: 0,
            sig: ValidatorVoteSig {
                validator_id: 4,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        btx.sig = k4.sign_message(&btx.sign_bytes());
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
}
