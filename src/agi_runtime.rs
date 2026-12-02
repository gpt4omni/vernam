//! Adaptive Programmable AGI Custom-Use-Case System (`src/agi_runtime.rs`, `std`-only).
//!
//! Allows autonomous AI agents and developers to deploy arbitrary custom settlement logic
//! (revenue splits, dynamic bounties, confidential escrow conditions, multi-leg DeFi intents,
//! custom agent workflows) **on the fly without protocol hardforks**, running in BOTH:
//! - **Nanosecond Express Mode** (branchless `F_(2^127 - 1)` execution on lock-free `OwnedObject`
//!   shards or pipelined `SharedObject` DAG lanes), AND
//! - **Confidential `(N - 1)`-of-`N` SPDZ Mode** (same `.vca` v2 bytecode executed over
//!   authenticated SPDZ secret shares so `N - 1` colluding validators learn **0 bits**!).
//!
//! # Safety & Conservation Guarantees
//! - **Guaranteed Halting & Zero Panics**: Strict bounded fuel (`<= 65,536`), 64 registers,
//!   forward-only deterministic ISA, zero unbounded loops, zero panics on adversarial bytecode.
//! - **Strict Supply Conservation**: Programs can ONLY disburse from their object's pre-funded
//!   `escrowed_vern` — programs can NEVER mint VRNM.
//! - **All-or-Nothing Atomic `AgiIntentBundle`**: Multi-leg composable intents with slippage/MEV
//!   guards roll back 100% of state mutations if ANY leg fails.
//! - **Sui-Beating `Owned` vs `Shared` Routing (`#30`)**: `BundleRoutingClass` statically routes
//!   pure `OwnedObject` bundles onto the lock-free 1-RTT shard lane.
//!
//! Zero external crates.

use std::collections::BTreeMap;
use std::fmt;

use crate::ct_hardening::{ct_eq_u128, ct_select_u128};
use crate::field::{PRIME_P, add_mod, mul_mod, random_nonzero_field_elem, sub_mod};
use crate::keccak::{Sha3_256, sha3_256_domain};
use crate::spdz_mpc::{
    AuthBeaverTriple, AuthValue, BlameCertificate, SpdzCommitmentScheme, SpdzError,
    SpdzProtocolEngine,
};

/// Number of virtual field registers in the `.vca` v2 AGI VM.
pub const AGI_VM_NUM_REGS: usize = 64;

/// Maximum permitted fuel per program invocation (`65,536`).
pub const MAX_PROGRAM_FUEL: u32 = 65_536;

/// Maximum instructions permitted in a deployed `.vca` v2 program (`4,096`).
pub const MAX_PROGRAM_OPS: usize = 4_096;

/// Maximum fields permitted per [`AgiObject`] (`64`).
pub const MAX_OBJECT_FIELDS: usize = 64;

/// Errors returned by [`AgiRuntime`] deployment, validation, or execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AgiRuntimeError {
    InvalidProgram(&'static str),
    ProgramNotFound,
    SchemaNotFound,
    ObjectNotFound(u64),
    DuplicateObjectId(u64),
    UnauthorizedOwner,
    VersionMismatch { expected: u64, actual: u64 },
    FuelExhausted { limit: u32 },
    AssertionFailed { pc: usize },
    InsufficientBalance { have: u64, need: u64 },
    InsufficientEscrow { have: u64, need: u64 },
    SlippageGuardFailed { account: [u8; 32], actual: u64, min_required: u64 },
    InvalidFieldValue,
    InsufficientBeaverTriples { needed: usize, available: usize },
    Spdz(SpdzError),
    Blame(BlameCertificate),
}

impl fmt::Display for AgiRuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for AgiRuntimeError {}

impl From<SpdzError> for AgiRuntimeError {
    fn from(e: SpdzError) -> Self {
        match e {
            SpdzError::Blame(b) => Self::Blame(b),
            other => Self::Spdz(other),
        }
    }
}

impl From<BlameCertificate> for AgiRuntimeError {
    fn from(b: BlameCertificate) -> Self {
        Self::Blame(b)
    }
}

// ============================================================================
// Typed Object Model, Owned vs Shared Routing (#30) & Self-Describing Schemas
// ============================================================================

/// Ownership model of an [`AgiObject`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObjectOwner {
    /// Exclusively owned by an address (eligible for lock-free 1-RTT shard fast-path!).
    Address([u8; 32]),
    /// Controlled by a delegated AGI capability certificate (`cert_id`).
    Capability([u8; 32]),
    /// Shared across multiple writers (routed through pipelined DAG consensus).
    Shared,
    /// Immutable read-only object (safe for parallel lock-free reads).
    Immutable,
}

/// Canonical fast-path vs DAG routing descriptor shared with `hyper_engine.rs` & `dag_consensus.rs` (#30).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObjectAccessKind {
    /// Lock-free single-owner shard lane (zero global consensus ordering!).
    Owned {
        object_id: u64,
        owner_id: u32,
        expected_version: u64,
    },
    /// Multi-writer shared state routed via pipelined DAG consensus.
    Shared {
        object_id: u64,
        mutable: bool,
    },
}

/// Routing classification of an entire [`AgiIntentBundle`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BundleRoutingClass {
    /// Every touched object is Owned or Immutable -> executes on 1-RTT lock-free shard lane!
    OwnedFastPath,
    /// At least one leg mutates a Shared object -> routes through pipelined DAG lane.
    SharedDag,
}

/// Self-describing machine-readable schema registered on-chain so AGI swarms can discover
/// and compose custom state machines without hardforks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgiSchema {
    pub schema_id: [u8; 32],
    pub name: String,
    pub field_names: Vec<String>,
    pub confidential_allowed: bool,
}

impl AgiSchema {
    pub fn define(
        name: impl Into<String>,
        field_names: Vec<String>,
        confidential_allowed: bool,
    ) -> Result<Self, AgiRuntimeError> {
        let name = name.into();
        if name.is_empty() || field_names.len() > MAX_OBJECT_FIELDS {
            return Err(AgiRuntimeError::InvalidProgram(
                "schema name empty or > MAX_OBJECT_FIELDS",
            ));
        }
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AGI_SCHEMA_V2");
        h.update(name.as_bytes());
        h.update(&[u8::from(confidential_allowed)]);
        h.update(&(field_names.len() as u16).to_le_bytes());
        for f in &field_names {
            h.update(&(f.len() as u16).to_le_bytes());
            h.update(f.as_bytes());
        }
        Ok(Self {
            schema_id: h.finalize(),
            name,
            field_names,
            confidential_allowed,
        })
    }
}

/// Typed on-chain object storing canonical `F_(2^127 - 1)` state fields + pre-funded VRNM escrow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgiObject {
    pub object_id: u64,
    pub schema_id: [u8; 32],
    pub owner: ObjectOwner,
    pub version: u64,
    pub fields: Vec<u128>,
    pub escrowed_vern: u64,
}

impl AgiObject {
    /// Derive the `#30` [`ObjectAccessKind`] routing descriptor for this object.
    pub fn access_kind(&self, mutable: bool) -> ObjectAccessKind {
        match self.owner {
            ObjectOwner::Address(addr) | ObjectOwner::Capability(addr) => {
                let owner_id = u32::from_le_bytes([addr[0], addr[1], addr[2], addr[3]]);
                ObjectAccessKind::Owned {
                    object_id: self.object_id,
                    owner_id,
                    expected_version: self.version,
                }
            }
            ObjectOwner::Shared => ObjectAccessKind::Shared {
                object_id: self.object_id,
                mutable,
            },
            ObjectOwner::Immutable => ObjectAccessKind::Shared {
                object_id: self.object_id,
                mutable: false,
            },
        }
    }
}

// ============================================================================
// Sandboxed `.vca` v2 AGI Program Bytecode VM (Express + Confidential SPDZ)
// ============================================================================

/// Forward-only deterministic sandboxed `.vca` v2 bytecode instruction over `F_(2^127 - 1)`.
///
/// Every instruction executes in O(1) time with deterministic fuel cost and zero panics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AgiOp {
    /// `reg[dst] = val` (fuel: 1)
    LoadConst { dst: u8, val: u128 },
    /// `reg[dst] = inputs[input_idx]` (fuel: 1)
    LoadInput { dst: u8, input_idx: u8 },
    /// `reg[dst] = object.fields[field_idx]` (fuel: 2)
    LoadField { dst: u8, field_idx: u8 },
    /// `object.fields[field_idx] = reg[src]` (fuel: 2)
    StoreField { field_idx: u8, src: u8 },
    /// `reg[dst] = reg[a] + reg[b] mod P` (fuel: 1)
    Add { dst: u8, a: u8, b: u8 },
    /// `reg[dst] = reg[a] - reg[b] mod P` (fuel: 1)
    Sub { dst: u8, a: u8, b: u8 },
    /// `reg[dst] = reg[a] * reg[b] mod P` (fuel: 4; consumes 1 Beaver triple in SPDZ mode)
    Mul { dst: u8, a: u8, b: u8 },
    /// `reg[dst] = reg[a] + c mod P` (fuel: 1)
    AddConst { dst: u8, a: u8, c: u128 },
    /// `reg[dst] = reg[a] * c mod P` (fuel: 2)
    Scale { dst: u8, a: u8, c: u128 },
    /// Branchless mux: `reg[dst] = (reg[cond] != 0) ? reg[if_nonzero] : reg[if_zero]`
    /// (in SPDZ mode, `cond` MUST be a boolean share in `{0, 1}`: `cond * a + (1 - cond) * b`,
    /// consuming 1 Beaver triple; fuel: 5)
    Select {
        dst: u8,
        cond: u8,
        if_nonzero: u8,
        if_zero: u8,
    },
    /// Abort & atomically roll back if `reg[reg] != 0` (in SPDZ mode opens `[rho * reg]` so 0 bits
    /// leak about non-zero values; fuel: 4)
    AssertZero { reg: u8 },
    /// Express-mode guard: abort & roll back unless `reg[a] < reg[b]` as `u64` (fuel: 2)
    AssertLtU64 { a: u8, b: u8 },
    /// Disburse `reg[amount_reg]` (canonical `u64`) from object's `escrowed_vern` to
    /// `recipients[recipient_slot]` (fuel: 8; cannot exceed `escrowed_vern`)
    EmitTransfer { recipient_slot: u8, amount_reg: u8 },
    /// Clean termination (fuel: 1)
    Halt,
}

impl AgiOp {
    #[inline]
    pub const fn fuel_cost(&self) -> u32 {
        match self {
            Self::LoadConst { .. }
            | Self::LoadInput { .. }
            | Self::Add { .. }
            | Self::Sub { .. }
            | Self::AddConst { .. }
            | Self::Halt => 1,
            Self::LoadField { .. }
            | Self::StoreField { .. }
            | Self::Scale { .. }
            | Self::AssertLtU64 { .. } => 2,
            Self::Mul { .. } | Self::AssertZero { .. } => 4,
            Self::Select { .. } => 5,
            Self::EmitTransfer { .. } => 8,
        }
    }
}

/// Verified deployable `.vca` v2 AGI program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgiProgram {
    pub program_id: [u8; 32],
    pub name: String,
    pub schema_id: [u8; 32],
    pub max_fuel: u32,
    pub code: Vec<AgiOp>,
}

impl AgiProgram {
    /// Statically validate and package a new `.vca` v2 AGI program.
    pub fn compile_and_verify(
        name: impl Into<String>,
        schema_id: [u8; 32],
        max_fuel: u32,
        code: Vec<AgiOp>,
    ) -> Result<Self, AgiRuntimeError> {
        let name = name.into();
        if name.is_empty() || code.is_empty() || code.len() > MAX_PROGRAM_OPS {
            return Err(AgiRuntimeError::InvalidProgram(
                "program name empty or code size out of bounds",
            ));
        }
        if max_fuel == 0 || max_fuel > MAX_PROGRAM_FUEL {
            return Err(AgiRuntimeError::InvalidProgram(
                "max_fuel must be in 1..=65536",
            ));
        }

        // Static bytecode verifier: enforce register bounds < 64, field bounds < 64,
        // and canonical field constants < PRIME_P so runtime execution can NEVER panic.
        for op in &code {
            match *op {
                AgiOp::LoadConst { dst, val } => {
                    if (dst as usize) >= AGI_VM_NUM_REGS || val >= PRIME_P {
                        return Err(AgiRuntimeError::InvalidProgram("invalid LoadConst"));
                    }
                }
                AgiOp::LoadInput { dst, .. } => {
                    if (dst as usize) >= AGI_VM_NUM_REGS {
                        return Err(AgiRuntimeError::InvalidProgram("invalid LoadInput reg"));
                    }
                }
                AgiOp::LoadField { dst, field_idx } => {
                    if (dst as usize) >= AGI_VM_NUM_REGS || (field_idx as usize) >= MAX_OBJECT_FIELDS
                    {
                        return Err(AgiRuntimeError::InvalidProgram("invalid LoadField"));
                    }
                }
                AgiOp::StoreField { field_idx, src } => {
                    if (src as usize) >= AGI_VM_NUM_REGS || (field_idx as usize) >= MAX_OBJECT_FIELDS
                    {
                        return Err(AgiRuntimeError::InvalidProgram("invalid StoreField"));
                    }
                }
                AgiOp::Add { dst, a, b } | AgiOp::Sub { dst, a, b } | AgiOp::Mul { dst, a, b } => {
                    if (dst as usize) >= AGI_VM_NUM_REGS
                        || (a as usize) >= AGI_VM_NUM_REGS
                        || (b as usize) >= AGI_VM_NUM_REGS
                    {
                        return Err(AgiRuntimeError::InvalidProgram("invalid arithmetic reg"));
                    }
                }
                AgiOp::AddConst { dst, a, c } | AgiOp::Scale { dst, a, c } => {
                    if (dst as usize) >= AGI_VM_NUM_REGS
                        || (a as usize) >= AGI_VM_NUM_REGS
                        || c >= PRIME_P
                    {
                        return Err(AgiRuntimeError::InvalidProgram("invalid const op"));
                    }
                }
                AgiOp::Select {
                    dst,
                    cond,
                    if_nonzero,
                    if_zero,
                } => {
                    if (dst as usize) >= AGI_VM_NUM_REGS
                        || (cond as usize) >= AGI_VM_NUM_REGS
                        || (if_nonzero as usize) >= AGI_VM_NUM_REGS
                        || (if_zero as usize) >= AGI_VM_NUM_REGS
                    {
                        return Err(AgiRuntimeError::InvalidProgram("invalid Select reg"));
                    }
                }
                AgiOp::AssertZero { reg } => {
                    if (reg as usize) >= AGI_VM_NUM_REGS {
                        return Err(AgiRuntimeError::InvalidProgram("invalid AssertZero reg"));
                    }
                }
                AgiOp::AssertLtU64 { a, b } => {
                    if (a as usize) >= AGI_VM_NUM_REGS || (b as usize) >= AGI_VM_NUM_REGS {
                        return Err(AgiRuntimeError::InvalidProgram("invalid AssertLtU64 reg"));
                    }
                }
                AgiOp::EmitTransfer { amount_reg, .. } => {
                    if (amount_reg as usize) >= AGI_VM_NUM_REGS {
                        return Err(AgiRuntimeError::InvalidProgram("invalid EmitTransfer reg"));
                    }
                }
                AgiOp::Halt => {}
            }
        }

        let mut raw = Vec::with_capacity(64 + code.len() * 16);
        raw.extend_from_slice(name.as_bytes());
        raw.extend_from_slice(&schema_id);
        raw.extend_from_slice(&max_fuel.to_le_bytes());
        raw.extend_from_slice(&(code.len() as u32).to_le_bytes());
        for op in &code {
            raw.extend_from_slice(format!("{op:?}").as_bytes());
        }
        let program_id = sha3_256_domain(b"VRNM_AGI_PROG_V2", &raw);

        Ok(Self {
            program_id,
            name,
            schema_id,
            max_fuel,
            code,
        })
    }

    /// Count how many SPDZ Beaver triples are required to execute this program in Confidential
    /// SPDZ mode (`1` per `Mul`, `1` per `Select`, `1` per `AssertZero` blinding).
    pub fn spdz_triples_required(&self) -> usize {
        self.code
            .iter()
            .map(|op| match op {
                AgiOp::Mul { .. } | AgiOp::Select { .. } | AgiOp::AssertZero { .. } => 1,
                _ => 0,
            })
            .sum()
    }
}

/// Output of an Express-mode `.vca` v2 program execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpressExecReceipt {
    pub fuel_used: u32,
    pub transfers: Vec<([u8; 32], u64)>,
    pub output_reg0: u128,
}

/// Output of a Confidential `(N - 1)`-of-`N` SPDZ `.vca` v2 program execution.
pub struct ConfidentialExecReceipt {
    pub fuel_used: u32,
    pub updated_fields: Vec<AuthValue>,
    pub output_reg0: AuthValue,
}

// ============================================================================
// Atomic Composable Multi-Leg AGI Intent Bundles
// ============================================================================

/// Individual leg inside an all-or-nothing [`AgiIntentBundle`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntentLeg {
    /// Direct express transfer `from -> to` of `amount` vern.
    Transfer {
        from: [u8; 32],
        to: [u8; 32],
        amount: u64,
    },
    /// Create a new typed [`AgiObject`] funded from `creator`'s balance.
    CreateObject {
        creator: [u8; 32],
        object_id: u64,
        schema_id: [u8; 32],
        owner: ObjectOwner,
        initial_fields: Vec<u128>,
        fund_escrow_vern: u64,
    },
    /// Invoke a deployed `.vca` v2 [`AgiProgram`] in Express mode against `object_id`.
    InvokeProgram {
        caller: [u8; 32],
        program_id: [u8; 32],
        object_id: u64,
        expected_version: u64,
        inputs: Vec<u128>,
        recipients: Vec<[u8; 32]>,
    },
    /// Post-condition slippage / MEV protection guard: asserts `balance(account) >= min_balance`,
    /// otherwise rolls back the ENTIRE bundle atomically!
    AssertMinBalance {
        account: [u8; 32],
        min_balance: u64,
    },
}

/// Atomic all-or-nothing composable multi-leg AGI intent bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgiIntentBundle {
    pub bundle_id: u64,
    pub legs: Vec<IntentLeg>,
}

/// Execution summary of a committed [`AgiIntentBundle`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BundleCommitReceipt {
    pub bundle_id: u64,
    pub routing_class: BundleRoutingClass,
    pub legs_executed: usize,
    pub total_fuel_used: u32,
}

/// Complete Adaptive Programmable AGI Runtime holding schemas, deployed `.vca` v2 programs,
/// typed objects (`Owned` & `Shared`), and liquid account balances with strict total conservation.
#[derive(Clone)]
pub struct AgiRuntime {
    schemas: BTreeMap<[u8; 32], AgiSchema>,
    programs: BTreeMap<[u8; 32], AgiProgram>,
    objects: BTreeMap<u64, AgiObject>,
    balances: BTreeMap<[u8; 32], u64>,
}

impl AgiRuntime {
    pub const fn new() -> Self {
        Self {
            schemas: BTreeMap::new(),
            programs: BTreeMap::new(),
            objects: BTreeMap::new(),
            balances: BTreeMap::new(),
        }
    }

    /// Credit initial genesis/faucet balance for an account.
    pub fn credit_account(&mut self, account: [u8; 32], amount: u64) {
        let entry = self.balances.entry(account).or_insert(0);
        *entry = entry.saturating_add(amount);
    }

    #[inline]
    pub fn balance_of(&self, account: &[u8; 32]) -> u64 {
        self.balances.get(account).copied().unwrap_or(0)
    }

    #[inline]
    pub fn object(&self, object_id: u64) -> Option<&AgiObject> {
        self.objects.get(&object_id)
    }

    /// Total vern conserved across ALL liquid accounts + ALL object escrows.
    pub fn total_supply_in_runtime(&self) -> u128 {
        let acct_sum: u128 = self.balances.values().map(|&v| v as u128).sum();
        let obj_sum: u128 = self.objects.values().map(|o| o.escrowed_vern as u128).sum();
        acct_sum + obj_sum
    }

    /// Register a self-describing [`AgiSchema`] on the fly (zero hardforks!).
    pub fn register_schema(&mut self, schema: AgiSchema) -> [u8; 32] {
        let id = schema.schema_id;
        self.schemas.insert(id, schema);
        id
    }

    /// Deploy a statically verified `.vca` v2 [`AgiProgram`] bound to an existing schema.
    pub fn deploy_program(&mut self, program: AgiProgram) -> Result<[u8; 32], AgiRuntimeError> {
        if !self.schemas.contains_key(&program.schema_id) {
            return Err(AgiRuntimeError::SchemaNotFound);
        }
        let id = program.program_id;
        self.programs.insert(id, program);
        Ok(id)
    }

    /// Statically classify whether `bundle` can execute on the lock-free 1-RTT `OwnedFastPath`
    /// shard lane or requires the pipelined `SharedDag` lane (`#30`).
    pub fn classify_bundle_routing(&self, bundle: &AgiIntentBundle) -> BundleRoutingClass {
        for leg in &bundle.legs {
            match leg {
                IntentLeg::CreateObject { owner, .. } => {
                    if matches!(owner, ObjectOwner::Shared) {
                        return BundleRoutingClass::SharedDag;
                    }
                }
                IntentLeg::InvokeProgram { object_id, .. } => {
                    if let Some(obj) = self.objects.get(object_id) {
                        if matches!(obj.access_kind(true), ObjectAccessKind::Shared { mutable: true, .. }) {
                            return BundleRoutingClass::SharedDag;
                        }
                    } else {
                        return BundleRoutingClass::SharedDag;
                    }
                }
                IntentLeg::Transfer { .. } | IntentLeg::AssertMinBalance { .. } => {}
            }
        }
        BundleRoutingClass::OwnedFastPath
    }

    /// Execute a deployed `.vca` v2 [`AgiProgram`] in nanosecond Express mode on `object`.
    pub fn execute_express_on_object(
        program: &AgiProgram,
        object: &mut AgiObject,
        inputs: &[u128],
        recipients: &[[u8; 32]],
    ) -> Result<ExpressExecReceipt, AgiRuntimeError> {
        if object.schema_id != program.schema_id {
            return Err(AgiRuntimeError::SchemaNotFound);
        }
        let mut regs = [0u128; AGI_VM_NUM_REGS];
        let mut fuel_used = 0u32;
        let mut transfers = Vec::new();

        for (pc, op) in program.code.iter().enumerate() {
            fuel_used = fuel_used.saturating_add(op.fuel_cost());
            if fuel_used > program.max_fuel {
                return Err(AgiRuntimeError::FuelExhausted {
                    limit: program.max_fuel,
                });
            }
            match *op {
                AgiOp::LoadConst { dst, val } => regs[dst as usize] = val,
                AgiOp::LoadInput { dst, input_idx } => {
                    let v = *inputs
                        .get(input_idx as usize)
                        .ok_or(AgiRuntimeError::InvalidFieldValue)?;
                    if v >= PRIME_P {
                        return Err(AgiRuntimeError::InvalidFieldValue);
                    }
                    regs[dst as usize] = v;
                }
                AgiOp::LoadField { dst, field_idx } => {
                    let v = *object
                        .fields
                        .get(field_idx as usize)
                        .ok_or(AgiRuntimeError::InvalidFieldValue)?;
                    regs[dst as usize] = v;
                }
                AgiOp::StoreField { field_idx, src } => {
                    let slot = object
                        .fields
                        .get_mut(field_idx as usize)
                        .ok_or(AgiRuntimeError::InvalidFieldValue)?;
                    *slot = regs[src as usize];
                }
                AgiOp::Add { dst, a, b } => {
                    regs[dst as usize] = add_mod(regs[a as usize], regs[b as usize]);
                }
                AgiOp::Sub { dst, a, b } => {
                    regs[dst as usize] = sub_mod(regs[a as usize], regs[b as usize]);
                }
                AgiOp::Mul { dst, a, b } => {
                    regs[dst as usize] = mul_mod(regs[a as usize], regs[b as usize]);
                }
                AgiOp::AddConst { dst, a, c } => {
                    regs[dst as usize] = add_mod(regs[a as usize], c);
                }
                AgiOp::Scale { dst, a, c } => {
                    regs[dst as usize] = mul_mod(regs[a as usize], c);
                }
                AgiOp::Select {
                    dst,
                    cond,
                    if_nonzero,
                    if_zero,
                } => {
                    regs[dst as usize] = ct_select_u128(
                        regs[cond as usize],
                        regs[if_nonzero as usize],
                        regs[if_zero as usize],
                    );
                }
                AgiOp::AssertZero { reg } => {
                    if !ct_eq_u128(regs[reg as usize], 0) {
                        return Err(AgiRuntimeError::AssertionFailed { pc });
                    }
                }
                AgiOp::AssertLtU64 { a, b } => {
                    let va = regs[a as usize];
                    let vb = regs[b as usize];
                    if va > u64::MAX as u128 || vb > u64::MAX as u128 || (va as u64) >= (vb as u64)
                    {
                        return Err(AgiRuntimeError::AssertionFailed { pc });
                    }
                }
                AgiOp::EmitTransfer {
                    recipient_slot,
                    amount_reg,
                } => {
                    let recip = *recipients
                        .get(recipient_slot as usize)
                        .ok_or(AgiRuntimeError::InvalidFieldValue)?;
                    let amt_u128 = regs[amount_reg as usize];
                    if amt_u128 > u64::MAX as u128 {
                        return Err(AgiRuntimeError::InvalidFieldValue);
                    }
                    let amt = amt_u128 as u64;
                    if amt > object.escrowed_vern {
                        return Err(AgiRuntimeError::InsufficientEscrow {
                            have: object.escrowed_vern,
                            need: amt,
                        });
                    }
                    object.escrowed_vern -= amt;
                    transfers.push((recip, amt));
                }
                AgiOp::Halt => break,
            }
        }

        object.version = object.version.saturating_add(1);
        Ok(ExpressExecReceipt {
            fuel_used,
            transfers,
            output_reg0: regs[0],
        })
    }

    /// Execute the EXACT SAME `.vca` v2 [`AgiProgram`] in **Confidential `(N - 1)`-of-`N` SPDZ
    /// Mode** over secret-shared object fields and inputs!
    ///
    /// Up to `N - 1` colluding validators learn **0 bits** about inputs, fields, or outputs,
    /// and any 1-vern tampering triggers a `BlameCertificate` abort.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_confidential_spdz<C: SpdzCommitmentScheme>(
        session_id: u64,
        engine: &SpdzProtocolEngine,
        program: &AgiProgram,
        secret_fields: &[AuthValue],
        secret_inputs: &[AuthValue],
        mut beaver_triples: Vec<AuthBeaverTriple>,
        commit_scheme: &C,
    ) -> Result<ConfidentialExecReceipt, AgiRuntimeError> {
        let needed = program.spdz_triples_required();
        if beaver_triples.len() < needed {
            return Err(AgiRuntimeError::InsufficientBeaverTriples {
                needed,
                available: beaver_triples.len(),
            });
        }

        let zero_auth = engine.deal_secret(0)?;
        let mut regs: Vec<AuthValue> = (0..AGI_VM_NUM_REGS).map(|_| zero_auth.clone()).collect();
        let mut fields: Vec<AuthValue> = secret_fields.to_vec();
        let mut fuel_used = 0u32;
        let mut sid = session_id;

        for (pc, op) in program.code.iter().enumerate() {
            fuel_used = fuel_used.saturating_add(op.fuel_cost());
            if fuel_used > program.max_fuel {
                return Err(AgiRuntimeError::FuelExhausted {
                    limit: program.max_fuel,
                });
            }
            match *op {
                AgiOp::LoadConst { dst, val } => {
                    regs[dst as usize] = zero_auth.add_const(val, engine.party_keys())?;
                }
                AgiOp::LoadInput { dst, input_idx } => {
                    let v = secret_inputs
                        .get(input_idx as usize)
                        .ok_or(AgiRuntimeError::InvalidFieldValue)?;
                    regs[dst as usize] = v.clone();
                }
                AgiOp::LoadField { dst, field_idx } => {
                    let v = fields
                        .get(field_idx as usize)
                        .ok_or(AgiRuntimeError::InvalidFieldValue)?;
                    regs[dst as usize] = v.clone();
                }
                AgiOp::StoreField { field_idx, src } => {
                    let slot = fields
                        .get_mut(field_idx as usize)
                        .ok_or(AgiRuntimeError::InvalidFieldValue)?;
                    *slot = regs[src as usize].clone();
                }
                AgiOp::Add { dst, a, b } => {
                    regs[dst as usize] = regs[a as usize].add(&regs[b as usize])?;
                }
                AgiOp::Sub { dst, a, b } => {
                    regs[dst as usize] = regs[a as usize].sub(&regs[b as usize])?;
                }
                AgiOp::Mul { dst, a, b } => {
                    let triple = beaver_triples.pop().unwrap();
                    regs[dst as usize] =
                        engine.mul_auth(sid, &regs[a as usize], &regs[b as usize], triple, commit_scheme)?;
                    sid = sid.wrapping_add(4);
                }
                AgiOp::AddConst { dst, a, c } => {
                    regs[dst as usize] = regs[a as usize].add_const(c, engine.party_keys())?;
                }
                AgiOp::Scale { dst, a, c } => {
                    regs[dst as usize] = regs[a as usize].scale(c)?;
                }
                AgiOp::Select {
                    dst,
                    cond,
                    if_nonzero,
                    if_zero,
                } => {
                    // Oblivious SPDZ mux for boolean `[cond] in {0, 1}`:
                    // `[dst] = [if_zero] + [cond] * ([if_nonzero] - [if_zero])`
                    let diff = regs[if_nonzero as usize].sub(&regs[if_zero as usize])?;
                    let triple = beaver_triples.pop().unwrap();
                    let masked =
                        engine.mul_auth(sid, &regs[cond as usize], &diff, triple, commit_scheme)?;
                    sid = sid.wrapping_add(4);
                    regs[dst as usize] = regs[if_zero as usize].add(&masked)?;
                }
                AgiOp::AssertZero { reg } => {
                    // Zero-leak blinded assertion: open `[rho] * [reg]` where `rho != 0` is random.
                    let mut rho_plain = random_nonzero_field_elem();
                    let rho = engine.deal_secret(rho_plain)?;
                    crate::field::zeroize_u128(&mut rho_plain);
                    let triple = beaver_triples.pop().unwrap();
                    let blinded =
                        engine.mul_auth(sid, &rho, &regs[reg as usize], triple, commit_scheme)?;
                    let opened = engine.open_and_mac_check(sid.wrapping_add(4), &blinded, commit_scheme)?;
                    sid = sid.wrapping_add(8);
                    if !ct_eq_u128(opened, 0) {
                        return Err(AgiRuntimeError::AssertionFailed { pc });
                    }
                }
                AgiOp::AssertLtU64 { .. } | AgiOp::EmitTransfer { .. } => {
                    return Err(AgiRuntimeError::InvalidProgram(
                        "Express-only opcode not permitted in Confidential SPDZ mode",
                    ));
                }
                AgiOp::Halt => break,
            }
        }

        let output_reg0 = regs.swap_remove(0);
        Ok(ConfidentialExecReceipt {
            fuel_used,
            updated_fields: fields,
            output_reg0,
        })
    }

    /// Execute an [`AgiIntentBundle`] with **100% atomic all-or-nothing rollback**!
    ///
    /// If ANY leg fails (insufficient funds, version mismatch, fuel exhaustion, `AssertZero`,
    /// or slippage/MEV `AssertMinBalance` guard), the runtime snapshot is untouched (`self` is
    /// not mutated) and total supply remains bit-for-bit identical.
    pub fn execute_intent_bundle(
        &mut self,
        bundle: &AgiIntentBundle,
    ) -> Result<BundleCommitReceipt, AgiRuntimeError> {
        let routing_class = self.classify_bundle_routing(bundle);
        let pre_supply = self.total_supply_in_runtime();

        // Clone-on-write transactional sandbox: commits ONLY if all legs succeed!
        let mut sandbox = self.clone();
        let mut total_fuel_used = 0u32;

        for leg in &bundle.legs {
            match leg {
                IntentLeg::Transfer { from, to, amount } => {
                    let have = sandbox.balance_of(from);
                    if have < *amount {
                        return Err(AgiRuntimeError::InsufficientBalance {
                            have,
                            need: *amount,
                        });
                    }
                    *sandbox.balances.entry(*from).or_insert(0) -= *amount;
                    *sandbox.balances.entry(*to).or_insert(0) += *amount;
                }
                IntentLeg::CreateObject {
                    creator,
                    object_id,
                    schema_id,
                    owner,
                    initial_fields,
                    fund_escrow_vern,
                } => {
                    let schema = sandbox
                        .schemas
                        .get(schema_id)
                        .ok_or(AgiRuntimeError::SchemaNotFound)?;
                    if initial_fields.len() != schema.field_names.len() {
                        return Err(AgiRuntimeError::InvalidFieldValue);
                    }
                    if initial_fields.iter().any(|&v| v >= PRIME_P) {
                        return Err(AgiRuntimeError::InvalidFieldValue);
                    }
                    if sandbox.objects.contains_key(object_id) {
                        return Err(AgiRuntimeError::DuplicateObjectId(*object_id));
                    }
                    let have = sandbox.balance_of(creator);
                    if have < *fund_escrow_vern {
                        return Err(AgiRuntimeError::InsufficientBalance {
                            have,
                            need: *fund_escrow_vern,
                        });
                    }
                    *sandbox.balances.entry(*creator).or_insert(0) -= *fund_escrow_vern;
                    sandbox.objects.insert(
                        *object_id,
                        AgiObject {
                            object_id: *object_id,
                            schema_id: *schema_id,
                            owner: *owner,
                            version: 0,
                            fields: initial_fields.clone(),
                            escrowed_vern: *fund_escrow_vern,
                        },
                    );
                }
                IntentLeg::InvokeProgram {
                    caller,
                    program_id,
                    object_id,
                    expected_version,
                    inputs,
                    recipients,
                } => {
                    let program = sandbox
                        .programs
                        .get(program_id)
                        .ok_or(AgiRuntimeError::ProgramNotFound)?
                        .clone();
                    let obj = sandbox
                        .objects
                        .get_mut(object_id)
                        .ok_or(AgiRuntimeError::ObjectNotFound(*object_id))?;
                    if obj.version != *expected_version {
                        return Err(AgiRuntimeError::VersionMismatch {
                            expected: *expected_version,
                            actual: obj.version,
                        });
                    }
                    match obj.owner {
                        ObjectOwner::Address(owner_addr) | ObjectOwner::Capability(owner_addr) => {
                            if owner_addr != *caller {
                                return Err(AgiRuntimeError::UnauthorizedOwner);
                            }
                        }
                        ObjectOwner::Immutable => return Err(AgiRuntimeError::UnauthorizedOwner),
                        ObjectOwner::Shared => {}
                    }
                    let receipt =
                        Self::execute_express_on_object(&program, obj, inputs, recipients)?;
                    total_fuel_used = total_fuel_used.saturating_add(receipt.fuel_used);
                    for (recip, amt) in receipt.transfers {
                        *sandbox.balances.entry(recip).or_insert(0) += amt;
                    }
                }
                IntentLeg::AssertMinBalance {
                    account,
                    min_balance,
                } => {
                    let actual = sandbox.balance_of(account);
                    if actual < *min_balance {
                        return Err(AgiRuntimeError::SlippageGuardFailed {
                            account: *account,
                            actual,
                            min_required: *min_balance,
                        });
                    }
                }
            }
        }

        // Conservation invariant gate before committing sandbox -> self.
        debug_assert_eq!(sandbox.total_supply_in_runtime(), pre_supply);
        *self = sandbox;

        Ok(BundleCommitReceipt {
            bundle_id: bundle.bundle_id,
            routing_class,
            legs_executed: bundle.legs.len(),
            total_fuel_used,
        })
    }
}

impl Default for AgiRuntime {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
                    .sacrifice_verify_triple(50 + i as u64 * 10, p, s, t, commit)
                    .unwrap()
            })
            .collect()
    }

    #[test]
    fn test_agi_runtime_express_program_owned_fastpath_and_atomic_rollback() {
        // Adversarial Suite #7a from #29/#56:
        // 1. Deploy custom "AgentRevenueSplit" schema & `.vca` v2 program on the fly (0 hardforks).
        // 2. Verify OwnedFastPath routing vs SharedDag routing classification.
        // 3. Execute atomic multi-leg intent bundle with slippage guard PASS -> exact conservation.
        // 4. Execute bundle where slippage guard FAILS -> 100% atomic rollback (zero partial state!).
        // 5. Malicious program attempting to overdraw escrow or burn > max_fuel -> rejected!
        let mut rt = AgiRuntime::new();
        let treasury = [0x01u8; 32];
        let agent_a = [0x0Au8; 32];
        let agent_b = [0x0Bu8; 32];
        rt.credit_account(treasury, 100_000);

        // Register custom schema: `[split_a, split_b, total_paid]`.
        let schema = AgiSchema::define(
            "AgentRevenueSplit",
            vec!["split_a".into(), "split_b".into(), "total_paid".into()],
            true,
        )
        .unwrap();
        let schema_id = rt.register_schema(schema);

        // Custom `.vca` v2 program:
        //   r1 = field[0] (split_a), r2 = field[1] (split_b)
        //   r3 = input[0] (expected total check)
        //   r4 = r1 + r2
        //   r5 = r4 - r3; AssertZero(r5)   <-- enforces exact split accounting!
        //   EmitTransfer(recip[0], r1); EmitTransfer(recip[1], r2)
        //   field[2] = field[2] + r4; r0 = r4; Halt
        let prog = AgiProgram::compile_and_verify(
            "split_payout_v2",
            schema_id,
            100,
            vec![
                AgiOp::LoadField { dst: 1, field_idx: 0 },
                AgiOp::LoadField { dst: 2, field_idx: 1 },
                AgiOp::LoadInput { dst: 3, input_idx: 0 },
                AgiOp::Add { dst: 4, a: 1, b: 2 },
                AgiOp::Sub { dst: 5, a: 4, b: 3 },
                AgiOp::AssertZero { reg: 5 },
                AgiOp::EmitTransfer { recipient_slot: 0, amount_reg: 1 },
                AgiOp::EmitTransfer { recipient_slot: 1, amount_reg: 2 },
                AgiOp::LoadField { dst: 6, field_idx: 2 },
                AgiOp::Add { dst: 6, a: 6, b: 4 },
                AgiOp::StoreField { field_idx: 2, src: 6 },
                AgiOp::AddConst { dst: 0, a: 4, c: 0 },
                AgiOp::Halt,
            ],
        )
        .unwrap();
        let prog_id = rt.deploy_program(prog).unwrap();

        // Step A: Create an OwnedObject escrow (10,000 vern) on the lock-free OwnedFastPath!
        let create_bundle = AgiIntentBundle {
            bundle_id: 1,
            legs: vec![IntentLeg::CreateObject {
                creator: treasury,
                object_id: 42,
                schema_id,
                owner: ObjectOwner::Address(treasury),
                initial_fields: vec![6_000, 4_000, 0],
                fund_escrow_vern: 10_000,
            }],
        };
        let c_res = rt.execute_intent_bundle(&create_bundle).unwrap();
        assert_eq!(c_res.routing_class, BundleRoutingClass::OwnedFastPath);
        assert_eq!(rt.total_supply_in_runtime(), 100_000);

        // Step B: Bundle whose final SlippageGuard FAILS (agent_b demands >= 5,000, only gets 4,000)
        // -> MUST roll back BOTH the Transfer AND the InvokeProgram atomically!
        let failing_bundle = AgiIntentBundle {
            bundle_id: 2,
            legs: vec![
                IntentLeg::Transfer {
                    from: treasury,
                    to: agent_a,
                    amount: 500,
                },
                IntentLeg::InvokeProgram {
                    caller: treasury,
                    program_id: prog_id,
                    object_id: 42,
                    expected_version: 0,
                    inputs: vec![10_000],
                    recipients: vec![agent_a, agent_b],
                },
                IntentLeg::AssertMinBalance {
                    account: agent_b,
                    min_balance: 5_000,
                },
            ],
        };
        let err = rt.execute_intent_bundle(&failing_bundle).unwrap_err();
        assert!(matches!(err, AgiRuntimeError::SlippageGuardFailed { .. }));
        // Verify 100% atomic rollback: treasury still has 90,000, agents have 0, object v0 intact!
        assert_eq!(rt.balance_of(&treasury), 90_000);
        assert_eq!(rt.balance_of(&agent_a), 0);
        assert_eq!(rt.balance_of(&agent_b), 0);
        assert_eq!(rt.object(42).unwrap().version, 0);
        assert_eq!(rt.object(42).unwrap().escrowed_vern, 10_000);
        assert_eq!(rt.total_supply_in_runtime(), 100_000);

        // Step C: Honest bundle with realistic slippage guard (agent_b >= 4,000) -> commits!
        let ok_bundle = AgiIntentBundle {
            bundle_id: 3,
            legs: vec![
                IntentLeg::Transfer {
                    from: treasury,
                    to: agent_a,
                    amount: 500,
                },
                IntentLeg::InvokeProgram {
                    caller: treasury,
                    program_id: prog_id,
                    object_id: 42,
                    expected_version: 0,
                    inputs: vec![10_000],
                    recipients: vec![agent_a, agent_b],
                },
                IntentLeg::AssertMinBalance {
                    account: agent_b,
                    min_balance: 4_000,
                },
            ],
        };
        let ok_res = rt.execute_intent_bundle(&ok_bundle).unwrap();
        assert_eq!(ok_res.routing_class, BundleRoutingClass::OwnedFastPath);
        assert_eq!(rt.balance_of(&treasury), 89_500);
        assert_eq!(rt.balance_of(&agent_a), 6_500);
        assert_eq!(rt.balance_of(&agent_b), 4_000);
        assert_eq!(rt.object(42).unwrap().version, 1);
        assert_eq!(rt.object(42).unwrap().escrowed_vern, 0);
        assert_eq!(rt.object(42).unwrap().fields[2], 10_000);
        assert_eq!(rt.total_supply_in_runtime(), 100_000);

        // Step D: Fuel exhaustion guard.
        let low_fuel_prog = AgiProgram::compile_and_verify(
            "tiny_fuel",
            schema_id,
            2,
            vec![
                AgiOp::LoadConst { dst: 0, val: 1 },
                AgiOp::LoadConst { dst: 1, val: 2 },
                AgiOp::Mul { dst: 2, a: 0, b: 1 }, // pushes fuel to 6 > 2
                AgiOp::Halt,
            ],
        )
        .unwrap();
        let mut dummy_obj = rt.object(42).unwrap().clone();
        assert_eq!(
            AgiRuntime::execute_express_on_object(&low_fuel_prog, &mut dummy_obj, &[], &[]),
            Err(AgiRuntimeError::FuelExhausted { limit: 2 })
        );
    }

    #[test]
    fn test_agi_runtime_confidential_spdz_program_and_tamper_abort() {
        // Adversarial Suite #7b from #29/#56:
        // Execute a custom `.vca` v2 confidential auction/scoring program over `(N-1)`-of-`N`
        // SPDZ secret shares:
        //   `score = Select(is_vip, input_a * field_weight + 100, input_a * field_weight)`
        //   `AssertZero(score - expected_score)`
        // 15/16 colluding validators learn 0 bits; 1-vern share tamper triggers BlameCertificate!
        let cfg = SpdzCommitteeConfig::default_for_parties(16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let schema = AgiSchema::define("ConfidentialScorer", vec!["weight".into(), "out".into()], true)
            .unwrap();
        let prog = AgiProgram::compile_and_verify(
            "confidential_vip_score",
            schema.schema_id,
            100,
            vec![
                AgiOp::LoadInput { dst: 1, input_idx: 0 }, // input_a = 12
                AgiOp::LoadField { dst: 2, field_idx: 0 }, // weight = 7
                AgiOp::Mul { dst: 3, a: 1, b: 2 },         // base = 84
                AgiOp::AddConst { dst: 4, a: 3, c: 100 },  // vip_score = 184
                AgiOp::LoadInput { dst: 5, input_idx: 1 }, // is_vip in {0, 1}
                AgiOp::Select {
                    dst: 0,
                    cond: 5,
                    if_nonzero: 4,
                    if_zero: 3,
                },
                AgiOp::StoreField { field_idx: 1, src: 0 },
                AgiOp::LoadInput { dst: 6, input_idx: 2 }, // expected_score
                AgiOp::Sub { dst: 7, a: 0, b: 6 },
                AgiOp::AssertZero { reg: 7 },
                AgiOp::Halt,
            ],
        )
        .unwrap();
        assert_eq!(prog.spdz_triples_required(), 3);

        let secret_fields = vec![engine.deal_secret(7).unwrap(), engine.deal_secret(0).unwrap()];
        let secret_inputs = vec![
            engine.deal_secret(12).unwrap(),
            engine.deal_secret(1).unwrap(),   // is_vip = 1 -> score = 184
            engine.deal_secret(184).unwrap(), // expected = 184
        ];

        let receipt = AgiRuntime::execute_confidential_spdz(
            8000,
            &engine,
            &prog,
            &secret_fields,
            &secret_inputs,
            make_triples(&engine, 3, &commit),
            &commit,
        )
        .unwrap();
        let opened_out = engine
            .open_and_mac_check(8500, &receipt.output_reg0, &commit)
            .unwrap();
        assert_eq!(opened_out, 184);

        // Wrong expected score -> AssertZero fails cleanly!
        let bad_inputs = vec![
            engine.deal_secret(12).unwrap(),
            engine.deal_secret(0).unwrap(), // is_vip = 0 -> score = 84 != 184
            engine.deal_secret(184).unwrap(),
        ];
        let assert_err = AgiRuntime::execute_confidential_spdz(
            8600,
            &engine,
            &prog,
            &secret_fields,
            &bad_inputs,
            make_triples(&engine, 3, &commit),
            &commit,
        )
        .err()
        .expect("mismatched AssertZero must fail");
        assert!(matches!(assert_err, AgiRuntimeError::AssertionFailed { .. }));

        // Tamper 1 vern on a party's SPDZ share -> immediate BlameCertificate abort!
        let mut tampered_fields = secret_fields.clone();
        tampered_fields[0].shares_mut()[9].value =
            add_mod(tampered_fields[0].shares()[9].value, 1);
        let tamper_err = AgiRuntime::execute_confidential_spdz(
            8900,
            &engine,
            &prog,
            &tampered_fields,
            &secret_inputs,
            make_triples(&engine, 3, &commit),
            &commit,
        )
        .err()
        .expect("tampered SPDZ field share must abort");
        assert!(matches!(
            tamper_err,
            AgiRuntimeError::Blame(BlameCertificate {
                reason: CheaterReason::GlobalMacCheckAbort,
                ..
            })
        ));
    }
}
