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
//!   `escrowed_vern`: programs can NEVER mint VRNM.
//! - **All-or-Nothing Atomic `AgiIntentBundle`**: Multi-leg composable intents with slippage/MEV
//!   guards roll back 100% of state mutations if ANY leg fails.
//! - **Sui-Beating `Owned` vs `Shared` Routing (`#30`)**: `BundleRoutingClass` statically routes
//!   pure `OwnedObject` bundles onto the lock-free 1-RTT shard lane.
//!
//! Zero external crates.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::agent_capability::{
    AgentCapabilityCert, CAP_DOMAIN_AGI_PROGRAM, CapabilityLedgerTracker, CapabilityRevocation,
    DelegatedSpendRequest,
};
use crate::ct_hardening::{ct_eq_u128, ct_select_u128};
use crate::field::{PRIME_P, add_mod, mul_mod, random_nonzero_field_elem, sub_mod};
use crate::keccak::{Sha3_256, ct_eq_32, sha3_256_domain};
use crate::ots_sig::{
    OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, TxDomain,
    verify_ots_signature,
};
use crate::spdz_mpc::{
    AuthBeaverTriple, AuthValue, BlameCertificate, SpdzCommitmentScheme, SpdzError,
    SpdzProtocolEngine,
};

/// Default Vernam mainnet chain ID for [`AgiRuntime::new`].
pub const DEFAULT_AGI_CHAIN_ID: u64 = 0x5652_4E4D_0000_0001;

/// Number of virtual field registers in the `.vca` v2 AGI VM.
pub const AGI_VM_NUM_REGS: usize = 64;

/// Maximum permitted fuel per program invocation (`65,536`).
pub const MAX_PROGRAM_FUEL: u32 = 65_536;

/// Maximum instructions permitted in a deployed `.vca` v2 program (`4,096`).
pub const MAX_PROGRAM_OPS: usize = 4_096;

/// Maximum fields permitted per [`AgiObject`] (`64`).
pub const MAX_OBJECT_FIELDS: usize = 64;

/// Maximum byte length permitted for schema, field, and program identifiers (`256 B`, closing L-07
/// `u16` length truncation hash collisions).
pub const MAX_IDENTIFIER_BYTES: usize = 256;

/// Maximum legs permitted in a single [`AgiIntentBundle`] (M-10).
pub const MAX_BUNDLE_LEGS: usize = 64;

/// Fuel cost metered per principal WOTS+ signature verified in [`AgiRuntime::execute_intent_bundle`]
/// (H-22: prevents zero-fuel WOTS+ verification CPU DoS).
pub const PRINCIPAL_SIG_VERIFY_FUEL: u32 = NON_VM_LEG_FUEL;

/// Maximum aggregate fuel permitted across all legs of a single [`AgiIntentBundle`] (M-10).
pub const MAX_BUNDLE_FUEL: u32 = 131_072;

/// Flat deterministic fuel charged for each non-VM intent leg (`Transfer`, `CreateObject`,
/// `CreateProgramBoundObject`, `AssertMinBalance`; M-10).
pub const NON_VM_LEG_FUEL: u32 = 10;

/// Errors returned by [`AgiRuntime`] deployment, validation, or execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AgiRuntimeError {
    InvalidProgram(&'static str),
    ProgramNotFound,
    DuplicateProgramId([u8; 32]),
    DuplicateSchemaId([u8; 32]),
    SchemaNotFound,
    ObjectNotFound(u64),
    DuplicateObjectId(u64),
    UnauthorizedOwner,
    VersionMismatch { expected: u64, actual: u64 },
    FuelExhausted { limit: u32 },
    TooManyBundleLegs { count: usize, max: usize },
    ArithmeticOverflow,
    ConservationViolated,
    AssertionFailed { pc: usize },
    /// Opaque assertion failure in Confidential SPDZ mode (M-03: leaks zero instruction `pc`
    /// and zero predicate ordering!).
    ConfidentialAssertionFailed,
    /// Schema forbids confidential SPDZ execution (`schema.confidential_allowed == false`, M-03).
    ConfidentialModeDisallowed,
    /// Intent bundle was already executed (C-16 anti-replay).
    BundleReplayDetected(u64),
    /// Attempted non-monotonic epoch regression (`attempted < current`, H-16).
    EpochRegression { current: u64, attempted: u64 },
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
        if name.is_empty()
            || name.len() > MAX_IDENTIFIER_BYTES
            || field_names.len() > MAX_OBJECT_FIELDS
            || field_names
                .iter()
                .any(|f| f.is_empty() || f.len() > MAX_IDENTIFIER_BYTES)
        {
            return Err(AgiRuntimeError::InvalidProgram(
                "schema/field identifier length out of 1..=256 or > MAX_OBJECT_FIELDS",
            ));
        }
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AGI_SCHEMA_V2");
        // H-19: Explicitly length-prefix `name` so `name` can never collide with
        // `(confidential_allowed, field_names.len())` across distinct schemas.
        h.update(&(name.len() as u32).to_le_bytes());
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
    /// C-25: Immutable authorized `program_id` allowlist. Mandatory (`Some`) for ALL
    /// `ObjectOwner::Shared` objects so arbitrary third-party programs targeting the same
    /// `schema_id` can NEVER drain shared object escrows or corrupt fields!
    pub authorized_program_id: Option<[u8; 32]>,
    pub owner: ObjectOwner,
    pub version: u64,
    pub fields: Vec<u128>,
    pub escrowed_vern: u64,
}

impl AgiObject {
    /// Derive the `#30` [`ObjectAccessKind`] routing descriptor for this object.
    pub fn access_kind(&self, mutable: bool) -> ObjectAccessKind {
        match self.owner {
            ObjectOwner::Address(addr) => {
                let owner_id = u32::from_le_bytes([addr[0], addr[1], addr[2], addr[3]]);
                ObjectAccessKind::Owned {
                    object_id: self.object_id,
                    owner_id,
                    expected_version: self.version,
                }
            }
            // M-03: Capability objects share mutable CapabilityLedgerTracker budget/revocation
            // state across objects and MUST route through SharedDag (never lock-free OwnedFastPath)!
            ObjectOwner::Capability(_) | ObjectOwner::Shared => ObjectAccessKind::Shared {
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
    /// M-10: Deterministic canonical binary encoding of a single `AgiOp` (replacing unstable
    /// Rust `Debug` formatting for `program_id` derivation).
    fn encode_op_canonical(out: &mut Vec<u8>, op: &AgiOp) {
        match *op {
            AgiOp::LoadConst { dst, val } => {
                out.push(0x01);
                out.push(dst);
                out.extend_from_slice(&val.to_le_bytes());
            }
            AgiOp::LoadInput { dst, input_idx } => {
                out.push(0x02);
                out.push(dst);
                out.push(input_idx);
            }
            AgiOp::LoadField { dst, field_idx } => {
                out.push(0x03);
                out.push(dst);
                out.push(field_idx);
            }
            AgiOp::StoreField { field_idx, src } => {
                out.push(0x04);
                out.push(field_idx);
                out.push(src);
            }
            AgiOp::Add { dst, a, b } => {
                out.push(0x05);
                out.extend_from_slice(&[dst, a, b]);
            }
            AgiOp::Sub { dst, a, b } => {
                out.push(0x06);
                out.extend_from_slice(&[dst, a, b]);
            }
            AgiOp::Mul { dst, a, b } => {
                out.push(0x07);
                out.extend_from_slice(&[dst, a, b]);
            }
            AgiOp::AddConst { dst, a, c } => {
                out.push(0x08);
                out.push(dst);
                out.push(a);
                out.extend_from_slice(&c.to_le_bytes());
            }
            AgiOp::Scale { dst, a, c } => {
                out.push(0x09);
                out.push(dst);
                out.push(a);
                out.extend_from_slice(&c.to_le_bytes());
            }
            AgiOp::Select {
                dst,
                cond,
                if_nonzero,
                if_zero,
            } => {
                out.push(0x0A);
                out.extend_from_slice(&[dst, cond, if_nonzero, if_zero]);
            }
            AgiOp::AssertZero { reg } => {
                out.push(0x0B);
                out.push(reg);
            }
            AgiOp::AssertLtU64 { a, b } => {
                out.push(0x0C);
                out.extend_from_slice(&[a, b]);
            }
            AgiOp::EmitTransfer {
                recipient_slot,
                amount_reg,
            } => {
                out.push(0x0D);
                out.extend_from_slice(&[recipient_slot, amount_reg]);
            }
            AgiOp::Halt => {
                out.push(0x0E);
            }
        }
    }

    /// Compute canonical deterministic `program_id` using length-prefixed binary encoding (M-10).
    pub fn compute_program_id(
        name: &str,
        schema_id: &[u8; 32],
        max_fuel: u32,
        code: &[AgiOp],
    ) -> [u8; 32] {
        let mut raw = Vec::with_capacity(64 + code.len() * 18);
        raw.extend_from_slice(&(name.len() as u32).to_le_bytes());
        raw.extend_from_slice(name.as_bytes());
        raw.extend_from_slice(schema_id);
        raw.extend_from_slice(&max_fuel.to_le_bytes());
        raw.extend_from_slice(&(code.len() as u32).to_le_bytes());
        for op in code {
            Self::encode_op_canonical(&mut raw, op);
        }
        sha3_256_domain(b"VRNM_AGI_PROG_V2", &raw)
    }

    /// Re-verify bytecode invariants and `program_id` integrity (H-19: defeats direct struct
    /// field mutation bypassing `compile_and_verify`).
    pub fn verify_bytecode_and_id(&self) -> Result<(), AgiRuntimeError> {
        if self.name.is_empty()
            || self.name.len() > MAX_IDENTIFIER_BYTES
            || self.code.is_empty()
            || self.code.len() > MAX_PROGRAM_OPS
        {
            return Err(AgiRuntimeError::InvalidProgram(
                "program name length out of 1..=256 or code size out of bounds",
            ));
        }
        if self.max_fuel == 0 || self.max_fuel > MAX_PROGRAM_FUEL {
            return Err(AgiRuntimeError::InvalidProgram(
                "max_fuel must be in 1..=65536",
            ));
        }
        for op in &self.code {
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
                    if (dst as usize) >= AGI_VM_NUM_REGS
                        || (field_idx as usize) >= MAX_OBJECT_FIELDS
                    {
                        return Err(AgiRuntimeError::InvalidProgram("invalid LoadField"));
                    }
                }
                AgiOp::StoreField { field_idx, src } => {
                    if (src as usize) >= AGI_VM_NUM_REGS
                        || (field_idx as usize) >= MAX_OBJECT_FIELDS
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
        let expected_id = Self::compute_program_id(&self.name, &self.schema_id, self.max_fuel, &self.code);
        if self.program_id != expected_id {
            return Err(AgiRuntimeError::InvalidProgram("program_id digest mismatch"));
        }
        Ok(())
    }

    /// Statically validate and package a new `.vca` v2 AGI program.
    pub fn compile_and_verify(
        name: impl Into<String>,
        schema_id: [u8; 32],
        max_fuel: u32,
        code: Vec<AgiOp>,
    ) -> Result<Self, AgiRuntimeError> {
        let name = name.into();
        let program_id = Self::compute_program_id(&name, &schema_id, max_fuel, &code);
        let prog = Self {
            program_id,
            name,
            schema_id,
            max_fuel,
            code,
        };
        prog.verify_bytecode_and_id()?;
        Ok(prog)
    }

    /// Count how many SPDZ Beaver triples are required to execute this program in Confidential
    /// SPDZ mode (`1` per `Mul`, `2` per `Select` [1 boolean check `cond*(cond-1)` + 1 mux multiply],
    /// plus `1` single final blinding triple for the batched Schwartz-Zippel RLC whenever the
    /// program contains at least one `Select` or `AssertZero`; closing M-03!).
    pub fn spdz_triples_required(&self) -> usize {
        let mut triples = 0usize;
        let mut has_check = false;
        for op in &self.code {
            match op {
                AgiOp::Mul { .. } => triples += 1,
                AgiOp::Select { .. } => {
                    triples += 2;
                    has_check = true;
                }
                AgiOp::AssertZero { .. } => {
                    has_check = true;
                }
                _ => {}
            }
        }
        if has_check {
            triples += 1;
        }
        triples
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
    /// Create a new typed [`AgiObject`] funded from `creator`'s balance (Owned or Immutable).
    ///
    /// C-25: `ObjectOwner::Shared` objects MUST use [`IntentLeg::CreateProgramBoundObject`] so an
    /// immutable authorized `program_id` is permanently bound to the shared object!
    CreateObject {
        creator: [u8; 32],
        object_id: u64,
        schema_id: [u8; 32],
        owner: ObjectOwner,
        initial_fields: Vec<u128>,
        fund_escrow_vern: u64,
    },
    /// Create a typed [`AgiObject`] permanently bound to a single authorized `program_id` (C-25:
    /// mandatory for `ObjectOwner::Shared` objects so arbitrary third-party programs cannot drain
    /// shared object escrows or corrupt state).
    CreateProgramBoundObject {
        creator: [u8; 32],
        object_id: u64,
        schema_id: [u8; 32],
        program_id: [u8; 32],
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
    /// H-17: Reclaim remaining escrowed vern from an `ObjectOwner::Capability(cert_id)` object
    /// back to `recipient`, strictly authorized by the capability certificate's root owner
    /// (`caller == cert.owner_pubkey.root`), preventing permanent escrow lockup on revocation,
    /// expiry, or cap exhaustion!
    ReclaimCapabilityEscrow {
        caller: [u8; 32],
        object_id: u64,
        expected_version: u64,
        recipient: [u8; 32],
    },
}

/// Atomic all-or-nothing composable multi-leg AGI intent bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgiIntentBundle {
    pub bundle_id: u64,
    pub legs: Vec<IntentLeg>,
}

impl AgiIntentBundle {
    /// Canonical domain-separated SHA3-256 digest committing to `chain_id`, `bundle_id`, and every
    /// field of every [`IntentLeg`] (C-16: binds all principal WOTS+ signatures and capability
    /// `DelegatedSpendRequest::memo_hash` values to this exact bundle).
    pub fn canonical_digest(&self, chain_id: u64) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AGI_BUNDLE_V1");
        h.update(&chain_id.to_le_bytes());
        h.update(&self.bundle_id.to_le_bytes());
        h.update(&(self.legs.len() as u64).to_le_bytes());
        let feed_owner = |h: &mut Sha3_256, owner: &ObjectOwner| match owner {
            ObjectOwner::Address(a) => {
                h.update(&[0x01]);
                h.update(a);
            }
            ObjectOwner::Capability(c) => {
                h.update(&[0x02]);
                h.update(c);
            }
            ObjectOwner::Shared => h.update(&[0x03]),
            ObjectOwner::Immutable => h.update(&[0x04]),
        };
        for leg in &self.legs {
            match leg {
                IntentLeg::Transfer { from, to, amount } => {
                    h.update(&[0x10]);
                    h.update(from);
                    h.update(to);
                    h.update(&amount.to_le_bytes());
                }
                IntentLeg::CreateObject {
                    creator,
                    object_id,
                    schema_id,
                    owner,
                    initial_fields,
                    fund_escrow_vern,
                } => {
                    h.update(&[0x11]);
                    h.update(creator);
                    h.update(&object_id.to_le_bytes());
                    h.update(schema_id);
                    feed_owner(&mut h, owner);
                    h.update(&(initial_fields.len() as u64).to_le_bytes());
                    for &f in initial_fields {
                        h.update(&f.to_le_bytes());
                    }
                    h.update(&fund_escrow_vern.to_le_bytes());
                }
                IntentLeg::CreateProgramBoundObject {
                    creator,
                    object_id,
                    schema_id,
                    program_id,
                    owner,
                    initial_fields,
                    fund_escrow_vern,
                } => {
                    h.update(&[0x12]);
                    h.update(creator);
                    h.update(&object_id.to_le_bytes());
                    h.update(schema_id);
                    h.update(program_id);
                    feed_owner(&mut h, owner);
                    h.update(&(initial_fields.len() as u64).to_le_bytes());
                    for &f in initial_fields {
                        h.update(&f.to_le_bytes());
                    }
                    h.update(&fund_escrow_vern.to_le_bytes());
                }
                IntentLeg::InvokeProgram {
                    caller,
                    program_id,
                    object_id,
                    expected_version,
                    inputs,
                    recipients,
                } => {
                    h.update(&[0x13]);
                    h.update(caller);
                    h.update(program_id);
                    h.update(&object_id.to_le_bytes());
                    h.update(&expected_version.to_le_bytes());
                    h.update(&(inputs.len() as u64).to_le_bytes());
                    for &inp in inputs {
                        h.update(&inp.to_le_bytes());
                    }
                    h.update(&(recipients.len() as u64).to_le_bytes());
                    for r in recipients {
                        h.update(r);
                    }
                }
                IntentLeg::AssertMinBalance {
                    account,
                    min_balance,
                } => {
                    h.update(&[0x14]);
                    h.update(account);
                    h.update(&min_balance.to_le_bytes());
                }
                IntentLeg::ReclaimCapabilityEscrow {
                    caller,
                    object_id,
                    expected_version,
                    recipient,
                } => {
                    h.update(&[0x15]);
                    h.update(caller);
                    h.update(&object_id.to_le_bytes());
                    h.update(&expected_version.to_le_bytes());
                    h.update(recipient);
                }
            }
        }
        h.finalize()
    }
}

/// Cryptographic WOTS+ principal signature authorizing an [`AgiIntentBundle`] (C-16).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrincipalBundleSig {
    pub pubkey: OtsPublicKey,
    pub sig: OtsSignature,
}

impl PrincipalBundleSig {
    /// Sign `bundle.canonical_digest(chain_id)` by consuming a durably `fsync`-burned
    /// [`vernam_persist::OneTimeOtsLeaf`] capability token (`CRIT-01` / `M-17`).
    ///
    /// Canonical production entrypoint on mainnet builds: guarantees the WOTS+ leaf index was
    /// durably burned in the WAL before any hash-chain preimage is revealed.
    pub fn sign_with_verified_leaf(
        tree: &OtsMerkleTree,
        seed: &OtsSecretSeed,
        leaf: vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        bundle: &AgiIntentBundle,
    ) -> Result<Self, OtsError> {
        let digest = bundle.canonical_digest(chain_id);
        let sig =
            tree.sign_with_verified_leaf(seed, leaf, TxDomain::Express, chain_id, &digest)?;
        Ok(Self {
            pubkey: tree.public_key(),
            sig,
        })
    }

    /// Sign `bundle.canonical_digest(chain_id)` using raw WOTS+ `leaf_index` (restricted to
    /// test/bench-sim builds; mainnet builds MUST use [`Self::sign_with_verified_leaf`], `M-17`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn sign(
        tree: &OtsMerkleTree,
        seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        bundle: &AgiIntentBundle,
    ) -> Result<Self, OtsError> {
        let digest = bundle.canonical_digest(chain_id);
        let sig = tree.sign_leaf_raw(seed, leaf_index, TxDomain::Express, chain_id, &digest)?;
        Ok(Self {
            pubkey: tree.public_key(),
            sig,
        })
    }
}

/// Cryptographic authentication envelope required for every [`AgiRuntime::execute_intent_bundle`]
/// call (closing C-16).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BundleAuth {
    /// WOTS+ signatures from account principals (`Transfer::from`, `Create*::creator`,
    /// `InvokeProgram::caller` for `Address`/`Shared` objects, `ReclaimCapabilityEscrow::caller`,
    /// and zero-outflow `Capability` invocations).
    pub principal_sigs: Vec<PrincipalBundleSig>,
    /// Agent-signed [`DelegatedSpendRequest`]s authorizing `ObjectOwner::Capability(cert_id)`
    /// `InvokeProgram` legs with non-zero outflows (verified and leaf-burned via
    /// [`CapabilityLedgerTracker::authorize_and_record_spend`], with `memo_hash == bundle_digest`).
    pub capability_spends: Vec<DelegatedSpendRequest>,
}

impl BundleAuth {
    pub const fn new() -> Self {
        Self {
            principal_sigs: Vec::new(),
            capability_spends: Vec::new(),
        }
    }

    pub fn with_principal_sig(mut self, sig: PrincipalBundleSig) -> Self {
        self.principal_sigs.push(sig);
        self
    }

    pub fn with_capability_spend(mut self, req: DelegatedSpendRequest) -> Self {
        self.capability_spends.push(req);
        self
    }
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
    chain_id: u64,
    schemas: BTreeMap<[u8; 32], AgiSchema>,
    programs: BTreeMap<[u8; 32], AgiProgram>,
    objects: BTreeMap<u64, AgiObject>,
    balances: BTreeMap<[u8; 32], u64>,
    capability_tracker: Option<CapabilityLedgerTracker>,
    current_epoch: u64,
    /// Persistent anti-replay set of executed canonical bundle digests (C-16).
    executed_bundle_digests: BTreeSet<[u8; 32]>,
    /// Persistent set of burned principal WOTS+ `(pubkey_root, leaf_index)` pairs (C-16).
    spent_principal_leaves: BTreeSet<([u8; 32], u32)>,
}

impl AgiRuntime {
    pub const fn new() -> Self {
        Self::new_for_chain(DEFAULT_AGI_CHAIN_ID)
    }

    pub const fn new_for_chain(chain_id: u64) -> Self {
        Self {
            chain_id,
            schemas: BTreeMap::new(),
            programs: BTreeMap::new(),
            objects: BTreeMap::new(),
            balances: BTreeMap::new(),
            capability_tracker: None,
            current_epoch: 0,
            executed_bundle_digests: BTreeSet::new(),
            spent_principal_leaves: BTreeSet::new(),
        }
    }

    /// Construct an [`AgiRuntime`] seeded strictly from an immutable genesis balance allocation.
    /// Production builds have ZERO post-construction unauthenticated minting (`credit_account`
    /// is compiled only under `test` or `feature = "bench-sim"`).
    pub fn from_genesis_balances(
        chain_id: u64,
        genesis_balances: &[([u8; 32], u64)],
    ) -> Result<Self, AgiRuntimeError> {
        let mut rt = Self::new_for_chain(chain_id);
        let mut total: u64 = 0;
        for &(account, amount) in genesis_balances {
            total = total
                .checked_add(amount)
                .ok_or(AgiRuntimeError::ArithmeticOverflow)?;
            if total > crate::tokenomics::MAX_SUPPLY {
                return Err(AgiRuntimeError::ConservationViolated);
            }
            let entry = rt.balances.entry(account).or_insert(0);
            *entry = entry
                .checked_add(amount)
                .ok_or(AgiRuntimeError::ArithmeticOverflow)?;
        }
        Ok(rt)
    }

    #[inline]
    pub const fn chain_id(&self) -> u64 {
        self.chain_id
    }

    /// Attach a [`CapabilityLedgerTracker`] enforcing revocation, epoch window, domain bit,
    /// recipient allowlist, and spend caps on every `ObjectOwner::Capability(cert_id)` invocation
    /// (M-09 / L-11 / R15 HIGH-14: strictly requires `tracker.chain_id() == self.chain_id` and
    /// zero overlap with already-burned `spent_principal_leaves`).
    pub fn attach_capability_tracker(
        &mut self,
        tracker: CapabilityLedgerTracker,
    ) -> Result<(), AgiRuntimeError> {
        if tracker.chain_id() != self.chain_id {
            return Err(AgiRuntimeError::UnauthorizedOwner);
        }
        if self
            .spent_principal_leaves
            .iter()
            .any(|(root, leaf)| tracker.is_leaf_spent(root, *leaf))
        {
            return Err(AgiRuntimeError::UnauthorizedOwner);
        }
        self.capability_tracker = Some(tracker);
        Ok(())
    }

    pub fn capability_tracker(&self) -> Option<&CapabilityLedgerTracker> {
        self.capability_tracker.as_ref()
    }

    /// H-22: Register an [`AgentCapabilityCert`] through `AgiRuntime` while enforcing unified
    /// WOTS+ spent-leaf tracking across `spent_principal_leaves` and `CapabilityLedgerTracker`.
    pub fn register_capability_cert(
        &mut self,
        cert: AgentCapabilityCert,
    ) -> Result<(), AgiRuntimeError> {
        let owner_leaf_key = (cert.owner_pubkey.root, cert.owner_sig.leaf_index);
        if self.spent_principal_leaves.contains(&owner_leaf_key) {
            return Err(AgiRuntimeError::UnauthorizedOwner);
        }
        let tracker = self
            .capability_tracker
            .as_mut()
            .ok_or(AgiRuntimeError::UnauthorizedOwner)?;
        if tracker.chain_id() != self.chain_id {
            return Err(AgiRuntimeError::UnauthorizedOwner);
        }
        tracker
            .register_cert(cert)
            .map_err(|_| AgiRuntimeError::UnauthorizedOwner)?;
        self.spent_principal_leaves.insert(owner_leaf_key);
        Ok(())
    }

    /// H-22: Apply a root-signed [`CapabilityRevocation`] through `AgiRuntime` while enforcing
    /// unified WOTS+ spent-leaf tracking across `spent_principal_leaves` and `CapabilityLedgerTracker`.
    pub fn apply_capability_revocation(
        &mut self,
        rev: &CapabilityRevocation,
    ) -> Result<(), AgiRuntimeError> {
        let tracker = self
            .capability_tracker
            .as_mut()
            .ok_or(AgiRuntimeError::UnauthorizedOwner)?;
        if tracker.chain_id() != self.chain_id {
            return Err(AgiRuntimeError::UnauthorizedOwner);
        }
        let cert = tracker
            .cert(&rev.cert_id)
            .ok_or(AgiRuntimeError::UnauthorizedOwner)?;
        let owner_leaf_key = (cert.owner_pubkey.root, rev.owner_sig.leaf_index);
        if self.spent_principal_leaves.contains(&owner_leaf_key) {
            return Err(AgiRuntimeError::UnauthorizedOwner);
        }
        tracker
            .apply_revocation(rev, self.current_epoch)
            .map_err(|_| AgiRuntimeError::UnauthorizedOwner)?;
        self.spent_principal_leaves.insert(owner_leaf_key);
        Ok(())
    }

    /// Monotonically advance the consensus epoch enforced on `ObjectOwner::Capability` invocations
    /// (H-16: strictly rejects backward epoch regression `epoch < self.current_epoch`!).
    pub fn set_current_epoch(&mut self, epoch: u64) -> Result<(), AgiRuntimeError> {
        if epoch < self.current_epoch {
            return Err(AgiRuntimeError::EpochRegression {
                current: self.current_epoch,
                attempted: epoch,
            });
        }
        if let Some(tracker) = self.capability_tracker.as_mut() {
            tracker
                .advance_epoch(epoch)
                .map_err(|_| AgiRuntimeError::EpochRegression {
                    current: tracker.last_epoch(),
                    attempted: epoch,
                })?;
        }
        self.current_epoch = epoch;
        Ok(())
    }

    #[inline]
    pub fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    /// Credit test/simulation balance for an account.
    /// Restricted strictly to `#[cfg(any(test, feature = "bench-sim"))]` so production builds
    /// have ZERO unauthenticated runtime minting; use [`Self::from_genesis_balances`] instead.
    #[cfg(any(test, feature = "bench-sim"))]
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
    /// H-19 / M-09: Routes through [`Self::try_register_schema`] so forged `schema_id` digests
    /// and oversized `field_names` lists (`> MAX_OBJECT_FIELDS`) are never inserted. If an
    /// identical valid `schema_id` is already registered, returns the existing id idempotently;
    /// invalid schemas are rejected without insertion and return `[0u8; 32]`.
    pub fn register_schema(&mut self, schema: AgiSchema) -> [u8; 32] {
        match self.try_register_schema(schema) {
            Ok(id) => id,
            Err(AgiRuntimeError::DuplicateSchemaId(existing)) => existing,
            Err(_) => [0u8; 32],
        }
    }

    /// Strictly register a new [`AgiSchema`], returning `Err(DuplicateSchemaId)` if `schema_id`
    /// already exists (H-19).
    pub fn try_register_schema(&mut self, schema: AgiSchema) -> Result<[u8; 32], AgiRuntimeError> {
        let expected = AgiSchema::define(
            schema.name.clone(),
            schema.field_names.clone(),
            schema.confidential_allowed,
        )?;
        if expected.schema_id != schema.schema_id {
            return Err(AgiRuntimeError::InvalidProgram("schema_id digest mismatch"));
        }
        if self.schemas.contains_key(&schema.schema_id) {
            return Err(AgiRuntimeError::DuplicateSchemaId(schema.schema_id));
        }
        let id = schema.schema_id;
        self.schemas.insert(id, schema);
        Ok(id)
    }

    /// Deploy a statically verified `.vca` v2 [`AgiProgram`] bound to an existing schema.
    /// H-19: Re-verifies bytecode invariants and `program_id`, and rejects duplicate deployments!
    pub fn deploy_program(&mut self, program: AgiProgram) -> Result<[u8; 32], AgiRuntimeError> {
        program.verify_bytecode_and_id()?;
        if !self.schemas.contains_key(&program.schema_id) {
            return Err(AgiRuntimeError::SchemaNotFound);
        }
        if self.programs.contains_key(&program.program_id) {
            return Err(AgiRuntimeError::DuplicateProgramId(program.program_id));
        }
        let id = program.program_id;
        self.programs.insert(id, program);
        Ok(id)
    }

    /// Statically classify whether `bundle` can execute on the lock-free 1-RTT `OwnedFastPath`
    /// shard lane or requires the pipelined `SharedDag` lane (`#30`, M-08, M-10).
    ///
    /// Routes to `SharedDag` whenever ANY leg touches a `Shared` object, references an unknown
    /// object, or debits/credits/asserts across > 1 distinct 256-bit owner address (including
    /// `Transfer.to`, `InvokeProgram.caller`, `InvokeProgram.recipients`, and
    /// `AssertMinBalance.account`).
    pub fn classify_bundle_routing(&self, bundle: &AgiIntentBundle) -> BundleRoutingClass {
        let mut primary_owner: Option<[u8; 32]> = None;
        let mut check_owner = |addr: [u8; 32]| -> bool {
            match primary_owner {
                None => {
                    primary_owner = Some(addr);
                    true
                }
                Some(prev) => prev == addr,
            }
        };
        for leg in &bundle.legs {
            match leg {
                IntentLeg::Transfer { from, to, .. } => {
                    if !check_owner(*from) || !check_owner(*to) {
                        return BundleRoutingClass::SharedDag;
                    }
                }
                IntentLeg::CreateObject { .. }
                | IntentLeg::CreateProgramBoundObject { .. }
                | IntentLeg::ReclaimCapabilityEscrow { .. } => {
                    // M-16 / H-17: Object creation allocates global `object_id` keys in
                    // `self.objects` and capability reclamation mutates capability-owned objects,
                    // so BOTH MUST route through coordinated `SharedDag` consensus!
                    return BundleRoutingClass::SharedDag;
                }
                IntentLeg::InvokeProgram {
                    caller,
                    object_id,
                    recipients,
                    ..
                } => {
                    if !check_owner(*caller) {
                        return BundleRoutingClass::SharedDag;
                    }
                    if let Some(obj) = self.objects.get(object_id) {
                        match obj.owner {
                            ObjectOwner::Shared | ObjectOwner::Capability(_) => {
                                return BundleRoutingClass::SharedDag;
                            }
                            ObjectOwner::Address(a) => {
                                if !check_owner(a) {
                                    return BundleRoutingClass::SharedDag;
                                }
                            }
                            ObjectOwner::Immutable => {}
                        }
                    } else {
                        return BundleRoutingClass::SharedDag;
                    }
                    for r in recipients {
                        if !check_owner(*r) {
                            return BundleRoutingClass::SharedDag;
                        }
                    }
                }
                IntentLeg::AssertMinBalance { account, .. } => {
                    if !check_owner(*account) {
                        return BundleRoutingClass::SharedDag;
                    }
                }
            }
        }
        BundleRoutingClass::OwnedFastPath
    }

    /// Execute a deployed `.vca` v2 [`AgiProgram`] in nanosecond Express mode on `object`.
    ///
    /// - C-25: Enforces `object.authorized_program_id == Some(program.program_id)` for ALL
    ///   `ObjectOwner::Shared` objects and whenever an object binds an authorized program!
    /// - H-19: Re-verifies bytecode invariants and stages ALL field/escrow mutations locally,
    ///   committing to `object` ONLY on clean completion (zero escrow burn on abort!).
    pub fn execute_express_on_object(
        program: &AgiProgram,
        object: &mut AgiObject,
        inputs: &[u128],
        recipients: &[[u8; 32]],
    ) -> Result<ExpressExecReceipt, AgiRuntimeError> {
        program.verify_bytecode_and_id()?;
        if object.schema_id != program.schema_id {
            return Err(AgiRuntimeError::SchemaNotFound);
        }
        // L-11: Reject any non-canonical object field (`>= PRIME_P`) before execution so `PRIME_P`
        // can never behave as non-zero in `AssertZero` / `Select`!
        if object.fields.iter().any(|&v| v >= PRIME_P) {
            return Err(AgiRuntimeError::InvalidFieldValue);
        }
        // C-25 & L-06: Enforce immutability AND program binding on Shared/program-bound objects!
        match (object.owner, object.authorized_program_id) {
            (ObjectOwner::Immutable, _) => return Err(AgiRuntimeError::UnauthorizedOwner),
            (ObjectOwner::Shared, Some(bound_pid)) if bound_pid == program.program_id => {}
            (ObjectOwner::Shared, _) => return Err(AgiRuntimeError::UnauthorizedOwner),
            (_, Some(bound_pid)) if bound_pid != program.program_id => {
                return Err(AgiRuntimeError::UnauthorizedOwner);
            }
            _ => {}
        }

        let mut regs = [0u128; AGI_VM_NUM_REGS];
        let mut staged_fields = object.fields.clone();
        let mut staged_escrow = object.escrowed_vern;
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
                    let v = *staged_fields
                        .get(field_idx as usize)
                        .ok_or(AgiRuntimeError::InvalidFieldValue)?;
                    regs[dst as usize] = v;
                }
                AgiOp::StoreField { field_idx, src } => {
                    let slot = staged_fields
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
                    if amt > staged_escrow {
                        return Err(AgiRuntimeError::InsufficientEscrow {
                            have: staged_escrow,
                            need: amt,
                        });
                    }
                    staged_escrow -= amt;
                    transfers.push((recip, amt));
                }
                AgiOp::Halt => break,
            }
        }

        let next_version = object
            .version
            .checked_add(1)
            .ok_or(AgiRuntimeError::ArithmeticOverflow)?;
        // H-19: Commit staged fields & escrow atomically ONLY after clean execution!
        object.fields = staged_fields;
        object.escrowed_vern = staged_escrow;
        object.version = next_version;
        Ok(ExpressExecReceipt {
            fuel_used,
            transfers,
            output_reg0: regs[0],
        })
    }

    /// Execute a deployed `.vca` v2 [`AgiProgram`] in Confidential SPDZ mode while enforcing
    /// `schema.confidential_allowed`, deployed-program registration, and exact field-count bounds
    /// against the registered [`AgiSchema`] (M-03, M-14).
    #[allow(clippy::too_many_arguments)]
    pub fn execute_confidential_spdz_for_schema<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        engine: &SpdzProtocolEngine,
        program: &AgiProgram,
        secret_fields: &[AuthValue],
        secret_inputs: &[AuthValue],
        beaver_triples: Vec<AuthBeaverTriple>,
        commit_scheme: &C,
    ) -> Result<ConfidentialExecReceipt, AgiRuntimeError> {
        let schema = self
            .schemas
            .get(&program.schema_id)
            .ok_or(AgiRuntimeError::SchemaNotFound)?;
        if !schema.confidential_allowed {
            return Err(AgiRuntimeError::ConfidentialModeDisallowed);
        }
        // M-14: Require program to be genuinely deployed on this runtime AND exact field count!
        let deployed = self
            .programs
            .get(&program.program_id)
            .ok_or(AgiRuntimeError::ProgramNotFound)?;
        if deployed.schema_id != program.schema_id {
            return Err(AgiRuntimeError::SchemaNotFound);
        }
        if secret_fields.len() != schema.field_names.len() {
            return Err(AgiRuntimeError::InvalidFieldValue);
        }
        Self::execute_confidential_spdz(
            session_id,
            engine,
            deployed,
            secret_fields,
            secret_inputs,
            beaver_triples,
            commit_scheme,
        )
    }

    /// Internal Confidential `(N - 1)`-of-`N` SPDZ execution engine (privatized for M-14 so
    /// external callers MUST pass through [`Self::execute_confidential_spdz_for_schema`]).
    ///
    /// M-03: All `Select` boolean checks and `AssertZero` residuals are folded into ONE single
    /// final blinded `[rho] * [Z]` Schwartz-Zippel RLC opening returning opaque
    /// [`AgiRuntimeError::ConfidentialAssertionFailed`] with ZERO instruction `pc` leakage!
    #[allow(clippy::too_many_arguments)]
    fn execute_confidential_spdz<C: SpdzCommitmentScheme>(
        session_id: u64,
        engine: &SpdzProtocolEngine,
        program: &AgiProgram,
        secret_fields: &[AuthValue],
        secret_inputs: &[AuthValue],
        mut beaver_triples: Vec<AuthBeaverTriple>,
        commit_scheme: &C,
    ) -> Result<ConfidentialExecReceipt, AgiRuntimeError> {
        if engine.is_tainted() {
            return Err(AgiRuntimeError::Spdz(SpdzError::InvalidParameters(
                "SPDZ engine epoch is tainted after a prior MAC abort",
            )));
        }
        program.verify_bytecode_and_id()?;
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
        // M-25: Derive every SPDZ sub-session ID via collision-free `derive_sub_session_id`
        // rather than additive `sid.wrapping_add(4|8)` to eliminate cross-session collisions!
        let mut sid_step: u32 = 0;
        let next_sid = |step: &mut u32, sub_idx: u32| -> u64 {
            let s = crate::spdz_mpc::derive_sub_session_id(session_id, b"AGISPDZ1", *step, sub_idx);
            *step = step.wrapping_add(1);
            s
        };
        let mut pending_zero_checks: Vec<AuthValue> = Vec::new();

        // C-12: Zero-leak blinded SPDZ MAC verification on ALL incoming `secret_fields` and
        // `secret_inputs` BEFORE execution so linear-only circuits and Select branch MAC
        // cancellation can NEVER smuggle forged shares!
        let verify_wires_blinded =
            |step: &mut u32, wires: &[AuthValue]| -> Result<(), AgiRuntimeError> {
                if wires.is_empty() {
                    return Ok(());
                }
                let mut masked = Vec::with_capacity(wires.len());
                for w in wires {
                    let mut r_mask = crate::field::random_field_elem();
                    let r_auth = engine.deal_secret(r_mask)?;
                    crate::field::zeroize_u128(&mut r_mask);
                    masked.push(w.add(&r_auth)?);
                }
                let rands: Vec<u128> = (0..engine.num_parties())
                    .map(|_| crate::field::random_field_elem())
                    .collect();
                let coin_sid = next_sid(step, 1);
                let gamma = crate::ct_hardening::ct_nonzero_or_one(
                    engine.joint_coin_flip(coin_sid, &rands, commit_scheme)?,
                );
                let open_sid = next_sid(step, 2);
                let masked_refs: Vec<&AuthValue> = masked.iter().collect();
                engine.open_batch_and_mac_check(open_sid, &masked_refs, gamma, commit_scheme)?;
                Ok(())
            };

        // L-08: `AgiOp::LoadInput` uses a `u8` index (at most 256 inputs); reject oversized
        // `secret_inputs` BEFORE pre-fuel `verify_wires_blinded` to prevent unbounded SPDZ CPU DoS.
        if secret_inputs.len() > 256 {
            return Err(AgiRuntimeError::InvalidFieldValue);
        }

        let mut entry_wires = Vec::with_capacity(secret_fields.len() + secret_inputs.len());
        entry_wires.extend(secret_fields.iter().cloned());
        entry_wires.extend(secret_inputs.iter().cloned());
        verify_wires_blinded(&mut sid_step, &entry_wires)?;

        for op in &program.code {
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
                    let op_sid = next_sid(&mut sid_step, 3);
                    regs[dst as usize] =
                        engine.mul_auth(op_sid, &regs[a as usize], &regs[b as usize], triple, commit_scheme)?;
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
                    // C-26 / M-03: Accumulate `[cond] * ([cond] - 1)` into `pending_zero_checks`
                    // instead of opening individually (prevents leaking which `Select` failed!).
                    let cond_minus_1 = regs[cond as usize].sub_const(1, engine.party_keys())?;
                    let bool_triple = beaver_triples.pop().unwrap();
                    let bool_sid = next_sid(&mut sid_step, 4);
                    let bool_err = engine.mul_auth(
                        bool_sid,
                        &regs[cond as usize],
                        &cond_minus_1,
                        bool_triple,
                        commit_scheme,
                    )?;
                    pending_zero_checks.push(bool_err);

                    // Oblivious SPDZ mux: `[dst] = [if_zero] + [cond] * ([if_nonzero] - [if_zero])`.
                    let diff = regs[if_nonzero as usize].sub(&regs[if_zero as usize])?;
                    let mux_triple = beaver_triples.pop().unwrap();
                    let mux_sid = next_sid(&mut sid_step, 5);
                    let masked =
                        engine.mul_auth(mux_sid, &regs[cond as usize], &diff, mux_triple, commit_scheme)?;
                    regs[dst as usize] = regs[if_zero as usize].add(&masked)?;
                }
                AgiOp::AssertZero { reg } => {
                    // M-03: Defer assertion residual into final batched blinded RLC (0-bit pc leak).
                    pending_zero_checks.push(regs[reg as usize].clone());
                }
                AgiOp::AssertLtU64 { .. } | AgiOp::EmitTransfer { .. } => {
                    return Err(AgiRuntimeError::InvalidProgram(
                        "Express-only opcode not permitted in Confidential SPDZ mode",
                    ));
                }
                AgiOp::Halt => break,
            }
        }

        // M-03: Fold ALL accumulated `Select` boolean checks and `AssertZero` residuals into ONE
        // single post-commit random linear combination `[Z] = sum_k gamma^(k+1) * [r_k]` and open
        // ONE blinded check `[rho] * [Z]` returning opaque `ConfidentialAssertionFailed` (zero pc!).
        if !pending_zero_checks.is_empty() {
            let rands: Vec<u128> = (0..engine.num_parties())
                .map(|_| crate::field::random_field_elem())
                .collect();
            let coin_sid = next_sid(&mut sid_step, 6);
            let gamma = crate::ct_hardening::ct_nonzero_or_one(
                engine.joint_coin_flip(coin_sid, &rands, commit_scheme)?,
            );

            let mut z_acc = zero_auth.clone();
            let mut g_pow = gamma;
            for check in &pending_zero_checks {
                let term = check.scale(g_pow)?;
                z_acc = z_acc.add(&term)?;
                g_pow = crate::field::mul_mod(g_pow, gamma);
            }
            let mut rho_plain = random_nonzero_field_elem();
            let rho = engine.deal_secret(rho_plain)?;
            crate::field::zeroize_u128(&mut rho_plain);
            let rlc_triple = beaver_triples.pop().unwrap();
            let rlc_mul_sid = next_sid(&mut sid_step, 7);
            let blinded = engine.mul_auth(rlc_mul_sid, &rho, &z_acc, rlc_triple, commit_scheme)?;
            let rlc_open_sid = next_sid(&mut sid_step, 8);
            let opened = engine.open_and_mac_check(rlc_open_sid, &blinded, commit_scheme)?;
            if !ct_eq_u128(opened, 0) {
                return Err(AgiRuntimeError::ConfidentialAssertionFailed);
            }
        }

        let output_reg0 = regs.swap_remove(0);

        // C-12: Zero-leak blinded SPDZ MAC verification on ALL `updated_fields` and `output_reg0`
        // BEFORE returning Ok (closes Select branch additive MAC cancellation and output forgery!).
        let mut exit_wires = Vec::with_capacity(fields.len() + 1);
        exit_wires.extend(fields.iter().cloned());
        exit_wires.push(output_reg0.clone());
        verify_wires_blinded(&mut sid_step, &exit_wires)?;

        Ok(ConfidentialExecReceipt {
            fuel_used,
            updated_fields: fields,
            output_reg0,
        })
    }

    /// Execute an authenticated [`AgiIntentBundle`] at an explicit consensus `epoch` (enforcing
    /// strict monotonic epoch progression `epoch >= self.current_epoch`; M-09, C-16, H-16).
    pub fn execute_intent_bundle_at_epoch(
        &mut self,
        bundle: &AgiIntentBundle,
        auth: &BundleAuth,
        epoch: u64,
    ) -> Result<BundleCommitReceipt, AgiRuntimeError> {
        // H-16: Strictly reject non-monotonic backward epoch regression!
        if epoch < self.current_epoch {
            return Err(AgiRuntimeError::EpochRegression {
                current: self.current_epoch,
                attempted: epoch,
            });
        }
        if let Some(tracker) = self.capability_tracker.as_ref()
            && epoch < tracker.last_epoch()
        {
            return Err(AgiRuntimeError::EpochRegression {
                current: tracker.last_epoch(),
                attempted: epoch,
            });
        }
        let prev = self.current_epoch;
        self.current_epoch = epoch;
        let res = self.execute_intent_bundle(bundle, auth);
        if res.is_err() {
            self.current_epoch = prev;
        } else if let Some(tracker) = self.capability_tracker.as_mut() {
            let _ = tracker.advance_epoch(epoch);
        }
        res
    }

    /// Execute an [`AgiIntentBundle`] with **cryptographic principal & capability WOTS+ auth**
    /// (C-16), **anti-replay bundle & OTS leaf tracking**, and **100% atomic all-or-nothing
    /// rollback** using a sparse transactional write overlay (closing M-09, C-16, H-16).
    ///
    /// - Rejects empty bundles, bundles exceeding `MAX_BUNDLE_LEGS`, and replayed bundle digests.
    /// - Verifies WOTS+ signatures and burns OTS leaves for every principal (`Transfer::from`,
    ///   `Create*::creator`, `InvokeProgram::caller`, `ReclaimCapabilityEscrow::caller`).
    /// - Routes `ObjectOwner::Capability(cert_id)` outflows through
    ///   [`CapabilityLedgerTracker::authorize_and_record_spend`] using agent-signed
    ///   [`DelegatedSpendRequest`]s bound to `bundle.canonical_digest(self.chain_id)`.
    /// - Aggregates capability outflows per `cert_id` across ALL `InvokeProgram` legs in the bundle
    ///   against `cert.max_per_tx` (M-08).
    /// - Verifies exact supply conservation over all touched accounts and objects before committing.
    pub fn execute_intent_bundle(
        &mut self,
        bundle: &AgiIntentBundle,
        auth: &BundleAuth,
    ) -> Result<BundleCommitReceipt, AgiRuntimeError> {
        if bundle.legs.is_empty() {
            return Err(AgiRuntimeError::InvalidProgram(
                "intent bundle must contain at least one leg",
            ));
        }
        if bundle.legs.len() > MAX_BUNDLE_LEGS {
            return Err(AgiRuntimeError::TooManyBundleLegs {
                count: bundle.legs.len(),
                max: MAX_BUNDLE_LEGS,
            });
        }
        let bundle_digest = bundle.canonical_digest(self.chain_id);
        if self.executed_bundle_digests.contains(&bundle_digest) {
            return Err(AgiRuntimeError::BundleReplayDetected(bundle.bundle_id));
        }

        // H-22: Strictly cap `principal_sigs` and `capability_spends` BEFORE any WOTS+ Merkle
        // verification, reject duplicate `pubkey.root` and unreferenced principals, and meter
        // verification fuel per signature inside the loop!
        if auth.principal_sigs.len() > MAX_BUNDLE_LEGS
            || auth.capability_spends.len() > MAX_BUNDLE_LEGS
        {
            return Err(AgiRuntimeError::TooManyBundleLegs {
                count: auth.principal_sigs.len().max(auth.capability_spends.len()),
                max: MAX_BUNDLE_LEGS,
            });
        }
        let mut referenced_principals: BTreeSet<[u8; 32]> = BTreeSet::new();
        for leg in &bundle.legs {
            match leg {
                IntentLeg::Transfer { from, .. } => {
                    referenced_principals.insert(*from);
                }
                IntentLeg::CreateObject { creator, .. }
                | IntentLeg::CreateProgramBoundObject { creator, .. } => {
                    referenced_principals.insert(*creator);
                }
                IntentLeg::InvokeProgram { caller, .. }
                | IntentLeg::ReclaimCapabilityEscrow { caller, .. } => {
                    referenced_principals.insert(*caller);
                }
                IntentLeg::AssertMinBalance { .. } => {}
            }
        }

        let mut total_fuel_used = 0u32;
        let charge_fuel = |acc: &mut u32, delta: u32| -> Result<(), AgiRuntimeError> {
            let next = acc
                .checked_add(delta)
                .ok_or(AgiRuntimeError::FuelExhausted {
                    limit: MAX_BUNDLE_FUEL,
                })?;
            if next > MAX_BUNDLE_FUEL {
                return Err(AgiRuntimeError::FuelExhausted {
                    limit: MAX_BUNDLE_FUEL,
                });
            }
            *acc = next;
            Ok(())
        };

        // C-16 / H-22 / R15 HIGH-14: Verify all principal WOTS+ signatures over `bundle_digest`
        // with strict fuel metering, duplicate-principal rejection, referenced-principal filtering,
        // and direct unified O(log N) cross-registry WOTS+ spent-leaf enforcement via
        // `CapabilityLedgerTracker::is_leaf_spent` (covering expired certs, owner revocations,
        // and unreferenced certs identically!).
        let mut authenticated_principals: BTreeSet<[u8; 32]> = BTreeSet::new();
        let mut staged_principal_leaves: BTreeSet<([u8; 32], u32)> = BTreeSet::new();
        for ps in &auth.principal_sigs {
            if !referenced_principals.contains(&ps.pubkey.root) {
                return Err(AgiRuntimeError::UnauthorizedOwner);
            }
            if !authenticated_principals.insert(ps.pubkey.root) {
                return Err(AgiRuntimeError::UnauthorizedOwner);
            }
            charge_fuel(&mut total_fuel_used, PRINCIPAL_SIG_VERIFY_FUEL)?;
            let leaf_key = (ps.pubkey.root, ps.sig.leaf_index);
            if self.spent_principal_leaves.contains(&leaf_key)
                || !staged_principal_leaves.insert(leaf_key)
            {
                return Err(AgiRuntimeError::UnauthorizedOwner);
            }
            if let Some(tracker) = self.capability_tracker.as_ref()
                && tracker.is_leaf_spent(&ps.pubkey.root, ps.sig.leaf_index)
            {
                return Err(AgiRuntimeError::UnauthorizedOwner);
            }
            verify_ots_signature(
                &ps.pubkey,
                TxDomain::Express,
                self.chain_id,
                &bundle_digest,
                &ps.sig,
            )
            .map_err(|_| AgiRuntimeError::UnauthorizedOwner)?;
        }

        let routing_class = self.classify_bundle_routing(bundle);

        // M-09: Sparse transactional write overlay (touches ONLY modified balances, objects, and
        // staged capability tracker; NEVER deep-clones `schemas`, `programs`, or untouched state!).
        let mut overlay_balances: BTreeMap<[u8; 32], u64> = BTreeMap::new();
        let mut overlay_objects: BTreeMap<u64, AgiObject> = BTreeMap::new();
        let mut staged_cap_tracker = self.capability_tracker.clone();
        let mut cap_spend_cursor: usize = 0;
        // M-08: Cumulative per-cert outflow aggregated across all `InvokeProgram` legs in this bundle.
        let mut bundle_cap_outflows: BTreeMap<[u8; 32], u64> = BTreeMap::new();

        for leg in &bundle.legs {
            match leg {
                IntentLeg::Transfer { from, to, amount } => {
                    // C-16: Require cryptographic WOTS+ signature from `from`!
                    if !authenticated_principals.contains(from) {
                        return Err(AgiRuntimeError::UnauthorizedOwner);
                    }
                    charge_fuel(&mut total_fuel_used, NON_VM_LEG_FUEL)?;
                    let have = overlay_balances
                        .get(from)
                        .copied()
                        .unwrap_or_else(|| self.balance_of(from));
                    if have < *amount {
                        return Err(AgiRuntimeError::InsufficientBalance {
                            have,
                            need: *amount,
                        });
                    }
                    // H-19: Checked u64 addition prevents silent wraparound / supply destruction!
                    let to_before = overlay_balances
                        .get(to)
                        .copied()
                        .unwrap_or_else(|| self.balance_of(to));
                    if from != to {
                        let to_after = to_before
                            .checked_add(*amount)
                            .ok_or(AgiRuntimeError::ArithmeticOverflow)?;
                        overlay_balances.insert(*from, have - *amount);
                        overlay_balances.insert(*to, to_after);
                    }
                }
                IntentLeg::CreateObject {
                    creator,
                    object_id,
                    schema_id,
                    owner,
                    initial_fields,
                    fund_escrow_vern,
                } => {
                    // C-16: Require cryptographic WOTS+ signature from `creator`!
                    if !authenticated_principals.contains(creator) {
                        return Err(AgiRuntimeError::UnauthorizedOwner);
                    }
                    charge_fuel(&mut total_fuel_used, NON_VM_LEG_FUEL)?;
                    // C-25: Shared objects MUST specify an immutable authorized `program_id` via
                    // `IntentLeg::CreateProgramBoundObject`!
                    if matches!(owner, ObjectOwner::Shared) {
                        return Err(AgiRuntimeError::UnauthorizedOwner);
                    }
                    // H-17: Forbid locking vern escrow into `ObjectOwner::Immutable` objects
                    // (which can never be invoked or reclaimed, permanently burning supply).
                    if matches!(owner, ObjectOwner::Immutable) && *fund_escrow_vern > 0 {
                        return Err(AgiRuntimeError::UnauthorizedOwner);
                    }
                    let schema = self
                        .schemas
                        .get(schema_id)
                        .ok_or(AgiRuntimeError::SchemaNotFound)?;
                    if initial_fields.len() != schema.field_names.len() {
                        return Err(AgiRuntimeError::InvalidFieldValue);
                    }
                    if initial_fields.iter().any(|&v| v >= PRIME_P) {
                        return Err(AgiRuntimeError::InvalidFieldValue);
                    }
                    if overlay_objects.contains_key(object_id)
                        || self.objects.contains_key(object_id)
                    {
                        return Err(AgiRuntimeError::DuplicateObjectId(*object_id));
                    }
                    let have = overlay_balances
                        .get(creator)
                        .copied()
                        .unwrap_or_else(|| self.balance_of(creator));
                    if have < *fund_escrow_vern {
                        return Err(AgiRuntimeError::InsufficientBalance {
                            have,
                            need: *fund_escrow_vern,
                        });
                    }
                    overlay_balances.insert(*creator, have - *fund_escrow_vern);
                    overlay_objects.insert(
                        *object_id,
                        AgiObject {
                            object_id: *object_id,
                            schema_id: *schema_id,
                            authorized_program_id: None,
                            owner: *owner,
                            version: 0,
                            fields: initial_fields.clone(),
                            escrowed_vern: *fund_escrow_vern,
                        },
                    );
                }
                IntentLeg::CreateProgramBoundObject {
                    creator,
                    object_id,
                    schema_id,
                    program_id,
                    owner,
                    initial_fields,
                    fund_escrow_vern,
                } => {
                    // C-16: Require cryptographic WOTS+ signature from `creator`!
                    if !authenticated_principals.contains(creator) {
                        return Err(AgiRuntimeError::UnauthorizedOwner);
                    }
                    charge_fuel(&mut total_fuel_used, NON_VM_LEG_FUEL)?;
                    // H-17: Forbid locking vern escrow into `ObjectOwner::Immutable` objects.
                    if matches!(owner, ObjectOwner::Immutable) && *fund_escrow_vern > 0 {
                        return Err(AgiRuntimeError::UnauthorizedOwner);
                    }
                    let schema = self
                        .schemas
                        .get(schema_id)
                        .ok_or(AgiRuntimeError::SchemaNotFound)?;
                    let bound_prog = self
                        .programs
                        .get(program_id)
                        .ok_or(AgiRuntimeError::ProgramNotFound)?;
                    if bound_prog.schema_id != *schema_id {
                        return Err(AgiRuntimeError::SchemaNotFound);
                    }
                    if initial_fields.len() != schema.field_names.len() {
                        return Err(AgiRuntimeError::InvalidFieldValue);
                    }
                    if initial_fields.iter().any(|&v| v >= PRIME_P) {
                        return Err(AgiRuntimeError::InvalidFieldValue);
                    }
                    if overlay_objects.contains_key(object_id)
                        || self.objects.contains_key(object_id)
                    {
                        return Err(AgiRuntimeError::DuplicateObjectId(*object_id));
                    }
                    let have = overlay_balances
                        .get(creator)
                        .copied()
                        .unwrap_or_else(|| self.balance_of(creator));
                    if have < *fund_escrow_vern {
                        return Err(AgiRuntimeError::InsufficientBalance {
                            have,
                            need: *fund_escrow_vern,
                        });
                    }
                    overlay_balances.insert(*creator, have - *fund_escrow_vern);
                    overlay_objects.insert(
                        *object_id,
                        AgiObject {
                            object_id: *object_id,
                            schema_id: *schema_id,
                            authorized_program_id: Some(*program_id),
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
                    let program = self
                        .programs
                        .get(program_id)
                        .ok_or(AgiRuntimeError::ProgramNotFound)?;
                    if !overlay_objects.contains_key(object_id) {
                        let orig = self
                            .objects
                            .get(object_id)
                            .ok_or(AgiRuntimeError::ObjectNotFound(*object_id))?;
                        overlay_objects.insert(*object_id, orig.clone());
                    }
                    let obj = overlay_objects
                        .get_mut(object_id)
                        .expect("object just staged into overlay");
                    if obj.version != *expected_version {
                        return Err(AgiRuntimeError::VersionMismatch {
                            expected: *expected_version,
                            actual: obj.version,
                        });
                    }
                    let mut preverified_cap_sig = false;
                    let capability_cert_id: Option<[u8; 32]> = match obj.owner {
                        ObjectOwner::Address(owner_addr) => {
                            // C-16: Require BOTH owner address match AND cryptographic WOTS+ auth!
                            if owner_addr != *caller || !authenticated_principals.contains(caller) {
                                return Err(AgiRuntimeError::UnauthorizedOwner);
                            }
                            None
                        }
                        ObjectOwner::Capability(cert_id) => {
                            // M-09 / L-09 / C-16 / M-15 / H-22: Capability-owned objects MUST be
                            // backed by an attached CapabilityLedgerTracker on the same chain_id
                            // with a registered cert whose `agent_pubkey.root` matches `caller`,
                            // AND require upfront cryptographic auth BEFORE running the VM!
                            let Some(tracker) = staged_cap_tracker.as_ref() else {
                                return Err(AgiRuntimeError::UnauthorizedOwner);
                            };
                            if tracker.chain_id() != self.chain_id {
                                return Err(AgiRuntimeError::UnauthorizedOwner);
                            }
                            let Some(cert) = tracker.cert(&cert_id) else {
                                return Err(AgiRuntimeError::UnauthorizedOwner);
                            };
                            if *caller != cert.agent_pubkey.root {
                                return Err(AgiRuntimeError::UnauthorizedOwner);
                            }
                            // M-15: If the agent has not already authenticated via `principal_sigs`,
                            // require and verify the next `auth.capability_spends` entry (with
                            // metered `PRINCIPAL_SIG_VERIFY_FUEL` and unified spent-leaf checks)
                            // STRICTLY BEFORE executing `execute_express_on_object`!
                            if !authenticated_principals.contains(&cert.agent_pubkey.root) {
                                let Some(cap_req) = auth.capability_spends.get(cap_spend_cursor) else {
                                    return Err(AgiRuntimeError::UnauthorizedOwner);
                                };
                                if !ct_eq_32(&cap_req.cert_id, &cert_id)
                                    || cap_req.domain_bit != CAP_DOMAIN_AGI_PROGRAM
                                    || cap_req.epoch != self.current_epoch
                                    || !ct_eq_32(&cap_req.memo_hash, &bundle_digest)
                                {
                                    return Err(AgiRuntimeError::UnauthorizedOwner);
                                }
                                let agent_leaf_key =
                                    (cert.agent_pubkey.root, cap_req.agent_sig.leaf_index);
                                if self.spent_principal_leaves.contains(&agent_leaf_key)
                                    || staged_principal_leaves.contains(&agent_leaf_key)
                                    || tracker.is_leaf_spent(
                                        &cert.agent_pubkey.root,
                                        cap_req.agent_sig.leaf_index,
                                    )
                                {
                                    return Err(AgiRuntimeError::UnauthorizedOwner);
                                }
                                charge_fuel(&mut total_fuel_used, PRINCIPAL_SIG_VERIFY_FUEL)?;
                                let pre = DelegatedSpendRequest::signing_bytes(
                                    &cap_req.cert_id,
                                    cap_req.epoch,
                                    cap_req.domain_bit,
                                    &cap_req.recipient,
                                    cap_req.amount,
                                    &cap_req.memo_hash,
                                );
                                verify_ots_signature(
                                    &cert.agent_pubkey,
                                    TxDomain::Express,
                                    self.chain_id,
                                    &pre,
                                    &cap_req.agent_sig,
                                )
                                .map_err(|_| AgiRuntimeError::UnauthorizedOwner)?;
                                preverified_cap_sig = true;
                            }
                            Some(cert_id)
                        }
                        ObjectOwner::Immutable => return Err(AgiRuntimeError::UnauthorizedOwner),
                        ObjectOwner::Shared => {
                            // C-25 / C-16: Shared objects ONLY allow invocation by their immutably
                            // bound `authorized_program_id` AND require an authenticated caller!
                            if obj.authorized_program_id != Some(program.program_id)
                                || !authenticated_principals.contains(caller)
                            {
                                return Err(AgiRuntimeError::UnauthorizedOwner);
                            }
                            None
                        }
                    };
                    let receipt =
                        Self::execute_express_on_object(program, obj, inputs, recipients)?;
                    if let Some(cert_id) = capability_cert_id {
                        let tracker = staged_cap_tracker
                            .as_mut()
                            .ok_or(AgiRuntimeError::UnauthorizedOwner)?;
                        let cert = tracker
                            .cert(&cert_id)
                            .ok_or(AgiRuntimeError::UnauthorizedOwner)?
                            .clone();
                        let prior_outflow = bundle_cap_outflows.get(&cert_id).copied().unwrap_or(0);
                        let mut leg_outflow: u64 = 0;
                        let mut has_zero_transfer = false;
                        for (recip, amt) in &receipt.transfers {
                            if *amt == 0 {
                                has_zero_transfer = true;
                            }
                            if !cert.allowed_recipients.is_empty()
                                && cert.allowed_recipients.binary_search(recip).is_err()
                            {
                                return Err(AgiRuntimeError::UnauthorizedOwner);
                            }
                            leg_outflow = leg_outflow
                                .checked_add(*amt)
                                .ok_or(AgiRuntimeError::UnauthorizedOwner)?;
                        }
                        // M-16 / H-16: Reject zero-amount padding transfers whenever leg outflow > 0!
                        if leg_outflow > 0 && has_zero_transfer {
                            return Err(AgiRuntimeError::UnauthorizedOwner);
                        }
                        let next_bundle_outflow = prior_outflow
                            .checked_add(leg_outflow)
                            .ok_or(AgiRuntimeError::UnauthorizedOwner)?;
                        // M-08: Enforce aggregate multi-leg bundle outflow <= cert.max_per_tx!
                        if next_bundle_outflow > cert.max_per_tx {
                            return Err(AgiRuntimeError::UnauthorizedOwner);
                        }
                        if leg_outflow > 0 {
                            // C-16 / H-22 / M-15 / M-16: Require ONE signed `DelegatedSpendRequest`
                            // per emitted transfer in exact order so EVERY recipient and amount is
                            // cryptographically bound, fuel-metered (`PRINCIPAL_SIG_VERIFY_FUEL`),
                            // allowlist-verified, and burned in the unified WOTS+ spent-leaf set!
                            for (xfer_idx, &(recip, amt)) in receipt.transfers.iter().enumerate() {
                                let Some(cap_req) = auth.capability_spends.get(cap_spend_cursor)
                                else {
                                    return Err(AgiRuntimeError::UnauthorizedOwner);
                                };
                                cap_spend_cursor += 1;
                                if !ct_eq_32(&cap_req.cert_id, &cert_id)
                                    || cap_req.domain_bit != CAP_DOMAIN_AGI_PROGRAM
                                    || cap_req.epoch != self.current_epoch
                                    || !ct_eq_32(&cap_req.memo_hash, &bundle_digest)
                                    || cap_req.amount != amt
                                    || !ct_eq_32(&cap_req.recipient, &recip)
                                {
                                    return Err(AgiRuntimeError::UnauthorizedOwner);
                                }
                                // H-22: Check & stage the agent WOTS+ leaf in the unified spent-leaf set!
                                let agent_leaf_key =
                                    (cert.agent_pubkey.root, cap_req.agent_sig.leaf_index);
                                if self.spent_principal_leaves.contains(&agent_leaf_key)
                                    || !staged_principal_leaves.insert(agent_leaf_key)
                                {
                                    return Err(AgiRuntimeError::UnauthorizedOwner);
                                }
                                // M-15: Charge WOTS+ verification fuel for every spend request
                                // (transfer 0 may already have been charged upfront before VM exec).
                                if !(xfer_idx == 0 && preverified_cap_sig) {
                                    charge_fuel(&mut total_fuel_used, PRINCIPAL_SIG_VERIFY_FUEL)?;
                                }
                                tracker
                                    .authorize_and_record_spend(cap_req, self.current_epoch)
                                    .map_err(|_| AgiRuntimeError::UnauthorizedOwner)?;
                            }
                        } else {
                            // Zero-outflow capability invocation STILL requires agent WOTS+
                            // signature over `bundle_digest` (burned in `spent_principal_leaves`)
                            // plus policy validation!
                            if !authenticated_principals.contains(&cert.agent_pubkey.root) {
                                return Err(AgiRuntimeError::UnauthorizedOwner);
                            }
                            // LOW-01: Prior outflow legs in this bundle have ALREADY been recorded
                            // in `tracker.epoch_spent` and `tracker.total_spent` via
                            // `authorize_and_record_spend`; pass `0` here so `prior_outflow` is
                            // never double-counted on subsequent zero-outflow capability legs!
                            tracker
                                .validate_runtime_action_with_bundle_outflow(
                                    &cert_id,
                                    self.current_epoch,
                                    CAP_DOMAIN_AGI_PROGRAM,
                                    &[],
                                    0,
                                )
                                .map_err(|_| AgiRuntimeError::UnauthorizedOwner)?;
                        }
                        bundle_cap_outflows.insert(cert_id, next_bundle_outflow);
                    }
                    charge_fuel(&mut total_fuel_used, receipt.fuel_used)?;
                    for (recip, amt) in receipt.transfers {
                        let cur = overlay_balances
                            .get(&recip)
                            .copied()
                            .unwrap_or_else(|| self.balance_of(&recip));
                        let next = cur
                            .checked_add(amt)
                            .ok_or(AgiRuntimeError::ArithmeticOverflow)?;
                        overlay_balances.insert(recip, next);
                    }
                }
                IntentLeg::AssertMinBalance {
                    account,
                    min_balance,
                } => {
                    charge_fuel(&mut total_fuel_used, NON_VM_LEG_FUEL)?;
                    let actual = overlay_balances
                        .get(account)
                        .copied()
                        .unwrap_or_else(|| self.balance_of(account));
                    if actual < *min_balance {
                        return Err(AgiRuntimeError::SlippageGuardFailed {
                            account: *account,
                            actual,
                            min_required: *min_balance,
                        });
                    }
                }
                IntentLeg::ReclaimCapabilityEscrow {
                    caller,
                    object_id,
                    expected_version,
                    recipient,
                } => {
                    // C-16: Require cryptographic WOTS+ signature from root owner `caller`!
                    if !authenticated_principals.contains(caller) {
                        return Err(AgiRuntimeError::UnauthorizedOwner);
                    }
                    charge_fuel(&mut total_fuel_used, NON_VM_LEG_FUEL)?;
                    let mut obj = overlay_objects
                        .get(object_id)
                        .or_else(|| self.objects.get(object_id))
                        .cloned()
                        .ok_or(AgiRuntimeError::ObjectNotFound(*object_id))?;
                    if obj.version != *expected_version {
                        return Err(AgiRuntimeError::VersionMismatch {
                            expected: *expected_version,
                            actual: obj.version,
                        });
                    }
                    let cert_id = match obj.owner {
                        ObjectOwner::Capability(cid) => cid,
                        _ => return Err(AgiRuntimeError::UnauthorizedOwner),
                    };
                    // H-17 / C-16 / L-11: Strictly require an attached capability tracker on the
                    // SAME chain_id and verify `caller == cert.owner_pubkey.root` + verified WOTS+
                    // signature so ONLY the delegating root owner can reclaim remaining escrowed vern!
                    let tracker = staged_cap_tracker
                        .as_ref()
                        .ok_or(AgiRuntimeError::UnauthorizedOwner)?;
                    if tracker.chain_id() != self.chain_id {
                        return Err(AgiRuntimeError::UnauthorizedOwner);
                    }
                    let cert = tracker
                        .cert(&cert_id)
                        .ok_or(AgiRuntimeError::UnauthorizedOwner)?;
                    if *caller != cert.owner_pubkey.root {
                        return Err(AgiRuntimeError::UnauthorizedOwner);
                    }
                    let reclaim_amount = obj.escrowed_vern;
                    obj.escrowed_vern = 0;
                    obj.version = obj
                        .version
                        .checked_add(1)
                        .ok_or(AgiRuntimeError::ArithmeticOverflow)?;
                    overlay_objects.insert(*object_id, obj);
                    if reclaim_amount > 0 {
                        let cur = overlay_balances
                            .get(recipient)
                            .copied()
                            .unwrap_or_else(|| self.balance_of(recipient));
                        let next = cur
                            .checked_add(reclaim_amount)
                            .ok_or(AgiRuntimeError::ArithmeticOverflow)?;
                        overlay_balances.insert(*recipient, next);
                    }
                }
            }
        }

        // C-16: Reject unconsumed trailing capability spend authorizations.
        if cap_spend_cursor != auth.capability_spends.len() {
            return Err(AgiRuntimeError::UnauthorizedOwner);
        }

        // H-19 & M-09: Verify exact conservation over all touched accounts and objects (O(touched)).
        let mut pre_touched: u128 = 0;
        let mut post_touched: u128 = 0;
        for (addr, &post_bal) in &overlay_balances {
            pre_touched += self.balance_of(addr) as u128;
            post_touched += post_bal as u128;
        }
        for (oid, post_obj) in &overlay_objects {
            pre_touched += self
                .objects
                .get(oid)
                .map_or(0u128, |o| o.escrowed_vern as u128);
            post_touched += post_obj.escrowed_vern as u128;
        }
        if pre_touched != post_touched {
            return Err(AgiRuntimeError::ConservationViolated);
        }

        // Commit sparse overlay, staged capability tracker, bundle digest, and burned OTS leaves atomically.
        for (addr, bal) in overlay_balances {
            self.balances.insert(addr, bal);
        }
        for (oid, obj) in overlay_objects {
            self.objects.insert(oid, obj);
        }
        self.capability_tracker = staged_cap_tracker;
        self.executed_bundle_digests.insert(bundle_digest);
        self.spent_principal_leaves.extend(staged_principal_leaves);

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
        let treasury_seed = OtsSecretSeed::from_master_seed(&[0x01u8; 32]);
        let treasury_tree =
            OtsMerkleTree::from_seed(&treasury_seed, treasury_seed.derive_pub_seed(), 4).unwrap();
        let treasury = treasury_tree.public_key().root;
        let agent_a = [0x0Au8; 32];
        let agent_b = [0x0Bu8; 32];
        rt.credit_account(treasury, 100_000);
        let chain_id = rt.chain_id();
        let mut treasury_leaf = 0u32;
        let mut sign_treasury = |bundle: &AgiIntentBundle| -> BundleAuth {
            let sig = PrincipalBundleSig::sign(
                &treasury_tree,
                &treasury_seed,
                treasury_leaf,
                chain_id,
                bundle,
            )
            .unwrap();
            treasury_leaf += 1;
            BundleAuth::new().with_principal_sig(sig)
        };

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

        // Step A: Create an OwnedObject escrow (10,000 vern).
        // M-16: Object creation allocates a global object_id key and MUST route to SharedDag!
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
        let create_auth = sign_treasury(&create_bundle);
        let c_res = rt.execute_intent_bundle(&create_bundle, &create_auth).unwrap();
        assert_eq!(c_res.routing_class, BundleRoutingClass::SharedDag);
        assert_eq!(rt.total_supply_in_runtime(), 100_000);
        // Single-owner AssertMinBalance on existing treasury account still uses OwnedFastPath.
        let fast_check = AgiIntentBundle {
            bundle_id: 10,
            legs: vec![IntentLeg::AssertMinBalance {
                account: treasury,
                min_balance: 90_000,
            }],
        };
        assert_eq!(
            rt.classify_bundle_routing(&fast_check),
            BundleRoutingClass::OwnedFastPath
        );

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
        let fail_auth = sign_treasury(&failing_bundle);
        let err = rt.execute_intent_bundle(&failing_bundle, &fail_auth).unwrap_err();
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
        let ok_auth = sign_treasury(&ok_bundle);
        let ok_res = rt.execute_intent_bundle(&ok_bundle, &ok_auth).unwrap();
        // M-08: ok_bundle credits agent_a and agent_b and asserts agent_b's balance, so it
        // touches 3 distinct accounts and MUST route to SharedDag (not OwnedFastPath)!
        assert_eq!(ok_res.routing_class, BundleRoutingClass::SharedDag);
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
        assert_eq!(prog.spdz_triples_required(), 4);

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
            make_triples(&engine, 4, &commit),
            &commit,
        )
        .unwrap();
        let opened_out = engine
            .open_and_mac_check(8500, &receipt.output_reg0, &commit)
            .unwrap();
        assert_eq!(opened_out, 184);

        // C-26 / M-03 regression: Non-boolean `cond = 2` MUST abort with opaque
        // `ConfidentialAssertionFailed` (zero pc leakage)!
        let non_bool_inputs = vec![
            engine.deal_secret(12).unwrap(),
            engine.deal_secret(2).unwrap(),   // NON-BOOLEAN cond = 2!
            engine.deal_secret(284).unwrap(), // 84 + 2*(184-84) = 284 if unchecked!
        ];
        let bool_err = AgiRuntime::execute_confidential_spdz(
            8550,
            &engine,
            &prog,
            &secret_fields,
            &non_bool_inputs,
            make_triples(&engine, 4, &commit),
            &commit,
        )
        .err()
        .expect("non-boolean Select cond MUST abort");
        assert_eq!(bool_err, AgiRuntimeError::ConfidentialAssertionFailed);

        // Wrong expected score -> AssertZero folds into the SAME opaque ConfidentialAssertionFailed!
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
            make_triples(&engine, 4, &commit),
            &commit,
        )
        .err()
        .expect("mismatched AssertZero must fail");
        assert_eq!(assert_err, AgiRuntimeError::ConfidentialAssertionFailed);
        // M-03: Both failures return the EXACT SAME opaque error (0-bit predicate pc leakage)!
        assert_eq!(bool_err, assert_err);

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
            make_triples(&engine, 4, &commit),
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

    #[test]
    fn test_c25_h19_m10_shared_object_acl_atomic_escrow_and_overflow_guards() {
        let mut rt = AgiRuntime::new();
        let chain_id = rt.chain_id();
        let owner_seed = OtsSecretSeed::from_master_seed(&[0x11u8; 32]);
        let owner_tree =
            OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let owner = owner_tree.public_key().root;
        let attacker_seed = OtsSecretSeed::from_master_seed(&[0xEEu8; 32]);
        let attacker_tree =
            OtsMerkleTree::from_seed(&attacker_seed, attacker_seed.derive_pub_seed(), 4).unwrap();
        let attacker = attacker_tree.public_key().root;
        let mut owner_leaf = 0u32;
        let mut sign_owner = |bundle: &AgiIntentBundle| -> BundleAuth {
            let sig = PrincipalBundleSig::sign(
                &owner_tree,
                &owner_seed,
                owner_leaf,
                chain_id,
                bundle,
            )
            .unwrap();
            owner_leaf += 1;
            BundleAuth::new().with_principal_sig(sig)
        };
        let mut attacker_leaf = 0u32;
        let mut sign_attacker = |bundle: &AgiIntentBundle| -> BundleAuth {
            let sig = PrincipalBundleSig::sign(
                &attacker_tree,
                &attacker_seed,
                attacker_leaf,
                chain_id,
                bundle,
            )
            .unwrap();
            attacker_leaf += 1;
            BundleAuth::new().with_principal_sig(sig)
        };
        rt.credit_account(owner, 50_000);
        rt.credit_account(attacker, u64::MAX - 10);

        let schema = AgiSchema::define("SharedPool", vec!["x".into()], false).unwrap();
        let sid = rt.try_register_schema(schema.clone()).unwrap();
        // H-19: Duplicate schema registration rejected.
        assert!(matches!(
            rt.try_register_schema(schema),
            Err(AgiRuntimeError::DuplicateSchemaId(_))
        ));

        let legit_prog = AgiProgram::compile_and_verify(
            "legit_pool",
            sid,
            100,
            vec![
                AgiOp::LoadInput { dst: 0, input_idx: 0 },
                AgiOp::StoreField { field_idx: 0, src: 0 },
                AgiOp::Halt,
            ],
        )
        .unwrap();
        let legit_pid = rt.deploy_program(legit_prog.clone()).unwrap();
        // H-19: Duplicate program deployment rejected.
        assert!(matches!(
            rt.deploy_program(legit_prog),
            Err(AgiRuntimeError::DuplicateProgramId(_))
        ));

        // Attacker deploys a 2-instruction drain program for the SAME schema_id!
        let evil_prog = AgiProgram::compile_and_verify(
            "drain_shared",
            sid,
            100,
            vec![
                AgiOp::LoadConst { dst: 0, val: 25_000 },
                AgiOp::EmitTransfer { recipient_slot: 0, amount_reg: 0 },
                AgiOp::Halt,
            ],
        )
        .unwrap();
        let evil_pid = rt.deploy_program(evil_prog).unwrap();

        // C-25: Creating an unbound Shared object via CreateObject is forbidden!
        let unbound_shared = AgiIntentBundle {
            bundle_id: 1,
            legs: vec![IntentLeg::CreateObject {
                creator: owner,
                object_id: 100,
                schema_id: sid,
                owner: ObjectOwner::Shared,
                initial_fields: vec![1],
                fund_escrow_vern: 25_000,
            }],
        };
        let auth_u = sign_owner(&unbound_shared);
        assert_eq!(
            rt.execute_intent_bundle(&unbound_shared, &auth_u),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );

        // Create a program-bound Shared object locked to `legit_pid`.
        let bound_shared = AgiIntentBundle {
            bundle_id: 2,
            legs: vec![IntentLeg::CreateProgramBoundObject {
                creator: owner,
                object_id: 100,
                schema_id: sid,
                program_id: legit_pid,
                owner: ObjectOwner::Shared,
                initial_fields: vec![1],
                fund_escrow_vern: 25_000,
            }],
        };
        let auth_b = sign_owner(&bound_shared);
        let res = rt.execute_intent_bundle(&bound_shared, &auth_b).unwrap();
        assert_eq!(res.routing_class, BundleRoutingClass::SharedDag);

        // C-25: Attacker invoking `evil_pid` on shared object 100 MUST fail UnauthorizedOwner!
        let drain_bundle = AgiIntentBundle {
            bundle_id: 3,
            legs: vec![IntentLeg::InvokeProgram {
                caller: attacker,
                program_id: evil_pid,
                object_id: 100,
                expected_version: 0,
                inputs: vec![],
                recipients: vec![attacker],
            }],
        };
        let auth_d = sign_attacker(&drain_bundle);
        assert_eq!(
            rt.execute_intent_bundle(&drain_bundle, &auth_d),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );
        assert_eq!(rt.object(100).unwrap().escrowed_vern, 25_000);

        // H-19: `execute_express_on_object` stages escrow & fields so an abort NEVER burns escrow!
        let abort_after_emit = AgiProgram::compile_and_verify(
            "emit_then_fail",
            sid,
            100,
            vec![
                AgiOp::LoadConst { dst: 0, val: 5_000 },
                AgiOp::EmitTransfer { recipient_slot: 0, amount_reg: 0 },
                AgiOp::AssertZero { reg: 0 }, // fails!
                AgiOp::Halt,
            ],
        )
        .unwrap();
        let mut obj_direct = AgiObject {
            object_id: 200,
            schema_id: sid,
            authorized_program_id: None,
            owner: ObjectOwner::Address(owner),
            version: 0,
            fields: vec![42],
            escrowed_vern: 10_000,
        };
        assert!(matches!(
            AgiRuntime::execute_express_on_object(&abort_after_emit, &mut obj_direct, &[], &[owner]),
            Err(AgiRuntimeError::AssertionFailed { .. })
        ));
        assert_eq!(obj_direct.escrowed_vern, 10_000);
        assert_eq!(obj_direct.version, 0);

        // H-19: Transfer overflowing recipient's u64 balance MUST fail ArithmeticOverflow!
        let overflow_bundle = AgiIntentBundle {
            bundle_id: 4,
            legs: vec![IntentLeg::Transfer {
                from: owner,
                to: attacker,
                amount: 100,
            }],
        };
        let auth_ovf = sign_owner(&overflow_bundle);
        assert_eq!(
            rt.execute_intent_bundle(&overflow_bundle, &auth_ovf),
            Err(AgiRuntimeError::ArithmeticOverflow)
        );

        // M-10: Multi-owner transfer bundle routes to SharedDag!
        let multi_owner = AgiIntentBundle {
            bundle_id: 5,
            legs: vec![
                IntentLeg::Transfer { from: owner, to: [0x22; 32], amount: 1 },
                IntentLeg::Transfer { from: attacker, to: [0x22; 32], amount: 1 },
            ],
        };
        assert_eq!(rt.classify_bundle_routing(&multi_owner), BundleRoutingClass::SharedDag);

        // M-08 regression: Single-sender Transfer to DIFFERENT recipient, InvokeProgram with
        // external recipient, and AssertMinBalance on different account MUST all route to SharedDag!
        let transfer_other = AgiIntentBundle {
            bundle_id: 6,
            legs: vec![IntentLeg::Transfer {
                from: owner,
                to: [0x33; 32],
                amount: 1,
            }],
        };
        assert_eq!(
            rt.classify_bundle_routing(&transfer_other),
            BundleRoutingClass::SharedDag
        );
        let assert_other = AgiIntentBundle {
            bundle_id: 7,
            legs: vec![
                IntentLeg::Transfer {
                    from: owner,
                    to: owner,
                    amount: 0,
                },
                IntentLeg::AssertMinBalance {
                    account: [0x44; 32],
                    min_balance: 0,
                },
            ],
        };
        assert_eq!(
            rt.classify_bundle_routing(&assert_other),
            BundleRoutingClass::SharedDag
        );
    }

    #[test]
    fn test_m09_register_schema_validation_and_capability_owner_policy_enforcement() {
        use crate::agent_capability::{
            AgentCapabilityCert, CapabilityRevocation, DelegatedAgentWallet,
        };
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed};

        let chain_id = 31337u64;
        let mut rt = AgiRuntime::new_for_chain(chain_id);

        // M-09 #1: register_schema MUST NOT insert a forged schema_id or oversized field list!
        let valid_schema = AgiSchema::define("cap_vault", vec!["out".into()], false).unwrap();
        let mut forged_schema = valid_schema.clone();
        forged_schema.schema_id = [0xDE; 32];
        assert_eq!(rt.register_schema(forged_schema), [0u8; 32]);
        assert!(!rt.schemas.contains_key(&[0xDE; 32]));

        let mut oversized_schema = valid_schema.clone();
        oversized_schema.field_names = (0..=MAX_OBJECT_FIELDS).map(|i| format!("f{i}")).collect();
        assert_eq!(rt.register_schema(oversized_schema), [0u8; 32]);

        let sid = rt.register_schema(valid_schema);
        assert_ne!(sid, [0u8; 32]);

        // Deploy a program that disburses input[0] to recipient[0].
        let prog = AgiProgram::compile_and_verify(
            "cap_disburse",
            sid,
            100,
            vec![
                AgiOp::LoadInput { dst: 0, input_idx: 0 },
                AgiOp::EmitTransfer {
                    recipient_slot: 0,
                    amount_reg: 0,
                },
                AgiOp::Halt,
            ],
        )
        .unwrap();
        let pid = rt.deploy_program(prog).unwrap();

        let owner_seed = OtsSecretSeed::from_parts([0x12u8; 32], [0x34u8; 32]);
        let owner_tree =
            OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let agent_seed = OtsSecretSeed::from_parts([0x56u8; 32], [0x78u8; 32]);
        let agent_tree =
            OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 5).unwrap();
        let funder_seed = OtsSecretSeed::from_master_seed(&[0x01u8; 32]);
        let funder_tree =
            OtsMerkleTree::from_seed(&funder_seed, funder_seed.derive_pub_seed(), 4).unwrap();
        let funder = funder_tree.public_key().root;
        let allowed_vendor = [0xAAu8; 32];
        let evil_vendor = [0xEEu8; 32];

        // L-07 regression: oversized field name (> 256 bytes, avoiding u16 truncation collision) MUST fail!
        assert!(
            AgiSchema::define("big_field", vec!["a".repeat(MAX_IDENTIFIER_BYTES + 1)], false)
                .is_err()
        );
        // L-06 regression: direct execute_express_on_object on ObjectOwner::Immutable MUST fail!
        let mut imm_obj = AgiObject {
            object_id: 999,
            schema_id: sid,
            authorized_program_id: None,
            owner: ObjectOwner::Immutable,
            version: 0,
            fields: vec![0],
            escrowed_vern: 1_000,
        };
        let imm_prog = rt.programs.get(&pid).unwrap().clone();
        assert_eq!(
            AgiRuntime::execute_express_on_object(&imm_prog, &mut imm_obj, &[10], &[allowed_vendor]),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );

        // H-11 regression: a cert scoped ONLY to `CAP_DOMAIN_EXPRESS` MUST BE DENIED AGI program execution!
        let express_only_cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            2,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            15,
            500,
            300,
            400,
            crate::agent_capability::CAP_DOMAIN_EXPRESS,
            vec![allowed_vendor],
            88,
        )
        .unwrap();
        let express_only_id = express_only_cert.cert_id;

        let cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            0,
            agent_tree.public_key(),
            chain_id,
            0,
            10,    // epoch_start
            15,    // epoch_end
            500,   // max_total_budget
            300,   // max_per_tx
            400,   // max_per_epoch
            CAP_DOMAIN_AGI_PROGRAM,
            vec![allowed_vendor],
            77,
        )
        .unwrap();
        let cert_id = cert.cert_id;
        let mut agent_wallet = DelegatedAgentWallet::new(
            cert.clone(),
            OtsSecretSeed::from_parts([0x56u8; 32], [0x78u8; 32]),
            agent_tree.clone(),
        )
        .unwrap();
        let mut express_wallet = DelegatedAgentWallet::new(
            express_only_cert.clone(),
            OtsSecretSeed::from_parts([0x56u8; 32], [0x78u8; 32]),
            agent_tree.clone(),
        )
        .unwrap();

        rt.credit_account(funder, 10_000);
        // M-09 regression: empty bundle MUST be rejected upfront!
        assert!(rt
            .execute_intent_bundle(
                &AgiIntentBundle {
                    bundle_id: 99,
                    legs: vec![],
                },
                &BundleAuth::new(),
            )
            .is_err());

        let create = AgiIntentBundle {
            bundle_id: 100,
            legs: vec![
                IntentLeg::CreateObject {
                    creator: funder,
                    object_id: 500,
                    schema_id: sid,
                    owner: ObjectOwner::Capability(cert_id),
                    initial_fields: vec![0],
                    fund_escrow_vern: 2_000,
                },
                IntentLeg::CreateObject {
                    creator: funder,
                    object_id: 501,
                    schema_id: sid,
                    owner: ObjectOwner::Capability(express_only_id),
                    initial_fields: vec![0],
                    fund_escrow_vern: 2_000,
                },
            ],
        };
        let create_auth = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&funder_tree, &funder_seed, 0, chain_id, &create).unwrap(),
        );
        rt.execute_intent_bundle(&create, &create_auth).unwrap();

        let agent_root = agent_tree.public_key().root;
        let owner_root = owner_tree.public_key().root;
        let invoke = |bundle_id: u64, ver: u64, amt: u128, recip: [u8; 32]| AgiIntentBundle {
            bundle_id,
            legs: vec![IntentLeg::InvokeProgram {
                caller: agent_root,
                program_id: pid,
                object_id: 500,
                expected_version: ver,
                inputs: vec![amt],
                recipients: vec![recip],
            }],
        };
        let sign_cap = |wallet: &mut DelegatedAgentWallet,
                            bundle: &AgiIntentBundle,
                            epoch: u64,
                            recip: [u8; 32],
                            amt: u64|
         -> BundleAuth {
            let digest = bundle.canonical_digest(chain_id);
            let req = wallet
                .sign_spend(epoch, CAP_DOMAIN_AGI_PROGRAM, recip, amt, digest)
                .unwrap();
            BundleAuth::new().with_capability_spend(req)
        };

        // M-09 #2a: Without an attached CapabilityLedgerTracker, Capability invocation MUST fail closed!
        let b101 = invoke(101, 0, 100, allowed_vendor);
        let a101 = sign_cap(&mut agent_wallet, &b101, 10, allowed_vendor, 100);
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&b101, &a101, 10),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );

        let mut tracker = CapabilityLedgerTracker::new(chain_id);
        tracker.register_cert(cert.clone()).unwrap();
        tracker.register_cert(express_only_cert).unwrap();
        rt.attach_capability_tracker(tracker).unwrap();

        // L-09 regression: passing raw `cert_id` as `caller` (instead of `cert.agent_pubkey.root`)
        // MUST be rejected!
        let spoof_caller_bundle = AgiIntentBundle {
            bundle_id: 1010,
            legs: vec![IntentLeg::InvokeProgram {
                caller: cert_id,
                program_id: pid,
                object_id: 500,
                expected_version: 0,
                inputs: vec![50],
                recipients: vec![allowed_vendor],
            }],
        };
        let spoof_auth = sign_cap(
            &mut agent_wallet,
            &spoof_caller_bundle,
            10,
            allowed_vendor,
            50,
        );
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&spoof_caller_bundle, &spoof_auth, 10),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "L-09 regression: raw cert_id MUST NOT be accepted as Capability caller"
        );

        // H-11 regression: invoking program on object 501 (Express-only cert) MUST fail!
        let express_bundle = AgiIntentBundle {
            bundle_id: 1011,
            legs: vec![IntentLeg::InvokeProgram {
                caller: agent_root,
                program_id: pid,
                object_id: 501,
                expected_version: 0,
                inputs: vec![50],
                recipients: vec![allowed_vendor],
            }],
        };
        let express_auth =
            sign_cap(&mut express_wallet, &express_bundle, 10, allowed_vendor, 50);
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&express_bundle, &express_auth, 10),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "H-11 regression: CAP_DOMAIN_EXPRESS cert MUST NOT execute AGI programs"
        );

        // M-08 regression: splitting 200 + 200 = 400 (> max_per_tx 300) across two InvokeProgram
        // legs inside ONE atomic bundle MUST FAIL!
        let split_bundle = AgiIntentBundle {
            bundle_id: 1012,
            legs: vec![
                IntentLeg::InvokeProgram {
                    caller: agent_root,
                    program_id: pid,
                    object_id: 500,
                    expected_version: 0,
                    inputs: vec![200],
                    recipients: vec![allowed_vendor],
                },
                IntentLeg::InvokeProgram {
                    caller: agent_root,
                    program_id: pid,
                    object_id: 500,
                    expected_version: 1,
                    inputs: vec![200],
                    recipients: vec![allowed_vendor],
                },
            ],
        };
        let split_digest = split_bundle.canonical_digest(chain_id);
        let split_auth = BundleAuth::new()
            .with_capability_spend(
                agent_wallet
                    .sign_spend(10, CAP_DOMAIN_AGI_PROGRAM, allowed_vendor, 200, split_digest)
                    .unwrap(),
            )
            .with_capability_spend(
                agent_wallet
                    .sign_spend(10, CAP_DOMAIN_AGI_PROGRAM, allowed_vendor, 200, split_digest)
                    .unwrap(),
            );
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&split_bundle, &split_auth, 10),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "M-08 regression: multi-leg bundle MUST aggregate outflow against cert.max_per_tx"
        );

        // M-09 #2b: Out-of-window epoch (epoch 9 < 10) MUST fail!
        let b102 = invoke(102, 0, 100, allowed_vendor);
        let a102 = sign_cap(&mut agent_wallet, &b102, 9, allowed_vendor, 100);
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&b102, &a102, 9),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );

        // M-09 #2c: Disallowed recipient MUST fail!
        let b103 = invoke(103, 0, 100, evil_vendor);
        let a103 = sign_cap(&mut agent_wallet, &b103, 10, evil_vendor, 100);
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&b103, &a103, 10),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );

        // M-09 #2d: Over per-tx cap (301 > 300) MUST fail!
        let b104 = invoke(104, 0, 301, allowed_vendor);
        let a104 = sign_cap(&mut agent_wallet, &b104, 10, allowed_vendor, 301);
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&b104, &a104, 10),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );

        // Valid invocation: 250 vern to allowed_vendor in epoch 10 -> succeeds!
        let b105 = invoke(105, 0, 250, allowed_vendor);
        let a105 = sign_cap(&mut agent_wallet, &b105, 10, allowed_vendor, 250);
        rt.execute_intent_bundle_at_epoch(&b105, &a105, 10).unwrap();
        assert_eq!(rt.balance_of(&allowed_vendor), 250);

        // M-09 #2e: Exceeding per-epoch cap (250 + 200 = 450 > 400 in epoch 10) MUST fail!
        let b106 = invoke(106, 1, 200, allowed_vendor);
        let a106 = sign_cap(&mut agent_wallet, &b106, 10, allowed_vendor, 200);
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&b106, &a106, 10),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );

        // M-09 #2f: Revocation effective at epoch 11 immediately blocks all invocations at epoch >= 11!
        let rev = CapabilityRevocation::sign(
            &owner_tree,
            &owner_seed,
            1,
            chain_id,
            cert_id,
            77,
            11,
        )
        .unwrap();
        rt.apply_capability_revocation(&rev).unwrap();
        let b107 = invoke(107, 1, 50, allowed_vendor);
        let a107 = sign_cap(&mut agent_wallet, &b107, 11, allowed_vendor, 50);
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&b107, &a107, 11),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );
        assert_eq!(rt.balance_of(&allowed_vendor), 250);

        // H-17 regression #1: Non-owner (agent) CANNOT reclaim escrowed funds on revoked cert!
        let unauthorized_reclaim = AgiIntentBundle {
            bundle_id: 108,
            legs: vec![IntentLeg::ReclaimCapabilityEscrow {
                caller: agent_root,
                object_id: 500,
                expected_version: 1,
                recipient: agent_root,
            }],
        };
        let unauth_sig = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&agent_tree, &agent_seed, 30, chain_id, &unauthorized_reclaim)
                .unwrap(),
        );
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&unauthorized_reclaim, &unauth_sig, 11),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );

        // H-17 regression #2: Root owner (`cert.owner_pubkey.root`) with real WOTS+ signature CAN
        // cleanly reclaim remaining 1,750 escrowed vern even AFTER revocation/expiry!
        let owner_reclaim = AgiIntentBundle {
            bundle_id: 109,
            legs: vec![IntentLeg::ReclaimCapabilityEscrow {
                caller: owner_root,
                object_id: 500,
                expected_version: 1,
                recipient: funder,
            }],
        };
        let owner_reclaim_auth = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&owner_tree, &owner_seed, 3, chain_id, &owner_reclaim)
                .unwrap(),
        );
        let reclaim_res = rt
            .execute_intent_bundle_at_epoch(&owner_reclaim, &owner_reclaim_auth, 11)
            .unwrap();
        assert_eq!(reclaim_res.routing_class, BundleRoutingClass::SharedDag);
        assert_eq!(rt.object(500).unwrap().escrowed_vern, 0);
        assert_eq!(rt.balance_of(&funder), 6_000 + 1_750);
        assert_eq!(rt.total_supply_in_runtime(), 10_000);

        // H-17 regression #3: Funding an `ObjectOwner::Immutable` object with > 0 escrow MUST fail!
        let immut_funded = AgiIntentBundle {
            bundle_id: 110,
            legs: vec![IntentLeg::CreateObject {
                creator: funder,
                object_id: 502,
                schema_id: sid,
                owner: ObjectOwner::Immutable,
                initial_fields: vec![0],
                fund_escrow_vern: 1,
            }],
        };
        let immut_auth = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&funder_tree, &funder_seed, 1, chain_id, &immut_funded)
                .unwrap(),
        );
        assert!(matches!(
            rt.execute_intent_bundle_at_epoch(&immut_funded, &immut_auth, 11),
            Err(AgiRuntimeError::UnauthorizedOwner)
        ));

        // L-11 regression: Direct `execute_express_on_object` MUST reject non-canonical field >= PRIME_P!
        let mut bad_obj = AgiObject {
            object_id: 999,
            schema_id: sid,
            authorized_program_id: None,
            owner: ObjectOwner::Address(funder),
            version: 0,
            fields: vec![crate::field::PRIME_P],
            escrowed_vern: 100,
        };
        let prog_ref = rt.programs.get(&pid).unwrap();
        assert!(matches!(
            AgiRuntime::execute_express_on_object(prog_ref, &mut bad_obj, &[1], &[allowed_vendor]),
            Err(AgiRuntimeError::InvalidFieldValue)
        ));
    }

    #[test]
    fn test_c12_m03_confidential_linear_select_mac_checks_and_capability_shared_dag_routing() {
        use crate::spdz_mpc::{ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzProtocolEngine};

        // C-12 #1: Linear-only confidential program MUST detect a 1-validator share tamper!
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let linear_prog = AgiProgram::compile_and_verify(
            "linear_c12",
            [0x12; 32],
            32,
            vec![
                AgiOp::LoadInput { dst: 0, input_idx: 0 },
                AgiOp::AddConst { dst: 0, a: 0, c: 42 },
                AgiOp::StoreField { field_idx: 0, src: 0 },
                AgiOp::Halt,
            ],
        )
        .unwrap();
        let field0 = engine.deal_secret(10).unwrap();
        let mut forged_in = engine.deal_secret(100).unwrap();
        forged_in.shares_mut()[0].value = crate::field::add_mod(forged_in.shares_mut()[0].value, 999);
        assert!(
            AgiRuntime::execute_confidential_spdz(
                1,
                &engine,
                &linear_prog,
                &[field0.clone()],
                &[forged_in],
                vec![],
                &commit,
            )
            .is_err(),
            "C-12: linear-only confidential circuit MUST reject tampered input shares"
        );

        // C-12 #2: Select additive MAC cancellation (+500 on BOTH branches) MUST be caught!
        // C-01: Spin up a fresh untainted SPDZ engine epoch after C-12 #1's MAC abort.
        let engine2 = SpdzProtocolEngine::new(cfg).unwrap();
        let select_prog = AgiProgram::compile_and_verify(
            "select_c12",
            [0x13; 32],
            64,
            vec![
                AgiOp::LoadInput { dst: 0, input_idx: 0 }, // cond = 1
                AgiOp::LoadInput { dst: 1, input_idx: 1 }, // if_nonzero
                AgiOp::LoadInput { dst: 2, input_idx: 2 }, // if_zero
                AgiOp::Select {
                    dst: 0,
                    cond: 0,
                    if_nonzero: 1,
                    if_zero: 2,
                },
                AgiOp::Halt,
            ],
        )
        .unwrap();
        let cond = engine2.deal_secret(1).unwrap();
        let mut b_nz = engine2.deal_secret(100).unwrap();
        let mut b_z = engine2.deal_secret(200).unwrap();
        // Inject identical +500 offset on party 0 into BOTH branches so `diff = b_nz - b_z` cancels it!
        b_nz.shares_mut()[0].value = crate::field::add_mod(b_nz.shares_mut()[0].value, 500);
        b_z.shares_mut()[0].value = crate::field::add_mod(b_z.shares_mut()[0].value, 500);
        let triples = (0..select_prog.spdz_triples_required())
            .map(|_| engine2.generate_beaver_triple().unwrap())
            .collect();
        assert!(
            AgiRuntime::execute_confidential_spdz(
                100,
                &engine2,
                &select_prog,
                &[],
                &[cond, b_nz, b_z],
                triples,
                &commit,
            )
            .is_err(),
            "C-12: Select additive MAC cancellation MUST be caught by blinded SPDZ MAC checks"
        );

        // M-03: Schema with `confidential_allowed == false` MUST reject confidential SPDZ execution!
        let mut rt_schema = AgiRuntime::new();
        let pub_only_schema =
            AgiSchema::define("PublicOnlySchema", vec!["val".into()], false).unwrap();
        let pub_prog = AgiProgram::compile_and_verify(
            "pub_only_prog",
            pub_only_schema.schema_id,
            32,
            vec![AgiOp::LoadConst { dst: 0, val: 1 }, AgiOp::Halt],
        )
        .unwrap();
        let _ = rt_schema.register_schema(pub_only_schema);
        let engine3 =
            SpdzProtocolEngine::new(SpdzCommitteeConfig::default_for_parties(4).unwrap()).unwrap();
        assert!(matches!(
            rt_schema.execute_confidential_spdz_for_schema(
                200,
                &engine3,
                &pub_prog,
                &[],
                &[],
                vec![],
                &commit,
            ),
            Err(AgiRuntimeError::ConfidentialModeDisallowed)
        ));

        // M-03: ObjectOwner::Capability MUST route to ObjectAccessKind::Shared / SharedDag!
        let cap_obj = AgiObject {
            object_id: 99,
            schema_id: [0x22; 32],
            authorized_program_id: None,
            owner: ObjectOwner::Capability([0xCC; 32]),
            version: 0,
            fields: vec![],
            escrowed_vern: 0,
        };
        assert!(matches!(
            cap_obj.access_kind(true),
            ObjectAccessKind::Shared { object_id: 99, mutable: true }
        ));
        let rt = AgiRuntime::new();
        let cap_bundle = AgiIntentBundle {
            bundle_id: 1,
            legs: vec![IntentLeg::CreateObject {
                creator: [0xCC; 32],
                object_id: 99,
                schema_id: [0x22; 32],
                owner: ObjectOwner::Capability([0xCC; 32]),
                initial_fields: vec![],
                fund_escrow_vern: 0,
            }],
        };
        assert_eq!(rt.classify_bundle_routing(&cap_bundle), BundleRoutingClass::SharedDag);
    }

    #[test]
    fn test_r7_c16_h16_m14_principal_auth_replay_epoch_monotonicity_and_confidential_checks() {
        let mut rt = AgiRuntime::new();
        let chain_id = rt.chain_id();
        let victim_seed = OtsSecretSeed::from_master_seed(&[0x41u8; 32]);
        let victim_tree =
            OtsMerkleTree::from_seed(&victim_seed, victim_seed.derive_pub_seed(), 4).unwrap();
        let victim = victim_tree.public_key().root;
        let attacker_seed = OtsSecretSeed::from_master_seed(&[0x42u8; 32]);
        let attacker_tree =
            OtsMerkleTree::from_seed(&attacker_seed, attacker_seed.derive_pub_seed(), 4).unwrap();
        let attacker = attacker_tree.public_key().root;
        rt.credit_account(victim, 10_000);

        // C-16 #1: Unauthenticated Transfer draining victim MUST fail!
        let drain_bundle = AgiIntentBundle {
            bundle_id: 9001,
            legs: vec![IntentLeg::Transfer {
                from: victim,
                to: attacker,
                amount: 5_000,
            }],
        };
        assert_eq!(
            rt.execute_intent_bundle(&drain_bundle, &BundleAuth::new()),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );
        // Even signed by attacker (not victim), draining victim MUST fail!
        let attacker_auth = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&attacker_tree, &attacker_seed, 0, chain_id, &drain_bundle)
                .unwrap(),
        );
        assert_eq!(
            rt.execute_intent_bundle(&drain_bundle, &attacker_auth),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );
        assert_eq!(rt.balance_of(&victim), 10_000);

        // C-16 #2: Honest victim-signed Transfer commits once, and replaying it MUST fail!
        let legit_bundle = AgiIntentBundle {
            bundle_id: 9002,
            legs: vec![IntentLeg::Transfer {
                from: victim,
                to: attacker,
                amount: 1_000,
            }],
        };
        let victim_auth = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&victim_tree, &victim_seed, 0, chain_id, &legit_bundle)
                .unwrap(),
        );
        rt.execute_intent_bundle(&legit_bundle, &victim_auth).unwrap();
        assert_eq!(rt.balance_of(&victim), 9_000);
        assert_eq!(rt.balance_of(&attacker), 1_000);

        // Exact replay rejected with BundleReplayDetected!
        assert_eq!(
            rt.execute_intent_bundle(&legit_bundle, &victim_auth),
            Err(AgiRuntimeError::BundleReplayDetected(9002))
        );
        // Reusing already-burned WOTS+ leaf 0 on a NEW bundle MUST also fail!
        let new_bundle = AgiIntentBundle {
            bundle_id: 9003,
            legs: vec![IntentLeg::Transfer {
                from: victim,
                to: attacker,
                amount: 500,
            }],
        };
        let reused_leaf_auth = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&victim_tree, &victim_seed, 0, chain_id, &new_bundle)
                .unwrap(),
        );
        assert_eq!(
            rt.execute_intent_bundle(&new_bundle, &reused_leaf_auth),
            Err(AgiRuntimeError::UnauthorizedOwner)
        );

        // H-16: Strict monotonic epoch progression!
        rt.set_current_epoch(12).unwrap();
        assert_eq!(rt.current_epoch(), 12);
        assert_eq!(
            rt.set_current_epoch(10),
            Err(AgiRuntimeError::EpochRegression {
                current: 12,
                attempted: 10
            })
        );
        let fresh_auth = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&victim_tree, &victim_seed, 1, chain_id, &new_bundle)
                .unwrap(),
        );
        assert_eq!(
            rt.execute_intent_bundle_at_epoch(&new_bundle, &fresh_auth, 10),
            Err(AgiRuntimeError::EpochRegression {
                current: 12,
                attempted: 10
            })
        );

        // M-14: execute_confidential_spdz_for_schema MUST reject undeployed programs AND
        // mismatched secret_fields.len()!
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let conf_schema =
            AgiSchema::define("ConfM14", vec!["f0".into(), "f1".into()], true).unwrap();
        let sid = rt.register_schema(conf_schema);
        let undeployed = AgiProgram::compile_and_verify(
            "undeployed_m14",
            sid,
            32,
            vec![AgiOp::LoadConst { dst: 0, val: 7 }, AgiOp::Halt],
        )
        .unwrap();
        let f0 = engine.deal_secret(1).unwrap();
        let f1 = engine.deal_secret(2).unwrap();
        assert!(matches!(
            rt.execute_confidential_spdz_for_schema(
                300,
                &engine,
                &undeployed,
                &[f0.clone(), f1.clone()],
                &[],
                vec![],
                &commit,
            ),
            Err(AgiRuntimeError::ProgramNotFound)
        ));
        rt.deploy_program(undeployed.clone()).unwrap();
        // Wrong field count (1 instead of 2) MUST fail InvalidFieldValue!
        assert!(matches!(
            rt.execute_confidential_spdz_for_schema(
                301,
                &engine,
                &undeployed,
                &[f0.clone()],
                &[],
                vec![],
                &commit,
            ),
            Err(AgiRuntimeError::InvalidFieldValue)
        ));
        // Exact deployed program + exact 2 fields succeeds!
        let ok = rt
            .execute_confidential_spdz_for_schema(
                302,
                &engine,
                &undeployed,
                &[f0, f1],
                &[],
                vec![],
                &commit,
            )
            .unwrap();
        assert_eq!(
            engine
                .open_and_mac_check(350, &ok.output_reg0, &commit)
                .unwrap(),
            7
        );

        // R9 H-22 & L-11: Reject wrong-chain capability tracker, cap principal_sigs <= MAX_BUNDLE_LEGS,
        // reject duplicate pubkey.root and unreferenced principals, and meter verification fuel!
        let wrong_chain_tracker = CapabilityLedgerTracker::new(rt.chain_id() ^ 1);
        assert!(matches!(
            rt.attach_capability_tracker(wrong_chain_tracker),
            Err(AgiRuntimeError::UnauthorizedOwner)
        ));

        let alice_seed = OtsSecretSeed::from_master_seed(&[0x41u8; 32]);
        let alice_tree = OtsMerkleTree::from_seed(&alice_seed, [0x11u8; 32], 4).unwrap();
        let alice = alice_tree.public_key().root;
        let bob_seed = OtsSecretSeed::from_master_seed(&[0x42u8; 32]);
        let bob_tree = OtsMerkleTree::from_seed(&bob_seed, [0x22u8; 32], 4).unwrap();
        let bob = bob_tree.public_key().root;
        rt.credit_account(alice, 1_000);
        let bundle = AgiIntentBundle {
            bundle_id: 99_001,
            legs: vec![IntentLeg::Transfer {
                from: alice,
                to: bob,
                amount: 100,
            }],
        };
        let sig_alice_0 =
            PrincipalBundleSig::sign(&alice_tree, &alice_seed, 0, rt.chain_id(), &bundle).unwrap();
        let sig_alice_1 =
            PrincipalBundleSig::sign(&alice_tree, &alice_seed, 1, rt.chain_id(), &bundle).unwrap();
        let sig_bob_unref =
            PrincipalBundleSig::sign(&bob_tree, &bob_seed, 0, rt.chain_id(), &bundle).unwrap();

        // Duplicate principal root rejected BEFORE state bloat!
        let dup_auth = BundleAuth::new()
            .with_principal_sig(sig_alice_0.clone())
            .with_principal_sig(sig_alice_1);
        assert!(matches!(
            rt.execute_intent_bundle(&bundle, &dup_auth),
            Err(AgiRuntimeError::UnauthorizedOwner)
        ));
        // Unreferenced principal rejected BEFORE signature verification or state bloat!
        let unref_auth = BundleAuth::new()
            .with_principal_sig(sig_alice_0.clone())
            .with_principal_sig(sig_bob_unref);
        assert!(matches!(
            rt.execute_intent_bundle(&bundle, &unref_auth),
            Err(AgiRuntimeError::UnauthorizedOwner)
        ));
        // Excess principal_sigs (> MAX_BUNDLE_LEGS) rejected in O(1)!
        let mut flood_auth = BundleAuth::new();
        for _ in 0..(MAX_BUNDLE_LEGS + 1) {
            flood_auth.principal_sigs.push(sig_alice_0.clone());
        }
        assert!(matches!(
            rt.execute_intent_bundle(&bundle, &flood_auth),
            Err(AgiRuntimeError::TooManyBundleLegs { .. })
        ));
        // Clean single referenced principal succeeds and meters PRINCIPAL_SIG_VERIFY_FUEL!
        let good_auth = BundleAuth::new().with_principal_sig(sig_alice_0);
        let rcpt = rt.execute_intent_bundle(&bundle, &good_auth).unwrap();
        assert_eq!(rcpt.total_fuel_used, PRINCIPAL_SIG_VERIFY_FUEL + NON_VM_LEG_FUEL);
    }

    #[test]
    fn test_r14_h22_m15_m16_m17_l08_unified_leaves_cap_fuel_multi_transfer_wal_and_spdz_bound() {
        use crate::agent_capability::{
            AgentCapabilityCert, CAP_DOMAIN_AGI_PROGRAM, CapabilityLedgerTracker,
            DelegatedAgentWallet,
        };
        use crate::spdz_mpc::{ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzProtocolEngine};

        let chain_id = DEFAULT_AGI_CHAIN_ID;
        let owner_seed = OtsSecretSeed::from_parts([0x31u8; 32], [0x41u8; 32]);
        let owner_tree = OtsMerkleTree::from_seed(&owner_seed, [0x51u8; 32], 5).unwrap();
        let owner_root = owner_tree.public_key().root;

        let agent_seed = OtsSecretSeed::from_parts([0x32u8; 32], [0x42u8; 32]);
        let agent_tree = OtsMerkleTree::from_seed(&agent_seed, [0x52u8; 32], 5).unwrap();
        let agent_root = agent_tree.public_key().root;

        let vendor_a = [0xA1u8; 32];
        let vendor_b = [0xB2u8; 32];
        let decoy = [0xD3u8; 32];

        let mut rt = AgiRuntime::new();
        rt.credit_account(owner_root, 100_000);
        rt.credit_account(agent_root, 10_000);
        let tracker = CapabilityLedgerTracker::new(chain_id);
        rt.attach_capability_tracker(tracker).unwrap();
        rt.set_current_epoch(5).unwrap();

        // Issue capability cert using owner leaf 0, registered via unified `register_capability_cert` (H-22)!
        let cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            0, // owner leaf 0
            agent_tree.public_key(),
            chain_id,
            0,
            1,
            50,
            5_000,
            1_000,
            2_000,
            CAP_DOMAIN_AGI_PROGRAM,
            vec![vendor_a, vendor_b],
            901,
        )
        .unwrap();
        let cert_id = cert.cert_id;
        rt.register_capability_cert(cert.clone()).unwrap();

        // H-22: Owner leaf 0 was burned by register_capability_cert -> MUST be rejected in PrincipalBundleSig!
        let owner_xfer = AgiIntentBundle {
            bundle_id: 1,
            legs: vec![IntentLeg::Transfer {
                from: owner_root,
                to: vendor_a,
                amount: 10,
            }],
        };
        let reused_owner_sig =
            PrincipalBundleSig::sign(&owner_tree, &owner_seed, 0, chain_id, &owner_xfer).unwrap();
        assert_eq!(
            rt.execute_intent_bundle(
                &owner_xfer,
                &BundleAuth::new().with_principal_sig(reused_owner_sig)
            ),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "H-22: owner leaf burned during cert registration must NOT be reusable as PrincipalBundleSig!"
        );

        // Deploy a 2-transfer program and fund a Capability-owned object.
        let sid = rt.register_schema(AgiSchema::define("MultiSplit", vec!["x".into()], true).unwrap());
        let prog = AgiProgram::compile_and_verify(
            "two_xfers",
            sid,
            1_000,
            vec![
                AgiOp::LoadInput { dst: 1, input_idx: 0 },
                AgiOp::LoadInput { dst: 2, input_idx: 1 },
                AgiOp::EmitTransfer { recipient_slot: 0, amount_reg: 1 },
                AgiOp::EmitTransfer { recipient_slot: 1, amount_reg: 2 },
                AgiOp::Halt,
            ],
        )
        .unwrap();
        let pid = rt.deploy_program(prog).unwrap();
        let create_obj = AgiIntentBundle {
            bundle_id: 2,
            legs: vec![IntentLeg::CreateObject {
                creator: owner_root,
                object_id: 77,
                schema_id: sid,
                owner: ObjectOwner::Capability(cert_id),
                initial_fields: vec![0],
                fund_escrow_vern: 2_000,
            }],
        };
        let create_sig =
            PrincipalBundleSig::sign(&owner_tree, &owner_seed, 1, chain_id, &create_obj).unwrap();
        rt.execute_intent_bundle(&create_obj, &BundleAuth::new().with_principal_sig(create_sig))
            .unwrap();

        // M-15: Empty BundleAuth invoking Capability object MUST fail closed BEFORE VM execution!
        let unauth_cap = AgiIntentBundle {
            bundle_id: 3,
            legs: vec![IntentLeg::InvokeProgram {
                caller: agent_root,
                program_id: pid,
                object_id: 77,
                expected_version: 0,
                inputs: vec![50, 0],
                recipients: vec![vendor_a, vendor_b],
            }],
        };
        assert_eq!(
            rt.execute_intent_bundle(&unauth_cap, &BundleAuth::new()),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "M-15: unauthenticated Capability invocation must fail closed before VM execution"
        );

        // M-16: Program emitting [(vendor_a, 50), (vendor_b, 0)] MUST be rejected (zero-amount padding transfer)!
        let mut agent_wallet = DelegatedAgentWallet::new(
            cert,
            OtsSecretSeed::from_parts([0x32u8; 32], [0x42u8; 32]),
            agent_tree.clone(),
        )
        .unwrap();
        let pad_bundle = AgiIntentBundle {
            bundle_id: 4,
            legs: vec![IntentLeg::InvokeProgram {
                caller: agent_root,
                program_id: pid,
                object_id: 77,
                expected_version: 0,
                inputs: vec![50, 0],
                recipients: vec![vendor_a, vendor_b],
            }],
        };
        let pad_dig = pad_bundle.canonical_digest(chain_id);
        let pad_req = agent_wallet
            .sign_spend(5, CAP_DOMAIN_AGI_PROGRAM, vendor_a, 50, pad_dig)
            .unwrap(); // consumes agent leaf 0
        assert_eq!(
            rt.execute_intent_bundle(&pad_bundle, &BundleAuth::new().with_capability_spend(pad_req)),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "M-16: zero-amount transfer padding when leg_outflow > 0 MUST be rejected"
        );

        // M-16: Multi-transfer [(vendor_a, 40), (vendor_b, 60)] MUST reject 1 single decoy spend
        // request and succeed ONLY with 2 recipient-bound spend requests, metering BOTH WOTS+ sigs (M-15)!
        let multi_bundle = AgiIntentBundle {
            bundle_id: 5,
            legs: vec![IntentLeg::InvokeProgram {
                caller: agent_root,
                program_id: pid,
                object_id: 77,
                expected_version: 0,
                inputs: vec![40, 60],
                recipients: vec![vendor_a, vendor_b],
            }],
        };
        let multi_dig = multi_bundle.canonical_digest(chain_id);
        let bad_single = agent_wallet
            .sign_spend(5, CAP_DOMAIN_AGI_PROGRAM, decoy, 100, multi_dig)
            .unwrap(); // consumes agent leaf 1
        assert_eq!(
            rt.execute_intent_bundle(
                &multi_bundle,
                &BundleAuth::new().with_capability_spend(bad_single)
            ),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "M-16: single decoy DelegatedSpendRequest must NOT authorize multi-transfer capability leg"
        );
        let req_a = agent_wallet
            .sign_spend(5, CAP_DOMAIN_AGI_PROGRAM, vendor_a, 40, multi_dig)
            .unwrap(); // agent leaf 2
        let spent_leaf_idx = req_a.agent_sig.leaf_index;
        let req_b = agent_wallet
            .sign_spend(5, CAP_DOMAIN_AGI_PROGRAM, vendor_b, 60, multi_dig)
            .unwrap(); // agent leaf 3
        let multi_rcpt = rt
            .execute_intent_bundle(
                &multi_bundle,
                &BundleAuth::new()
                    .with_capability_spend(req_a)
                    .with_capability_spend(req_b),
            )
            .unwrap();
        // M-15: Both WOTS+ capability spend signatures MUST be fuel-metered!
        assert!(
            multi_rcpt.total_fuel_used >= 2 * PRINCIPAL_SIG_VERIFY_FUEL,
            "M-15: both capability spend WOTS+ verifications must be fuel-metered"
        );
        assert_eq!(rt.balance_of(&vendor_a), 40);
        assert_eq!(rt.balance_of(&vendor_b), 60);

        // H-22: Agent leaf spent in DelegatedSpendRequest (`spent_leaf_idx = 2`) MUST be rejected
        // if reused in a PrincipalBundleSig!
        let agent_xfer = AgiIntentBundle {
            bundle_id: 6,
            legs: vec![IntentLeg::Transfer {
                from: agent_root,
                to: vendor_a,
                amount: 10,
            }],
        };
        let replay_sig = PrincipalBundleSig::sign(
            &agent_tree,
            &agent_seed,
            spent_leaf_idx,
            chain_id,
            &agent_xfer,
        )
        .unwrap();
        assert_eq!(
            rt.execute_intent_bundle(
                &agent_xfer,
                &BundleAuth::new().with_principal_sig(replay_sig)
            ),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "H-22: agent leaf spent in DelegatedSpendRequest must NOT be reusable in PrincipalBundleSig!"
        );

        // M-17: Production WAL-verified `PrincipalBundleSig::sign_with_verified_leaf` works end-to-end!
        let tmp_dir = std::env::temp_dir().join(format!("vrnm_r14_m17_wal_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).unwrap();
        let mut wal = vernam_persist::OtsWalStore::open(&tmp_dir, 1, [0x39u8; 32]).unwrap();
        let wal_leaf = wal
            .burn_leaf_and_fsync(agent_xfer.canonical_digest(chain_id), 1)
            .unwrap();
        drop(wal);
        let _ = std::fs::remove_dir_all(&tmp_dir);
        let fresh_seed = OtsSecretSeed::from_parts([0x39u8; 32], [0x49u8; 32]);
        let fresh_tree = OtsMerkleTree::from_seed(&fresh_seed, [0x59u8; 32], 4).unwrap();
        let wal_sig = PrincipalBundleSig::sign_with_verified_leaf(
            &fresh_tree,
            &fresh_seed,
            wal_leaf,
            chain_id,
            &agent_xfer,
        )
        .unwrap();
        assert_eq!(wal_sig.sig.leaf_index, 0);

        // L-08: execute_confidential_spdz rejects > 256 secret_inputs BEFORE pre-fuel SPDZ verification!
        let spdz = SpdzProtocolEngine::new(SpdzCommitteeConfig::default_for_parties(4).unwrap()).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let zero_auth = spdz.deal_secret(0).unwrap();
        let huge_inputs = vec![zero_auth.clone(); 257];
        let conf_prog = AgiProgram::compile_and_verify("noop", sid, 100, vec![AgiOp::Halt]).unwrap();
        let err_l08 = match AgiRuntime::execute_confidential_spdz(
            1,
            &spdz,
            &conf_prog,
            &[zero_auth],
            &huge_inputs,
            Vec::new(),
            &commit,
        ) {
            Ok(_) => panic!("L-08: >256 secret_inputs must be rejected"),
            Err(e) => e,
        };
        assert_eq!(
            err_l08,
            AgiRuntimeError::InvalidFieldValue,
            "L-08: > 256 secret_inputs must be rejected before pre-fuel SPDZ verify_wires_blinded"
        );
    }

    #[test]
    fn test_r15_high14_all_cross_registry_spent_leaf_bypasses_blocked() {
        use crate::agent_capability::{
            AgentCapabilityCert, CAP_DOMAIN_AGI_PROGRAM, CAP_DOMAIN_EXPRESS,
            CapabilityLedgerTracker, CapabilityRevocation, DelegatedAgentWallet,
        };

        let chain_id = DEFAULT_AGI_CHAIN_ID;
        let owner_seed = OtsSecretSeed::from_master_seed(&[0xE1u8; 32]);
        let owner_tree =
            OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let owner_root = owner_tree.public_key().root;

        let agent_seed = OtsSecretSeed::from_master_seed(&[0xE2u8; 32]);
        let agent_tree =
            OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
        let agent_root = agent_tree.public_key().root;
        let recip = [0xF1u8; 32];

        // Pre-populate a CapabilityLedgerTracker BEFORE attaching to AgiRuntime so we test ALL
        // cross-registry vectors even without `AgiRuntime::spent_principal_leaves` having seen them:
        let mut tracker = CapabilityLedgerTracker::new(chain_id);

        // 1. Expired cert (epoch 10..=12): owner leaf 0 issues, agent leaf 0 spends in epoch 10,
        //    owner leaf 1 revokes at epoch 11, then epoch advances to 15 (cert expired!).
        let cert_expired = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            0,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            12,
            1_000,
            400,
            600,
            CAP_DOMAIN_AGI_PROGRAM | CAP_DOMAIN_EXPRESS,
            vec![recip],
            1,
        )
        .unwrap();
        tracker.register_cert(cert_expired.clone()).unwrap();
        let mut exp_wallet = DelegatedAgentWallet::new(
            cert_expired.clone(),
            OtsSecretSeed::from_master_seed(&[0xE2u8; 32]),
            agent_tree.clone(),
        )
        .unwrap();
        let spend_leaf_0 = exp_wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, recip, 50, [0x10u8; 32])
            .unwrap();
        assert_eq!(spend_leaf_0.agent_sig.leaf_index, 0);
        tracker.authorize_and_record_spend(&spend_leaf_0, 10).unwrap();

        let rev_leaf_1 = CapabilityRevocation::sign(
            &owner_tree,
            &owner_seed,
            1,
            chain_id,
            cert_expired.cert_id,
            1,
            11,
        )
        .unwrap();
        tracker.apply_revocation(&rev_leaf_1, 10).unwrap();

        // 2. Unreferenced cert (owns ZERO AgiObjects in rt.objects, never referenced in bundle):
        //    owner leaf 2 issues; agent leaf 1 spends!
        let cert_unref = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            2,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            400,
            600,
            CAP_DOMAIN_EXPRESS,
            vec![recip],
            2,
        )
        .unwrap();
        tracker.register_cert(cert_unref.clone()).unwrap();
        let mut unref_wallet = DelegatedAgentWallet::new(
            cert_unref.clone(),
            OtsSecretSeed::from_master_seed(&[0xE2u8; 32]),
            agent_tree.clone(),
        )
        .unwrap();
        let _ = unref_wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, recip, 10, [0x20u8; 32])
            .unwrap(); // skip leaf 0
        let spend_unref_leaf_1 = unref_wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, recip, 50, [0x21u8; 32])
            .unwrap();
        assert_eq!(spend_unref_leaf_1.agent_sig.leaf_index, 1);
        tracker
            .authorize_and_record_spend(&spend_unref_leaf_1, 10)
            .unwrap();

        // Advance tracker past cert_expired.epoch_end (15 > 12)!
        tracker.advance_epoch(15).unwrap();

        let mut rt = AgiRuntime::from_genesis_balances(
            chain_id,
            &[(owner_root, 10_000), (agent_root, 10_000)],
        )
        .unwrap();
        rt.set_current_epoch(15).unwrap();
        rt.attach_capability_tracker(tracker).unwrap();

        let xfer_from = |id: u64, from: [u8; 32]| AgiIntentBundle {
            bundle_id: id,
            legs: vec![IntentLeg::Transfer {
                from,
                to: recip,
                amount: 10,
            }],
        };

        // Bypass #1 (Expired-cert agent leaf 0): MUST be rejected!
        let b1 = xfer_from(1, agent_root);
        let a1 = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&agent_tree, &agent_seed, 0, chain_id, &b1).unwrap(),
        );
        assert_eq!(
            rt.execute_intent_bundle(&b1, &a1),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "HIGH-14 #1: expired-cert spent agent leaf 0 MUST be rejected as PrincipalBundleSig"
        );

        // Bypass #2 (Owner revocation leaf 1): MUST be rejected!
        let b2 = xfer_from(2, owner_root);
        let a2 = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&owner_tree, &owner_seed, 1, chain_id, &b2).unwrap(),
        );
        assert_eq!(
            rt.execute_intent_bundle(&b2, &a2),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "HIGH-14 #2: owner revocation leaf 1 MUST be rejected as PrincipalBundleSig"
        );

        // Bypass #3a (Unreferenced cert owner issuance leaf 2): MUST be rejected!
        let b3 = xfer_from(3, owner_root);
        let a3 = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&owner_tree, &owner_seed, 2, chain_id, &b3).unwrap(),
        );
        assert_eq!(
            rt.execute_intent_bundle(&b3, &a3),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "HIGH-14 #3a: unreferenced-cert owner leaf 2 MUST be rejected as PrincipalBundleSig"
        );

        // Bypass #3b (Unreferenced cert agent leaf 1): MUST be rejected!
        let b4 = xfer_from(4, agent_root);
        let a4 = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&agent_tree, &agent_seed, 1, chain_id, &b4).unwrap(),
        );
        assert_eq!(
            rt.execute_intent_bundle(&b4, &a4),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "HIGH-14 #3b: unreferenced-cert spent agent leaf 1 MUST be rejected as PrincipalBundleSig"
        );

        // Fresh unused leaf 5 on owner & agent STILL succeeds cleanly!
        let b5 = xfer_from(5, owner_root);
        let a5 = BundleAuth::new().with_principal_sig(
            PrincipalBundleSig::sign(&owner_tree, &owner_seed, 5, chain_id, &b5).unwrap(),
        );
        rt.execute_intent_bundle(&b5, &a5).unwrap();
        assert_eq!(rt.balance_of(&recip), 10);

        // Bypass #4: Attaching a tracker whose spent leaves overlap already-burned
        // `spent_principal_leaves` (owner leaf 5) MUST be rejected by `attach_capability_tracker`!
        let mut overlapping_tracker = CapabilityLedgerTracker::new(chain_id);
        let overlap_cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            5,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            400,
            600,
            CAP_DOMAIN_EXPRESS,
            vec![recip],
            9,
        )
        .unwrap();
        overlapping_tracker.register_cert(overlap_cert).unwrap();
        assert_eq!(
            rt.attach_capability_tracker(overlapping_tracker),
            Err(AgiRuntimeError::UnauthorizedOwner),
            "HIGH-14 #4: attach_capability_tracker must reject overlapping spent leaves"
        );
    }
}
