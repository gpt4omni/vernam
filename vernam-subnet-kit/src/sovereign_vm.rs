#![forbid(unsafe_code)]

//! Capability-Safe Deterministic Custom-Code Micro-VM (`VernamCustomVm`),
//! Single-Pass ASI-Speed Script Compiler (`compile_vernam_script`),
//! First-Class Optimistic Rollup Adapter (`VmSubnetEngine`), and
//! Attenuating Agent-Swarm Capability Trees (`AttenuatingCapTree`).
//!
//! Security and determinism properties:
//! - Zero external crates, zero `unsafe` (`#![forbid(unsafe_code)]`), zero floating-point math.
//! - Bit-exact cross-CPU determinism across `x86_64`, `aarch64`, and `RISC-V`.
//! - Structural zero-reentrancy ISA: `VmOp` contains NO external-call opcode, making
//!   reentrancy attacks impossible by construction.
//! - Transactional capability-bounded execution: all `KvPut` writes and `EmitTransfer`
//!   outputs stage in a reusable scratch overlay and commit ONLY on clean `Halt`. Any
//!   assertion failure, gas exhaustion, divide-by-zero, overflow, or capability breach
//!   rolls back 100% of state writes and transfers atomically.
//! - ASI-speed compilation and execution: single-pass zero-allocation label resolution and
//!   pre-validated flat `&[VmOp]` dispatch with stack `[u128; 32]` registers and reusable
//!   `VmScratchpad` for zero-heap-allocation hot-path execution.
//! - Attenuating agent-swarm capability trees: cold human root -> orchestrator -> sub-agent
//!   -> tool call with WOTS+-signed monotonic attenuation and strict global root-budget cap.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use vernam_primitives::field::{add_mod, mul_mod};

use vernam_rs::address::VernamAddress;
use vernam_rs::keccak::{Sha3_256, ct_eq_32};
use vernam_rs::ots_sig::{
    OTS_PUBKEY_BYTES, OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature,
    SpentLeafRegistry, TxDomain, verify_ots_signature,
};
use crate::sovereign_assets::{AssetId, is_safe_ascii_name};
use crate::sovereign_subnet::{
    CustomStateMachine, ExitMerkleProof, MAX_ADAPTER_ID_LEN, MAX_STF_PAYLOAD_BYTES,
    SovereignSubnetError, StfInput, StfOutput, SubnetId, build_exit_merkle_proof,
    compute_exit_withdrawal_leaf, compute_stf_state_root, compute_withdrawals_merkle_root,
};

/// Number of general-purpose 128-bit registers (`r0..r31`).
pub const VM_NUM_REGS: usize = 32;

/// Maximum number of instructions permitted in a single [`VmProgram`].
pub const MAX_VM_PROGRAM_OPS: usize = 4_096;

/// Maximum script source byte length accepted by [`compile_vernam_script`] (`256 KiB`, `MED-06`).
pub const MAX_VM_SOURCE_BYTES: usize = 262_144;

/// Maximum number of label declarations accepted by [`compile_vernam_script`] (`MED-06`).
pub const MAX_VM_LABELS: usize = MAX_VM_PROGRAM_OPS;

/// Maximum canonical binary byte length of a serialized [`VmProgram`] (`128 KiB`).
pub const MAX_VM_PROGRAM_BYTES: usize = 131_072;

/// Maximum number of KV entries permitted in a [`VmKvStore`].
pub const MAX_VM_KV_ENTRIES: usize = 4_096;

/// Maximum number of input arguments passed into a VM execution.
pub const MAX_VM_ARGS: usize = 32;

/// Maximum number of asset capabilities bound to a single VM execution.
pub const MAX_VM_CAPABILITIES: usize = 32;

/// Maximum number of allowed recipients listed on a single [`VmAssetCapability`].
pub const MAX_VM_ALLOWED_RECIPIENTS: usize = 64;

/// Maximum number of asset transfers emitted by a single VM execution.
pub const MAX_VM_TRANSFERS_PER_EXEC: usize = 64;

/// Maximum number of events emitted by a single VM execution.
pub const MAX_VM_EVENTS_PER_EXEC: usize = 64;

/// Maximum gas limit accepted for a single VM execution.
pub const MAX_VM_GAS_LIMIT: u64 = 10_000_000;

/// Maximum delegation depth in an [`AttenuatingCapTree`] (root is depth `0`).
pub const MAX_CAP_TREE_DEPTH: u8 = 8;

/// Maximum allowed recipients or assets listed in a capability tree grant.
pub const MAX_CAP_TREE_ALLOWLIST: usize = 256;

/// Canonical binary magic header for [`VmProgram`].
const VM_PROGRAM_MAGIC: [u8; 4] = *b"VVM1";

/// Canonical binary format version for [`VmProgram`].
const VM_PROGRAM_VERSION: u8 = 1;

/// Canonical binary magic header for [`VmKvStore`].
const VM_KV_MAGIC: [u8; 4] = *b"VKV1";

/// Canonical binary magic header for [`VmSubnetState`] (`C-03`, `C-04`, `H-04`, `HIGH-19`, `MED-13`, `CRIT-4`).
const VM_SUBNET_STATE_MAGIC: [u8; 4] = *b"VMS3";

/// Canonical binary magic header for [`VmBlockPayload`] (`C-04`, `MED-13`, `CRIT-4`).
const VM_PAYLOAD_MAGIC: [u8; 4] = *b"VPL3";

/// Domain tag for deterministic [`VmProgram::program_id`] derivation.
const VM_PROGRAM_ID_DOMAIN: &[u8] = b"VRNM-VM-PROG-V1";

/// Domain tag for the `Sha3Hash2` instruction.
const VM_SHA3_OP_DOMAIN: &[u8] = b"VRNM-VM-HASH2-V1";

/// Domain tag for deterministic VM execution receipts root.
const VM_RECEIPTS_DOMAIN: &[u8] = b"VRNM-VM-RCPT-V1";

/// Domain tag for deterministic `VmSubnetEngine` adapter hash.
const VM_ENGINE_HASH_DOMAIN: &[u8] = b"VRNM-VM-ENGINE-V2";

/// Domain tag for deterministic L2->L1 exit nullifier derivation (`H-08`).
const VM_EXIT_NULLIFIER_DOMAIN: &[u8] = b"VRNM-VM-EXIT-NULLIFIER-V1";

/// Domain tag for root capability grant signing and ID derivation.
const VM_CAP_ROOT_DOMAIN: &[u8] = b"VRNM-CAP-ROOT-V1";

/// Domain tag for sub-delegation certificate signing and ID derivation.
const VM_CAP_SUB_DOMAIN: &[u8] = b"VRNM-CAP-SUB-V1";

/// Domain tag for swarm spend request signing.
const VM_CAP_SPEND_DOMAIN: &[u8] = b"VRNM-CAP-SPEND-V1";

/// Domain tag for WOTS+-authenticated capability tree revocation requests (`HIGH-05`).
const VM_CAP_REVOKE_DOMAIN: &[u8] = b"VRNM-CAP-REVOKE-V1";

/// Domain tag for WOTS+-authenticated [`VmBlockPayload`] execution requests (`C-04`, `MED-07`).
const VM_PAYLOAD_SIGN_DOMAIN: &[u8] = b"VRNM-VM-PAYLOAD-V2";

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by VM compilation, binary decoding, execution, or capability trees.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VmError {
    EmptyProgram,
    ProgramTooLarge {
        actual: usize,
        max: usize,
    },
    InvalidRegister(u8),
    InvalidJumpTarget {
        target: u32,
        len: usize,
    },
    InvalidCapabilityIndex {
        idx: u8,
        available: usize,
    },
    InvalidArgIndex {
        idx: u8,
        available: usize,
    },
    GasExhausted {
        used: u64,
        limit: u64,
    },
    GasLimitTooHigh {
        requested: u64,
        max: u64,
    },
    DivisionByZero,
    ArithmeticOverflow(&'static str),
    ArithmeticUnderflow(&'static str),
    AssertionFailed {
        pc: usize,
        reg: u8,
    },
    KvCapacityExceeded {
        max: usize,
    },
    TransferLimitExceeded {
        max: usize,
    },
    EventLimitExceeded {
        max: usize,
    },
    CapabilityCapExceeded {
        cap_idx: u8,
        requested: u64,
        remaining: u64,
    },
    CapabilityRecipientNotAllowed {
        cap_idx: u8,
        recipient: u128,
    },
    InvalidTransferAmount {
        amount: u128,
    },
    NoHaltReached,
    CompileError {
        line: usize,
        message: String,
    },
    InvalidEncoding(String),
    TrailingBytes {
        remaining: usize,
    },
    ProgramNotFound([u8; 32]),
    ProgramAlreadyRegistered([u8; 32]),
    RegistryFrozen,
    InvalidCapabilityConfig(&'static str),
    CapTreeError(String),
}

impl fmt::Display for VmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyProgram => f.write_str("VM program must contain at least one instruction"),
            Self::ProgramTooLarge { actual, max } => {
                write!(f, "VM program size {actual} exceeds strict limit {max}")
            }
            Self::InvalidRegister(r) => write!(f, "invalid VM register r{r} (valid: r0..r31)"),
            Self::InvalidJumpTarget { target, len } => {
                write!(f, "invalid VM jump target {target} for program length {len}")
            }
            Self::InvalidCapabilityIndex { idx, available } => {
                write!(
                    f,
                    "capability index {idx} out of bounds (available: {available})"
                )
            }
            Self::InvalidArgIndex { idx, available } => {
                write!(f, "argument index {idx} out of bounds (available: {available})")
            }
            Self::GasExhausted { used, limit } => {
                write!(f, "VM gas exhausted: used {used} exceeds limit {limit}")
            }
            Self::GasLimitTooHigh { requested, max } => {
                write!(f, "VM gas limit {requested} exceeds max {max}")
            }
            Self::DivisionByZero => f.write_str("VM division or modulo by zero"),
            Self::ArithmeticOverflow(op) => write!(f, "VM checked arithmetic overflow in {op}"),
            Self::ArithmeticUnderflow(op) => write!(f, "VM checked arithmetic underflow in {op}"),
            Self::AssertionFailed { pc, reg } => {
                write!(f, "VM assertion failed at pc={pc} (r{reg} == 0)")
            }
            Self::KvCapacityExceeded { max } => {
                write!(f, "VM KV store exceeded strict capacity {max}")
            }
            Self::TransferLimitExceeded { max } => {
                write!(f, "VM emitted more than {max} transfers in one execution")
            }
            Self::EventLimitExceeded { max } => {
                write!(f, "VM emitted more than {max} events in one execution")
            }
            Self::CapabilityCapExceeded {
                cap_idx,
                requested,
                remaining,
            } => write!(
                f,
                "capability #{cap_idx} budget exceeded: requested {requested} > remaining {remaining}"
            ),
            Self::CapabilityRecipientNotAllowed { cap_idx, recipient } => write!(
                f,
                "recipient {recipient} not allowed by capability #{cap_idx}"
            ),
            Self::InvalidTransferAmount { amount } => {
                write!(f, "invalid VM transfer amount {amount} (must be in 1..=u64::MAX)")
            }
            Self::NoHaltReached => {
                f.write_str("VM reached end of program without executing HALT")
            }
            Self::CompileError { line, message } => {
                write!(f, "VM script compile error at line {line}: {message}")
            }
            Self::InvalidEncoding(msg) => write!(f, "invalid VM binary encoding: {msg}"),
            Self::TrailingBytes { remaining } => {
                write!(f, "unexpected {remaining} trailing byte(s) in VM payload")
            }
            Self::ProgramNotFound(_) => f.write_str("VM program_id not found in registry"),
            Self::ProgramAlreadyRegistered(_) => {
                f.write_str("VM program_id already registered")
            }
            Self::RegistryFrozen => {
                f.write_str("VM ProgramRegistry is frozen at genesis; out-of-state deployment forbidden")
            }
            Self::InvalidCapabilityConfig(msg) => {
                write!(f, "invalid VM capability configuration: {msg}")
            }
            Self::CapTreeError(msg) => write!(f, "capability tree error: {msg}"),
        }
    }
}

impl Error for VmError {}

impl From<OtsError> for VmError {
    fn from(e: OtsError) -> Self {
        Self::CapTreeError(format!("OTS signature error: {e}"))
    }
}

// ============================================================================
// Structural Zero-Reentrancy ISA (`VmOp`)
// ============================================================================

/// Deterministic, capability-safe, zero-reentrancy instruction set for [`VernamCustomVm`].
///
/// By architectural design there is NO external-call opcode anywhere in this enum.
/// Reentrancy is structurally impossible at the ISA level.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmOp {
    /// `regs[dst] = value`
    LoadConst { dst: u8, value: u128 },
    /// `regs[dst] = ctx.args[arg_idx]`
    LoadArg { dst: u8, arg_idx: u8 },
    /// `regs[dst] = cap_remaining[cap_idx] as u128`
    LoadCapRemaining { dst: u8, cap_idx: u8 },
    /// `regs[dst] = ctx.sender_id`
    LoadSenderId { dst: u8 },
    /// `regs[dst] = ctx.timestamp_secs as u128`
    LoadTimestamp { dst: u8 },
    /// `regs[dst] = ctx.block_height as u128`
    LoadHeight { dst: u8 },
    /// `regs[dst] = regs[src]`
    Mov { dst: u8, src: u8 },
    /// `regs[dst] = checked_add(regs[a], regs[b])`
    Add { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = checked_sub(regs[a], regs[b])`
    Sub { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = checked_mul(regs[a], regs[b])`
    Mul { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = checked_div(regs[a], regs[b])`
    Div { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = checked_rem(regs[a], regs[b])`
    Mod { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = (regs[a] + regs[b]) mod (2^127 - 1)` via `vernam_primitives::field::add_mod`
    FieldAdd { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = (regs[a] * regs[b]) mod (2^127 - 1)` via `vernam_primitives::field::mul_mod`
    FieldMul { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = lo128(SHA3-256("VRNM-VM-HASH2-V1" || regs[a]_le || regs[b]_le))`
    Sha3Hash2 { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = if regs[a] == regs[b] { 1 } else { 0 }`
    CmpEq { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = if regs[a] < regs[b] { 1 } else { 0 }`
    CmpLt { dst: u8, a: u8, b: u8 },
    /// `regs[dst] = if regs[a] >= regs[b] { 1 } else { 0 }`
    CmpGe { dst: u8, a: u8, b: u8 },
    /// Unconditional branch to instruction index `target`.
    Jump { target: u32 },
    /// Branch to `target` if `regs[cond] == 0`.
    JumpIfZero { cond: u8, target: u32 },
    /// Branch to `target` if `regs[cond] != 0`.
    JumpIfNonZero { cond: u8, target: u32 },
    /// Abort and roll back entire execution if `regs[cond] == 0`.
    Assert { cond: u8 },
    /// Load value at static KV key `key` (returns `0` if absent).
    KvGet { dst: u8, key: u64 },
    /// Stage write `kv[key] = regs[src]` in the transactional overlay.
    KvPut { key: u64, src: u8 },
    /// Load value at dynamic KV key `regs[key_reg] as u64` (fails if `regs[key_reg] > u64::MAX`).
    KvGetReg { dst: u8, key_reg: u8 },
    /// Stage write `kv[regs[key_reg] as u64] = regs[src]` in the transactional overlay.
    KvPutReg { key_reg: u8, src: u8 },
    /// Stage a capability-checked asset transfer (committed only on clean `Halt`).
    EmitTransfer {
        cap_idx: u8,
        recipient_reg: u8,
        amount_reg: u8,
    },
    /// Stage a deterministic event log `(topic, regs[value_reg])`.
    EmitEvent { topic: u32, value_reg: u8 },
    /// Commit transactional overlay atomically and terminate execution cleanly.
    Halt,
}

impl VmOp {
    /// Structural proof property: this ISA contains zero external-call opcodes.
    #[inline(always)]
    pub const fn has_external_call_opcode() -> bool {
        false
    }

    /// Exact deterministic gas cost for each opcode (always `>= 1` so all loops are bounded).
    #[inline(always)]
    pub const fn gas_cost(&self) -> u64 {
        match *self {
            Self::LoadConst { .. }
            | Self::LoadArg { .. }
            | Self::LoadSenderId { .. }
            | Self::LoadTimestamp { .. }
            | Self::LoadHeight { .. }
            | Self::Mov { .. }
            | Self::CmpEq { .. }
            | Self::CmpLt { .. }
            | Self::CmpGe { .. }
            | Self::Assert { .. }
            | Self::Halt => 1,
            Self::LoadCapRemaining { .. }
            | Self::Add { .. }
            | Self::Sub { .. }
            | Self::Jump { .. }
            | Self::JumpIfZero { .. }
            | Self::JumpIfNonZero { .. } => 2,
            Self::Mul { .. } | Self::FieldAdd { .. } => 3,
            Self::Div { .. } | Self::Mod { .. } => 4,
            Self::FieldMul { .. } | Self::KvGet { .. } | Self::KvGetReg { .. } => 5,
            Self::EmitEvent { .. } => 8,
            Self::KvPut { .. } | Self::KvPutReg { .. } => 10,
            Self::EmitTransfer { .. } => 20,
            Self::Sha3Hash2 { .. } => 25,
        }
    }

    fn validate(&self, program_len: usize) -> Result<(), VmError> {
        let check_reg = |r: u8| -> Result<(), VmError> {
            if usize::from(r) >= VM_NUM_REGS {
                Err(VmError::InvalidRegister(r))
            } else {
                Ok(())
            }
        };
        let check_target = |target: u32| -> Result<(), VmError> {
            if (target as usize) >= program_len {
                Err(VmError::InvalidJumpTarget {
                    target,
                    len: program_len,
                })
            } else {
                Ok(())
            }
        };
        match *self {
            Self::LoadConst { dst, .. }
            | Self::LoadSenderId { dst }
            | Self::LoadTimestamp { dst }
            | Self::LoadHeight { dst }
            | Self::KvGet { dst, .. } => check_reg(dst),
            Self::LoadArg { dst, arg_idx } => {
                check_reg(dst)?;
                if usize::from(arg_idx) >= MAX_VM_ARGS {
                    return Err(VmError::InvalidArgIndex {
                        idx: arg_idx,
                        available: MAX_VM_ARGS,
                    });
                }
                Ok(())
            }
            Self::LoadCapRemaining { dst, cap_idx } => {
                check_reg(dst)?;
                if usize::from(cap_idx) >= MAX_VM_CAPABILITIES {
                    return Err(VmError::InvalidCapabilityIndex {
                        idx: cap_idx,
                        available: MAX_VM_CAPABILITIES,
                    });
                }
                Ok(())
            }
            Self::Mov { dst, src } => {
                check_reg(dst)?;
                check_reg(src)
            }
            Self::Add { dst, a, b }
            | Self::Sub { dst, a, b }
            | Self::Mul { dst, a, b }
            | Self::Div { dst, a, b }
            | Self::Mod { dst, a, b }
            | Self::FieldAdd { dst, a, b }
            | Self::FieldMul { dst, a, b }
            | Self::Sha3Hash2 { dst, a, b }
            | Self::CmpEq { dst, a, b }
            | Self::CmpLt { dst, a, b }
            | Self::CmpGe { dst, a, b } => {
                check_reg(dst)?;
                check_reg(a)?;
                check_reg(b)
            }
            Self::Jump { target } => check_target(target),
            Self::JumpIfZero { cond, target } | Self::JumpIfNonZero { cond, target } => {
                check_reg(cond)?;
                check_target(target)
            }
            Self::Assert { cond } => check_reg(cond),
            Self::KvPut { src, .. } => check_reg(src),
            Self::KvGetReg { dst, key_reg } => {
                check_reg(dst)?;
                check_reg(key_reg)
            }
            Self::KvPutReg { key_reg, src } => {
                check_reg(key_reg)?;
                check_reg(src)
            }
            Self::EmitTransfer {
                cap_idx,
                recipient_reg,
                amount_reg,
            } => {
                if usize::from(cap_idx) >= MAX_VM_CAPABILITIES {
                    return Err(VmError::InvalidCapabilityIndex {
                        idx: cap_idx,
                        available: MAX_VM_CAPABILITIES,
                    });
                }
                check_reg(recipient_reg)?;
                check_reg(amount_reg)
            }
            Self::EmitEvent { value_reg, .. } => check_reg(value_reg),
            Self::Halt => Ok(()),
        }
    }

    fn encode_into(&self, out: &mut Vec<u8>) {
        match *self {
            Self::LoadConst { dst, value } => {
                out.push(1);
                out.push(dst);
                out.extend_from_slice(&value.to_le_bytes());
            }
            Self::LoadArg { dst, arg_idx } => {
                out.push(2);
                out.push(dst);
                out.push(arg_idx);
            }
            Self::LoadCapRemaining { dst, cap_idx } => {
                out.push(3);
                out.push(dst);
                out.push(cap_idx);
            }
            Self::LoadSenderId { dst } => {
                out.push(4);
                out.push(dst);
            }
            Self::LoadTimestamp { dst } => {
                out.push(5);
                out.push(dst);
            }
            Self::LoadHeight { dst } => {
                out.push(6);
                out.push(dst);
            }
            Self::Mov { dst, src } => {
                out.push(7);
                out.push(dst);
                out.push(src);
            }
            Self::Add { dst, a, b } => {
                out.push(8);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::Sub { dst, a, b } => {
                out.push(9);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::Mul { dst, a, b } => {
                out.push(10);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::Div { dst, a, b } => {
                out.push(11);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::Mod { dst, a, b } => {
                out.push(12);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::FieldAdd { dst, a, b } => {
                out.push(13);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::FieldMul { dst, a, b } => {
                out.push(14);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::Sha3Hash2 { dst, a, b } => {
                out.push(15);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::CmpEq { dst, a, b } => {
                out.push(16);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::CmpLt { dst, a, b } => {
                out.push(17);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::CmpGe { dst, a, b } => {
                out.push(18);
                out.extend_from_slice(&[dst, a, b]);
            }
            Self::Jump { target } => {
                out.push(19);
                out.extend_from_slice(&target.to_le_bytes());
            }
            Self::JumpIfZero { cond, target } => {
                out.push(20);
                out.push(cond);
                out.extend_from_slice(&target.to_le_bytes());
            }
            Self::JumpIfNonZero { cond, target } => {
                out.push(21);
                out.push(cond);
                out.extend_from_slice(&target.to_le_bytes());
            }
            Self::Assert { cond } => {
                out.push(22);
                out.push(cond);
            }
            Self::KvGet { dst, key } => {
                out.push(23);
                out.push(dst);
                out.extend_from_slice(&key.to_le_bytes());
            }
            Self::KvPut { key, src } => {
                out.push(24);
                out.extend_from_slice(&key.to_le_bytes());
                out.push(src);
            }
            Self::KvGetReg { dst, key_reg } => {
                out.push(25);
                out.push(dst);
                out.push(key_reg);
            }
            Self::KvPutReg { key_reg, src } => {
                out.push(26);
                out.push(key_reg);
                out.push(src);
            }
            Self::EmitTransfer {
                cap_idx,
                recipient_reg,
                amount_reg,
            } => {
                out.push(27);
                out.extend_from_slice(&[cap_idx, recipient_reg, amount_reg]);
            }
            Self::EmitEvent { topic, value_reg } => {
                out.push(28);
                out.extend_from_slice(&topic.to_le_bytes());
                out.push(value_reg);
            }
            Self::Halt => {
                out.push(29);
            }
        }
    }

    fn decode_from(reader: &mut SliceCursor<'_>) -> Result<Self, VmError> {
        let tag = reader.read_u8()?;
        match tag {
            1 => Ok(Self::LoadConst {
                dst: reader.read_u8()?,
                value: reader.read_u128()?,
            }),
            2 => Ok(Self::LoadArg {
                dst: reader.read_u8()?,
                arg_idx: reader.read_u8()?,
            }),
            3 => Ok(Self::LoadCapRemaining {
                dst: reader.read_u8()?,
                cap_idx: reader.read_u8()?,
            }),
            4 => Ok(Self::LoadSenderId {
                dst: reader.read_u8()?,
            }),
            5 => Ok(Self::LoadTimestamp {
                dst: reader.read_u8()?,
            }),
            6 => Ok(Self::LoadHeight {
                dst: reader.read_u8()?,
            }),
            7 => Ok(Self::Mov {
                dst: reader.read_u8()?,
                src: reader.read_u8()?,
            }),
            8 => Ok(Self::Add {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            9 => Ok(Self::Sub {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            10 => Ok(Self::Mul {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            11 => Ok(Self::Div {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            12 => Ok(Self::Mod {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            13 => Ok(Self::FieldAdd {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            14 => Ok(Self::FieldMul {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            15 => Ok(Self::Sha3Hash2 {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            16 => Ok(Self::CmpEq {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            17 => Ok(Self::CmpLt {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            18 => Ok(Self::CmpGe {
                dst: reader.read_u8()?,
                a: reader.read_u8()?,
                b: reader.read_u8()?,
            }),
            19 => Ok(Self::Jump {
                target: reader.read_u32()?,
            }),
            20 => Ok(Self::JumpIfZero {
                cond: reader.read_u8()?,
                target: reader.read_u32()?,
            }),
            21 => Ok(Self::JumpIfNonZero {
                cond: reader.read_u8()?,
                target: reader.read_u32()?,
            }),
            22 => Ok(Self::Assert {
                cond: reader.read_u8()?,
            }),
            23 => Ok(Self::KvGet {
                dst: reader.read_u8()?,
                key: reader.read_u64()?,
            }),
            24 => Ok(Self::KvPut {
                key: reader.read_u64()?,
                src: reader.read_u8()?,
            }),
            25 => Ok(Self::KvGetReg {
                dst: reader.read_u8()?,
                key_reg: reader.read_u8()?,
            }),
            26 => Ok(Self::KvPutReg {
                key_reg: reader.read_u8()?,
                src: reader.read_u8()?,
            }),
            27 => Ok(Self::EmitTransfer {
                cap_idx: reader.read_u8()?,
                recipient_reg: reader.read_u8()?,
                amount_reg: reader.read_u8()?,
            }),
            28 => Ok(Self::EmitEvent {
                topic: reader.read_u32()?,
                value_reg: reader.read_u8()?,
            }),
            29 => Ok(Self::Halt),
            other => Err(VmError::InvalidEncoding(format!("unknown opcode tag {other}"))),
        }
    }
}

// ============================================================================
// Bounded Canonical Binary Cursor
// ============================================================================

struct SliceCursor<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> SliceCursor<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn read_bytes(&mut self, n: usize) -> Result<&'a [u8], VmError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| VmError::InvalidEncoding("cursor length overflow".into()))?;
        if end > self.buf.len() {
            return Err(VmError::InvalidEncoding(format!(
                "unexpected EOF: need {n} byte(s), have {}",
                self.remaining()
            )));
        }
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, VmError> {
        Ok(self.read_bytes(1)?[0])
    }

    fn read_u32(&mut self) -> Result<u32, VmError> {
        let b = self.read_bytes(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn read_u64(&mut self) -> Result<u64, VmError> {
        let b = self.read_bytes(8)?;
        let mut arr = [0u8; 8];
        arr.copy_from_slice(b);
        Ok(u64::from_le_bytes(arr))
    }

    fn read_u128(&mut self) -> Result<u128, VmError> {
        let b = self.read_bytes(16)?;
        let mut arr = [0u8; 16];
        arr.copy_from_slice(b);
        Ok(u128::from_le_bytes(arr))
    }

    fn read_array_32(&mut self) -> Result<[u8; 32], VmError> {
        let b = self.read_bytes(32)?;
        let mut arr = [0u8; 32];
        arr.copy_from_slice(b);
        Ok(arr)
    }

    fn finish(self) -> Result<(), VmError> {
        let rem = self.remaining();
        if rem != 0 {
            return Err(VmError::TrailingBytes { remaining: rem });
        }
        Ok(())
    }
}

// ============================================================================
// Pre-Validated Canonical `VmProgram`
// ============================================================================

/// Pre-validated, canonically hashable deterministic VM program.
///
/// Every register index (`0..32`), branch target (`0..ops.len()`), capability index, and
/// argument index is validated once at construction/compile/decode time so the inner VM
/// execution loop performs zero static validation overhead.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VmProgram {
    ops: Vec<VmOp>,
    program_id: [u8; 32],
}

impl VmProgram {
    /// Validate a flat instruction slice and compute its canonical `program_id`.
    pub fn new(ops: Vec<VmOp>) -> Result<Self, VmError> {
        if ops.is_empty() {
            return Err(VmError::EmptyProgram);
        }
        if ops.len() > MAX_VM_PROGRAM_OPS {
            return Err(VmError::ProgramTooLarge {
                actual: ops.len(),
                max: MAX_VM_PROGRAM_OPS,
            });
        }
        let len = ops.len();
        for op in &ops {
            op.validate(len)?;
        }
        let canonical = encode_program_bytes(&ops);
        if canonical.len() > MAX_VM_PROGRAM_BYTES {
            return Err(VmError::ProgramTooLarge {
                actual: canonical.len(),
                max: MAX_VM_PROGRAM_BYTES,
            });
        }
        let program_id = compute_program_id(&canonical);
        Ok(Self { ops, program_id })
    }

    /// Flat pre-validated instruction slice for O(1) execution dispatch.
    #[inline(always)]
    pub fn ops(&self) -> &[VmOp] {
        &self.ops
    }

    /// Deterministic `SHA3-256("VRNM-VM-PROG-V1" || canonical_bytes)` identifier.
    #[inline(always)]
    pub const fn program_id(&self) -> [u8; 32] {
        self.program_id
    }

    /// Number of instructions in this program.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.ops.len()
    }

    /// Always `false` for any valid `VmProgram`.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.ops.is_empty()
    }

    /// Canonical bounded binary representation (`VVM1 || version || count || ops...`).
    pub fn to_canonical_bytes(&self) -> Vec<u8> {
        encode_program_bytes(&self.ops)
    }

    /// Decode and strictly validate a canonical binary [`VmProgram`] with zero trailing bytes.
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Self, VmError> {
        if bytes.len() > MAX_VM_PROGRAM_BYTES {
            return Err(VmError::ProgramTooLarge {
                actual: bytes.len(),
                max: MAX_VM_PROGRAM_BYTES,
            });
        }
        let mut cursor = SliceCursor::new(bytes);
        let magic = cursor.read_bytes(4)?;
        if magic != VM_PROGRAM_MAGIC {
            return Err(VmError::InvalidEncoding("bad VmProgram magic".into()));
        }
        let version = cursor.read_u8()?;
        if version != VM_PROGRAM_VERSION {
            return Err(VmError::InvalidEncoding(format!(
                "unsupported VmProgram version {version}"
            )));
        }
        let count = cursor.read_u32()? as usize;
        if count == 0 {
            return Err(VmError::EmptyProgram);
        }
        if count > MAX_VM_PROGRAM_OPS {
            return Err(VmError::ProgramTooLarge {
                actual: count,
                max: MAX_VM_PROGRAM_OPS,
            });
        }
        let mut ops = Vec::with_capacity(count);
        for _ in 0..count {
            ops.push(VmOp::decode_from(&mut cursor)?);
        }
        cursor.finish()?;
        for op in &ops {
            op.validate(count)?;
        }
        let program_id = compute_program_id(bytes);
        Ok(Self { ops, program_id })
    }
}

fn encode_program_bytes(ops: &[VmOp]) -> Vec<u8> {
    let mut out = Vec::with_capacity(9 + ops.len() * 6);
    out.extend_from_slice(&VM_PROGRAM_MAGIC);
    out.push(VM_PROGRAM_VERSION);
    out.extend_from_slice(&(ops.len() as u32).to_le_bytes());
    for op in ops {
        op.encode_into(&mut out);
    }
    out
}

fn compute_program_id(canonical_bytes: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(VM_PROGRAM_ID_DOMAIN);
    h.update(canonical_bytes);
    h.finalize()
}

// ============================================================================
// Single-Pass Ultra-Fast Text Compiler (`compile_vernam_script`)
// ============================================================================

#[derive(Clone, Copy)]
enum BranchFixupKind {
    Jump,
    JumpIfZero(u8),
    JumpIfNonZero(u8),
}

struct BranchFixup<'a> {
    op_idx: usize,
    line: usize,
    label: &'a str,
    kind: BranchFixupKind,
}

/// Single-pass, zero-dependency, microsecond-latency compiler from readable Vernam VM script
/// assembly into a pre-validated [`VmProgram`].
///
/// Syntax highlights:
/// - Comments start with `#` or `//` and run to end of line.
/// - Labels are declared as `label_name:` (either on their own line or before an instruction).
/// - Registers are `r0`..`r31` (case-insensitive).
/// - Immediate integers accept decimal (`42`, `1_000`) or hexadecimal (`0xFF`).
/// - Branch targets accept either a declared label name or a numeric instruction index.
pub fn compile_vernam_script(source: &str) -> Result<VmProgram, VmError> {
    if source.len() > MAX_VM_SOURCE_BYTES {
        return Err(VmError::CompileError {
            line: 0,
            message: format!(
                "script source length {} exceeds strict limit {MAX_VM_SOURCE_BYTES}",
                source.len()
            ),
        });
    }
    let mut ops: Vec<VmOp> = Vec::with_capacity(64);
    let mut labels: BTreeMap<&str, u32> = BTreeMap::new();
    let mut fixups: Vec<BranchFixup<'_>> = Vec::with_capacity(16);

    for (zero_line, raw_line) in source.lines().enumerate() {
        let line_no = zero_line + 1;
        let stripped = strip_comment(raw_line).trim();
        if stripped.is_empty() {
            continue;
        }

        let mut rest = stripped;
        // Support one or more leading labels like `loop_start:` or `loop_start: ADD r0, r0, r1`.
        loop {
            if let Some(colon_pos) = rest.find(':') {
                let candidate = rest[..colon_pos].trim();
                // Ensure the colon belongs to a single-token label before whitespace.
                if !candidate.is_empty() && !candidate.bytes().any(|b| b.is_ascii_whitespace()) {
                    if !is_valid_label(candidate) {
                        return Err(VmError::CompileError {
                            line: line_no,
                            message: format!("invalid label name '{candidate}'"),
                        });
                    }
                    if labels.len() >= MAX_VM_LABELS {
                        return Err(VmError::CompileError {
                            line: line_no,
                            message: format!("label count exceeds strict limit {MAX_VM_LABELS}"),
                        });
                    }
                    if labels.insert(candidate, ops.len() as u32).is_some() {
                        return Err(VmError::CompileError {
                            line: line_no,
                            message: format!("duplicate label '{candidate}'"),
                        });
                    }
                    rest = rest[colon_pos + 1..].trim();
                    if rest.is_empty() {
                        break;
                    }
                    continue;
                }
            }
            break;
        }

        if rest.is_empty() {
            continue;
        }

        if ops.len() >= MAX_VM_PROGRAM_OPS {
            return Err(VmError::ProgramTooLarge {
                actual: ops.len() + 1,
                max: MAX_VM_PROGRAM_OPS,
            });
        }

        let (mnemonic, args_str) = split_mnemonic(rest);
        let mut args = [""; 4];
        let arg_count = split_args(args_str, &mut args, line_no)?;

        let op = if mnemonic.eq_ignore_ascii_case("LOAD_CONST") {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            VmOp::LoadConst {
                dst: parse_reg(args[0], line_no)?,
                value: parse_u128(args[1], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("LOAD_ARG") {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            let idx = parse_u8(args[1], line_no)?;
            if usize::from(idx) >= MAX_VM_ARGS {
                return Err(VmError::CompileError {
                    line: line_no,
                    message: format!("arg index {idx} out of bounds (max {})", MAX_VM_ARGS - 1),
                });
            }
            VmOp::LoadArg {
                dst: parse_reg(args[0], line_no)?,
                arg_idx: idx,
            }
        } else if mnemonic.eq_ignore_ascii_case("LOAD_CAP_REMAINING") {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            let idx = parse_u8(args[1], line_no)?;
            if usize::from(idx) >= MAX_VM_CAPABILITIES {
                return Err(VmError::CompileError {
                    line: line_no,
                    message: format!(
                        "capability index {idx} out of bounds (max {})",
                        MAX_VM_CAPABILITIES - 1
                    ),
                });
            }
            VmOp::LoadCapRemaining {
                dst: parse_reg(args[0], line_no)?,
                cap_idx: idx,
            }
        } else if mnemonic.eq_ignore_ascii_case("LOAD_SENDER_ID") {
            expect_arg_count(arg_count, 1, line_no, mnemonic)?;
            VmOp::LoadSenderId {
                dst: parse_reg(args[0], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("LOAD_TIMESTAMP") {
            expect_arg_count(arg_count, 1, line_no, mnemonic)?;
            VmOp::LoadTimestamp {
                dst: parse_reg(args[0], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("LOAD_HEIGHT") {
            expect_arg_count(arg_count, 1, line_no, mnemonic)?;
            VmOp::LoadHeight {
                dst: parse_reg(args[0], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("MOV") {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            VmOp::Mov {
                dst: parse_reg(args[0], line_no)?,
                src: parse_reg(args[1], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("ADD") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::Add {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("SUB") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::Sub {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("MUL") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::Mul {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("DIV") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::Div {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("MOD") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::Mod {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("FIELD_ADD") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::FieldAdd {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("FIELD_MUL") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::FieldMul {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("SHA3_HASH2") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::Sha3Hash2 {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("CMP_EQ") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::CmpEq {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("CMP_LT") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::CmpLt {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("CMP_GE") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            VmOp::CmpGe {
                dst: parse_reg(args[0], line_no)?,
                a: parse_reg(args[1], line_no)?,
                b: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("JUMP") || mnemonic.eq_ignore_ascii_case("JMP") {
            expect_arg_count(arg_count, 1, line_no, mnemonic)?;
            let target = resolve_or_defer_branch(
                args[0],
                ops.len(),
                line_no,
                &labels,
                &mut fixups,
                BranchFixupKind::Jump,
            )?;
            VmOp::Jump { target }
        } else if mnemonic.eq_ignore_ascii_case("JUMP_IF_ZERO")
            || mnemonic.eq_ignore_ascii_case("JZ")
        {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            let cond = parse_reg(args[0], line_no)?;
            let target = resolve_or_defer_branch(
                args[1],
                ops.len(),
                line_no,
                &labels,
                &mut fixups,
                BranchFixupKind::JumpIfZero(cond),
            )?;
            VmOp::JumpIfZero { cond, target }
        } else if mnemonic.eq_ignore_ascii_case("JUMP_IF_NON_ZERO")
            || mnemonic.eq_ignore_ascii_case("JUMP_IF_NONZERO")
            || mnemonic.eq_ignore_ascii_case("JNZ")
        {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            let cond = parse_reg(args[0], line_no)?;
            let target = resolve_or_defer_branch(
                args[1],
                ops.len(),
                line_no,
                &labels,
                &mut fixups,
                BranchFixupKind::JumpIfNonZero(cond),
            )?;
            VmOp::JumpIfNonZero { cond, target }
        } else if mnemonic.eq_ignore_ascii_case("ASSERT") {
            expect_arg_count(arg_count, 1, line_no, mnemonic)?;
            VmOp::Assert {
                cond: parse_reg(args[0], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("KV_GET") {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            VmOp::KvGet {
                dst: parse_reg(args[0], line_no)?,
                key: parse_u64(args[1], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("KV_PUT") {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            VmOp::KvPut {
                key: parse_u64(args[0], line_no)?,
                src: parse_reg(args[1], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("KV_GET_REG") {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            VmOp::KvGetReg {
                dst: parse_reg(args[0], line_no)?,
                key_reg: parse_reg(args[1], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("KV_PUT_REG") {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            VmOp::KvPutReg {
                key_reg: parse_reg(args[0], line_no)?,
                src: parse_reg(args[1], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("EMIT_TRANSFER") {
            expect_arg_count(arg_count, 3, line_no, mnemonic)?;
            let cap_idx = parse_u8(args[0], line_no)?;
            if usize::from(cap_idx) >= MAX_VM_CAPABILITIES {
                return Err(VmError::CompileError {
                    line: line_no,
                    message: format!(
                        "capability index {cap_idx} out of bounds (max {})",
                        MAX_VM_CAPABILITIES - 1
                    ),
                });
            }
            VmOp::EmitTransfer {
                cap_idx,
                recipient_reg: parse_reg(args[1], line_no)?,
                amount_reg: parse_reg(args[2], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("EMIT_EVENT") {
            expect_arg_count(arg_count, 2, line_no, mnemonic)?;
            VmOp::EmitEvent {
                topic: parse_u32(args[0], line_no)?,
                value_reg: parse_reg(args[1], line_no)?,
            }
        } else if mnemonic.eq_ignore_ascii_case("HALT") {
            expect_arg_count(arg_count, 0, line_no, mnemonic)?;
            VmOp::Halt
        } else {
            return Err(VmError::CompileError {
                line: line_no,
                message: format!("unknown opcode '{mnemonic}'"),
            });
        };

        ops.push(op);
    }

    // Resolve all deferred forward-branch label fixups in O(log L).
    let prog_len = ops.len();
    for fixup in fixups {
        let Some(&target) = labels.get(fixup.label) else {
            return Err(VmError::CompileError {
                line: fixup.line,
                message: format!("undefined branch label '{}'", fixup.label),
            });
        };
        if (target as usize) >= prog_len {
            return Err(VmError::CompileError {
                line: fixup.line,
                message: format!(
                    "label '{}' points past end of program (pc={target}, len={prog_len})",
                    fixup.label
                ),
            });
        }
        ops[fixup.op_idx] = match fixup.kind {
            BranchFixupKind::Jump => VmOp::Jump { target },
            BranchFixupKind::JumpIfZero(cond) => VmOp::JumpIfZero { cond, target },
            BranchFixupKind::JumpIfNonZero(cond) => VmOp::JumpIfNonZero { cond, target },
        };
    }

    VmProgram::new(ops)
}

#[inline]
fn strip_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'#' {
            return &line[..i];
        }
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            return &line[..i];
        }
        i += 1;
    }
    line
}

#[inline]
fn is_valid_label(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() || bytes.len() > 64 {
        return false;
    }
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return false;
    }
    bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

#[inline]
fn split_mnemonic(line: &str) -> (&str, &str) {
    let bytes = line.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b.is_ascii_whitespace() {
            return (&line[..i], line[i..].trim());
        }
    }
    (line, "")
}

#[inline]
fn split_args<'a>(args_str: &'a str, out: &mut [&'a str; 4], line: usize) -> Result<usize, VmError> {
    if args_str.is_empty() {
        return Ok(0);
    }
    let mut count = 0usize;
    for part in args_str.split(',') {
        let tok = part.trim();
        if tok.is_empty() {
            return Err(VmError::CompileError {
                line,
                message: "empty operand around comma".into(),
            });
        }
        if count >= out.len() {
            return Err(VmError::CompileError {
                line,
                message: "too many operands".into(),
            });
        }
        out[count] = tok;
        count += 1;
    }
    Ok(count)
}

#[inline]
fn expect_arg_count(actual: usize, expected: usize, line: usize, op: &str) -> Result<(), VmError> {
    if actual != expected {
        return Err(VmError::CompileError {
            line,
            message: format!("{op} expects {expected} operand(s), got {actual}"),
        });
    }
    Ok(())
}

#[inline]
fn parse_reg(tok: &str, line: usize) -> Result<u8, VmError> {
    let b = tok.as_bytes();
    if b.len() < 2 || (b[0] != b'r' && b[0] != b'R') {
        return Err(VmError::CompileError {
            line,
            message: format!("expected register r0..r31, got '{tok}'"),
        });
    }
    let num: u8 = tok[1..].parse().map_err(|_| VmError::CompileError {
        line,
        message: format!("invalid register '{tok}'"),
    })?;
    if usize::from(num) >= VM_NUM_REGS {
        return Err(VmError::CompileError {
            line,
            message: format!("register r{num} out of bounds (r0..r31)"),
        });
    }
    Ok(num)
}

#[inline]
fn parse_u128(tok: &str, line: usize) -> Result<u128, VmError> {
    let clean_has_sep = tok.as_bytes().contains(&b'_');
    let parsed = if !clean_has_sep {
        if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            u128::from_str_radix(hex, 16)
        } else {
            tok.parse::<u128>()
        }
    } else {
        let filtered: String = tok.chars().filter(|&c| c != '_').collect();
        if let Some(hex) = filtered
            .strip_prefix("0x")
            .or_else(|| filtered.strip_prefix("0X"))
        {
            u128::from_str_radix(hex, 16)
        } else {
            filtered.parse::<u128>()
        }
    };
    parsed.map_err(|_| VmError::CompileError {
        line,
        message: format!("invalid integer literal '{tok}'"),
    })
}

#[inline]
fn parse_u64(tok: &str, line: usize) -> Result<u64, VmError> {
    let v = parse_u128(tok, line)?;
    u64::try_from(v).map_err(|_| VmError::CompileError {
        line,
        message: format!("integer literal '{tok}' exceeds u64::MAX"),
    })
}

#[inline]
fn parse_u32(tok: &str, line: usize) -> Result<u32, VmError> {
    let v = parse_u128(tok, line)?;
    u32::try_from(v).map_err(|_| VmError::CompileError {
        line,
        message: format!("integer literal '{tok}' exceeds u32::MAX"),
    })
}

#[inline]
fn parse_u8(tok: &str, line: usize) -> Result<u8, VmError> {
    let v = parse_u128(tok, line)?;
    u8::try_from(v).map_err(|_| VmError::CompileError {
        line,
        message: format!("integer literal '{tok}' exceeds u8::MAX"),
    })
}

fn resolve_or_defer_branch<'a>(
    tok: &'a str,
    op_idx: usize,
    line: usize,
    labels: &BTreeMap<&'a str, u32>,
    fixups: &mut Vec<BranchFixup<'a>>,
    kind: BranchFixupKind,
) -> Result<u32, VmError> {
    if tok.as_bytes().first().is_some_and(|b| b.is_ascii_digit()) {
        return parse_u32(tok, line);
    }
    if !is_valid_label(tok) {
        return Err(VmError::CompileError {
            line,
            message: format!("invalid branch target '{tok}'"),
        });
    }
    if let Some(&pc) = labels.get(tok) {
        return Ok(pc);
    }
    fixups.push(BranchFixup {
        op_idx,
        line,
        label: tok,
        kind,
    });
    Ok(0)
}

// ============================================================================
// Transactional Capability-Bounded Execution Engine
// ============================================================================

/// Explicit, bounded asset-spending capability passed by the caller into a VM execution.
///
/// Security invariant (fail-closed):
/// - If `allowed_recipients` is non-empty, ONLY recipients present in `allowed_recipients`
///   may receive transfers from this capability.
/// - If `allowed_recipients` is empty, NO recipient is allowed unless `allow_any_recipient`
///   is explicitly `true`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VmAssetCapability {
    pub asset_id: [u8; 32],
    pub max_amount: u64,
    pub allowed_recipients: Vec<u128>,
    pub allow_any_recipient: bool,
}

impl VmAssetCapability {
    /// Validate capability bounds.
    pub fn validate(&self) -> Result<(), VmError> {
        if self.allowed_recipients.len() > MAX_VM_ALLOWED_RECIPIENTS {
            return Err(VmError::InvalidCapabilityConfig(
                "allowed_recipients exceeds MAX_VM_ALLOWED_RECIPIENTS",
            ));
        }
        Ok(())
    }

    #[inline]
    pub fn allows_recipient(&self, recipient: u128) -> bool {
        if !self.allowed_recipients.is_empty() {
            self.allowed_recipients.contains(&recipient)
        } else {
            self.allow_any_recipient
        }
    }
}

/// Asset transfer emitted by a VM execution (committed only on clean `Halt`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VmTransfer {
    pub cap_idx: u8,
    pub asset_id: [u8; 32],
    pub recipient: u128,
    pub amount: u64,
}

/// Deterministic event emitted by a VM execution (committed only on clean `Halt`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VmEvent {
    pub topic: u32,
    pub value: u128,
}

/// Execution context supplied to [`VernamCustomVm`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VmExecutionContext {
    pub sender_id: u128,
    pub timestamp_secs: u64,
    pub block_height: u64,
    pub gas_limit: u64,
    pub args: Vec<u128>,
    pub capabilities: Vec<VmAssetCapability>,
}

impl VmExecutionContext {
    pub fn validate(&self) -> Result<(), VmError> {
        if self.gas_limit == 0 || self.gas_limit > MAX_VM_GAS_LIMIT {
            return Err(VmError::GasLimitTooHigh {
                requested: self.gas_limit,
                max: MAX_VM_GAS_LIMIT,
            });
        }
        if self.args.len() > MAX_VM_ARGS {
            return Err(VmError::InvalidArgIndex {
                idx: self.args.len().min(u8::MAX as usize) as u8,
                available: MAX_VM_ARGS,
            });
        }
        if self.capabilities.len() > MAX_VM_CAPABILITIES {
            return Err(VmError::InvalidCapabilityIndex {
                idx: self.capabilities.len().min(u8::MAX as usize) as u8,
                available: MAX_VM_CAPABILITIES,
            });
        }
        for cap in &self.capabilities {
            cap.validate()?;
        }
        Ok(())
    }
}

/// Bounded deterministic key-value store backing a custom VM state machine.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VmKvStore {
    entries: BTreeMap<u64, u128>,
}

impl VmKvStore {
    pub fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }

    #[inline]
    pub fn get(&self, key: u64) -> Option<u128> {
        self.entries.get(&key).copied()
    }

    #[inline]
    pub fn get_or_zero(&self, key: u64) -> u128 {
        self.entries.get(&key).copied().unwrap_or(0)
    }

    /// Store `value` at `key`. Writing `0` evicts `key` to free capacity while preserving
    /// `get_or_zero(key) == 0` semantics, preventing permanent `MAX_VM_KV_ENTRIES` bricking (`H-05`).
    pub fn put(&mut self, key: u64, value: u128) -> Result<(), VmError> {
        if value == 0 {
            self.entries.remove(&key);
            return Ok(());
        }
        if !self.entries.contains_key(&key) && self.entries.len() >= MAX_VM_KV_ENTRIES {
            return Err(VmError::KvCapacityExceeded {
                max: MAX_VM_KV_ENTRIES,
            });
        }
        self.entries.insert(key, value);
        Ok(())
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = (&u64, &u128)> {
        self.entries.iter()
    }

    /// Canonical bounded binary encoding (`VKV1 || count(u32) || (key_le(u64), val_le(u128))...`).
    pub fn to_canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(8 + self.entries.len() * 24);
        out.extend_from_slice(&VM_KV_MAGIC);
        out.extend_from_slice(&(self.entries.len() as u32).to_le_bytes());
        for (&k, &v) in &self.entries {
            out.extend_from_slice(&k.to_le_bytes());
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }

    /// Decode a canonical binary [`VmKvStore`] with strict ascending-key ordering and zero trailing bytes.
    /// An empty byte slice decodes to an empty store (convenient for rollup genesis state).
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Self, VmError> {
        if bytes.is_empty() {
            return Ok(Self::new());
        }
        let mut cursor = SliceCursor::new(bytes);
        let magic = cursor.read_bytes(4)?;
        if magic != VM_KV_MAGIC {
            return Err(VmError::InvalidEncoding("bad VmKvStore magic".into()));
        }
        let count = cursor.read_u32()? as usize;
        if count > MAX_VM_KV_ENTRIES {
            return Err(VmError::KvCapacityExceeded {
                max: MAX_VM_KV_ENTRIES,
            });
        }
        let mut entries = BTreeMap::new();
        let mut prev_key: Option<u64> = None;
        for _ in 0..count {
            let k = cursor.read_u64()?;
            let v = cursor.read_u128()?;
            if v == 0 {
                return Err(VmError::InvalidEncoding(
                    "VmKvStore entries must be non-zero (zeros are canonically evicted)".into(),
                ));
            }
            if let Some(prev) = prev_key
                && k <= prev
            {
                return Err(VmError::InvalidEncoding(
                    "VmKvStore keys must be strictly ascending".into(),
                ));
            }
            prev_key = Some(k);
            entries.insert(k, v);
        }
        cursor.finish()?;
        Ok(Self { entries })
    }
}

/// Inline small-overlay capacity before spilling into `BTreeMap` (`HIGH-07`).
/// Keeps single-tx hot paths (`<= 16` writes) zero-alloc L1-resident while guaranteeing worst-case
/// `O(log N)` lookups and writes against adversarial 4,096-key DoS workloads.
const VM_KV_SMALL_CAP: usize = 16;

/// Reusable, pre-allocated workspace enabling zero-heap-allocation repeated VM executions.
#[derive(Debug, Clone)]
pub struct VmScratchpad {
    regs: [u128; VM_NUM_REGS],
    cap_remaining: [u64; MAX_VM_CAPABILITIES],
    cap_count: usize,
    kv_small: [(u64, u128); VM_KV_SMALL_CAP],
    kv_small_len: usize,
    kv_large: BTreeMap<u64, u128>,
    staged_transfers: Vec<VmTransfer>,
    staged_events: Vec<VmEvent>,
}

impl Default for VmScratchpad {
    fn default() -> Self {
        Self::new()
    }
}

impl VmScratchpad {
    /// Allocate a fresh scratchpad with default capacities ready for hot-path reuse.
    pub fn new() -> Self {
        Self {
            regs: [0u128; VM_NUM_REGS],
            cap_remaining: [0u64; MAX_VM_CAPABILITIES],
            cap_count: 0,
            kv_small: [(0u64, 0u128); VM_KV_SMALL_CAP],
            kv_small_len: 0,
            kv_large: BTreeMap::new(),
            staged_transfers: Vec::with_capacity(MAX_VM_TRANSFERS_PER_EXEC),
            staged_events: Vec::with_capacity(MAX_VM_EVENTS_PER_EXEC),
        }
    }

    #[inline(always)]
    fn reset(&mut self, caps: &[VmAssetCapability]) {
        self.regs = [0u128; VM_NUM_REGS];
        self.cap_count = caps.len();
        for (i, cap) in caps.iter().enumerate() {
            self.cap_remaining[i] = cap.max_amount;
        }
        self.kv_small_len = 0;
        if !self.kv_large.is_empty() {
            self.kv_large.clear();
        }
        self.staged_transfers.clear();
        self.staged_events.clear();
    }

    /// Purge all staged buffers, registers, and capability counters on any aborted execution
    /// (`MED-05`).
    #[cold]
    fn clear_on_abort(&mut self) {
        self.regs = [0u128; VM_NUM_REGS];
        for slot in &mut self.cap_remaining[..self.cap_count] {
            *slot = 0;
        }
        self.cap_count = 0;
        self.kv_small_len = 0;
        if !self.kv_large.is_empty() {
            self.kv_large.clear();
        }
        self.staged_transfers.clear();
        self.staged_events.clear();
    }

    #[inline(always)]
    fn kv_overlay_get(&self, store: &VmKvStore, key: u64) -> u128 {
        if self.kv_large.is_empty() {
            let mut i = self.kv_small_len;
            while i > 0 {
                i -= 1;
                let (k, v) = self.kv_small[i];
                if k == key {
                    return v;
                }
            }
            store.get_or_zero(key)
        } else if let Some(&v) = self.kv_large.get(&key) {
            v
        } else {
            store.get_or_zero(key)
        }
    }

    #[inline(always)]
    fn kv_overlay_put(
        &mut self,
        store: &VmKvStore,
        base_kv_len: usize,
        delta_kv_keys: &mut isize,
        key: u64,
        value: u128,
    ) -> Result<(), VmError> {
        if self.kv_large.is_empty() {
            for i in 0..self.kv_small_len {
                if self.kv_small[i].0 == key {
                    let prev_nonzero = self.kv_small[i].1 != 0;
                    let next_nonzero = value != 0;
                    if prev_nonzero != next_nonzero {
                        let next_delta = *delta_kv_keys + if next_nonzero { 1 } else { -1 };
                        let projected = (base_kv_len as isize) + next_delta;
                        if projected > MAX_VM_KV_ENTRIES as isize {
                            return Err(VmError::KvCapacityExceeded {
                                max: MAX_VM_KV_ENTRIES,
                            });
                        }
                        *delta_kv_keys = next_delta;
                    }
                    self.kv_small[i].1 = value;
                    return Ok(());
                }
            }
            let prev_nonzero = store.get(key).is_some();
            let next_nonzero = value != 0;
            // L-01: Skip pure no-op zero writes (absent -> 0) so scratchpad never bloats or inflates kv_writes_committed.
            if !prev_nonzero && !next_nonzero {
                return Ok(());
            }
            if prev_nonzero != next_nonzero {
                let next_delta = *delta_kv_keys + if next_nonzero { 1 } else { -1 };
                let projected = (base_kv_len as isize) + next_delta;
                if projected > MAX_VM_KV_ENTRIES as isize {
                    return Err(VmError::KvCapacityExceeded {
                        max: MAX_VM_KV_ENTRIES,
                    });
                }
                *delta_kv_keys = next_delta;
            }
            if self.kv_small_len < VM_KV_SMALL_CAP {
                self.kv_small[self.kv_small_len] = (key, value);
                self.kv_small_len += 1;
                return Ok(());
            }
            // Spill inline entries into O(log N) BTreeMap once > VM_KV_SMALL_CAP distinct keys are written.
            for i in 0..self.kv_small_len {
                let (k, v) = self.kv_small[i];
                self.kv_large.insert(k, v);
            }
            self.kv_small_len = 0;
            self.kv_large.insert(key, value);
            Ok(())
        } else {
            if let Some(slot) = self.kv_large.get_mut(&key) {
                let prev_nonzero = *slot != 0;
                let next_nonzero = value != 0;
                if prev_nonzero != next_nonzero {
                    let next_delta = *delta_kv_keys + if next_nonzero { 1 } else { -1 };
                    let projected = (base_kv_len as isize) + next_delta;
                    if projected > MAX_VM_KV_ENTRIES as isize {
                        return Err(VmError::KvCapacityExceeded {
                            max: MAX_VM_KV_ENTRIES,
                        });
                    }
                    *delta_kv_keys = next_delta;
                }
                *slot = value;
                return Ok(());
            }
            let prev_nonzero = store.get(key).is_some();
            let next_nonzero = value != 0;
            // L-01: Skip pure no-op zero writes (absent -> 0) so scratchpad never bloats or inflates kv_writes_committed.
            if !prev_nonzero && !next_nonzero {
                return Ok(());
            }
            if prev_nonzero != next_nonzero {
                let next_delta = *delta_kv_keys + if next_nonzero { 1 } else { -1 };
                let projected = (base_kv_len as isize) + next_delta;
                if projected > MAX_VM_KV_ENTRIES as isize {
                    return Err(VmError::KvCapacityExceeded {
                        max: MAX_VM_KV_ENTRIES,
                    });
                }
                *delta_kv_keys = next_delta;
            }
            self.kv_large.insert(key, value);
            Ok(())
        }
    }

    #[inline(always)]
    fn commit_kv_overlay(&self, store: &mut VmKvStore) -> usize {
        if self.kv_large.is_empty() {
            let count = self.kv_small_len;
            for i in 0..count {
                let (k, v) = self.kv_small[i];
                if v == 0 {
                    store.entries.remove(&k);
                } else {
                    store.entries.insert(k, v);
                }
            }
            count
        } else {
            let count = self.kv_large.len();
            for (&k, &v) in &self.kv_large {
                if v == 0 {
                    store.entries.remove(&k);
                } else {
                    store.entries.insert(k, v);
                }
            }
            count
        }
    }

    #[inline(always)]
    pub fn regs(&self) -> &[u128; VM_NUM_REGS] {
        &self.regs
    }

    #[inline(always)]
    pub fn transfers(&self) -> &[VmTransfer] {
        &self.staged_transfers
    }

    #[inline(always)]
    pub fn events(&self) -> &[VmEvent] {
        &self.staged_events
    }

    #[inline(always)]
    pub fn remaining_caps(&self) -> &[u64] {
        &self.cap_remaining[..self.cap_count]
    }
}

/// Lightweight zero-allocation execution summary returned by [`VernamCustomVm::execute_with_scratch`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VmExecutionSummary {
    pub return_value: u128,
    pub gas_used: u64,
    pub kv_writes_committed: usize,
    pub transfers_emitted: usize,
    pub events_emitted: usize,
}

/// Owned execution result returned by [`VernamCustomVm::execute`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VmExecutionResult {
    pub return_value: u128,
    pub regs: [u128; VM_NUM_REGS],
    pub gas_used: u64,
    pub remaining_caps: Vec<u64>,
    pub transfers: Vec<VmTransfer>,
    pub events: Vec<VmEvent>,
}

/// Capability-safe, structurally zero-reentrancy deterministic custom-code micro-VM.
#[derive(Debug, Default, Clone, Copy)]
pub struct VernamCustomVm;

impl VernamCustomVm {
    /// Execute a pre-validated [`VmProgram`] transactionally using a one-shot scratchpad.
    pub fn execute(
        program: &VmProgram,
        ctx: &VmExecutionContext,
        store: &mut VmKvStore,
    ) -> Result<VmExecutionResult, VmError> {
        let mut scratch = VmScratchpad::new();
        let summary = Self::execute_with_scratch(program, ctx, store, &mut scratch)?;
        Ok(VmExecutionResult {
            return_value: summary.return_value,
            regs: scratch.regs,
            gas_used: summary.gas_used,
            remaining_caps: scratch.remaining_caps().to_vec(),
            transfers: scratch.staged_transfers,
            events: scratch.staged_events,
        })
    }

    /// Zero-heap-allocation hot-path execution using a caller-owned [`VmScratchpad`].
    ///
    /// Transactional atomicity: `store` is NOT mutated until `VmOp::Halt` executes cleanly.
    /// Any error leaves `store` bit-for-bit identical to its pre-execution state AND purges
    /// all dirty scratchpad buffers (`MED-05`).
    pub fn execute_with_scratch(
        program: &VmProgram,
        ctx: &VmExecutionContext,
        store: &mut VmKvStore,
        scratch: &mut VmScratchpad,
    ) -> Result<VmExecutionSummary, VmError> {
        let res = Self::execute_with_scratch_inner(program, ctx, store, scratch);
        if res.is_err() {
            scratch.clear_on_abort();
        }
        res
    }

    fn execute_with_scratch_inner(
        program: &VmProgram,
        ctx: &VmExecutionContext,
        store: &mut VmKvStore,
        scratch: &mut VmScratchpad,
    ) -> Result<VmExecutionSummary, VmError> {
        ctx.validate()?;
        scratch.reset(&ctx.capabilities);

        let ops = program.ops();
        let ops_len = ops.len();
        let gas_limit = ctx.gas_limit;
        let args = ctx.args.as_slice();
        let caps = ctx.capabilities.as_slice();
        let base_kv_len = store.len();

        let mut pc: usize = 0;
        let mut gas_used: u64 = 0;
        let mut delta_kv_keys: isize = 0;

        // Keep registers in a stack array for maximum L1/register-file speed.
        let mut regs = [0u128; VM_NUM_REGS];

        while pc < ops_len {
            let op = ops[pc];
            let next_gas = gas_used
                .checked_add(op.gas_cost())
                .ok_or(VmError::GasExhausted {
                    used: u64::MAX,
                    limit: gas_limit,
                })?;
            if next_gas > gas_limit {
                return Err(VmError::GasExhausted {
                    used: next_gas,
                    limit: gas_limit,
                });
            }
            gas_used = next_gas;

            match op {
                VmOp::LoadConst { dst, value } => {
                    regs[usize::from(dst)] = value;
                    pc += 1;
                }
                VmOp::LoadArg { dst, arg_idx } => {
                    let idx = usize::from(arg_idx);
                    if idx >= args.len() {
                        return Err(VmError::InvalidArgIndex {
                            idx: arg_idx,
                            available: args.len(),
                        });
                    }
                    regs[usize::from(dst)] = args[idx];
                    pc += 1;
                }
                VmOp::LoadCapRemaining { dst, cap_idx } => {
                    let idx = usize::from(cap_idx);
                    if idx >= caps.len() {
                        return Err(VmError::InvalidCapabilityIndex {
                            idx: cap_idx,
                            available: caps.len(),
                        });
                    }
                    regs[usize::from(dst)] = u128::from(scratch.cap_remaining[idx]);
                    pc += 1;
                }
                VmOp::LoadSenderId { dst } => {
                    regs[usize::from(dst)] = ctx.sender_id;
                    pc += 1;
                }
                VmOp::LoadTimestamp { dst } => {
                    regs[usize::from(dst)] = u128::from(ctx.timestamp_secs);
                    pc += 1;
                }
                VmOp::LoadHeight { dst } => {
                    regs[usize::from(dst)] = u128::from(ctx.block_height);
                    pc += 1;
                }
                VmOp::Mov { dst, src } => {
                    regs[usize::from(dst)] = regs[usize::from(src)];
                    pc += 1;
                }
                VmOp::Add { dst, a, b } => {
                    regs[usize::from(dst)] = regs[usize::from(a)]
                        .checked_add(regs[usize::from(b)])
                        .ok_or(VmError::ArithmeticOverflow("ADD"))?;
                    pc += 1;
                }
                VmOp::Sub { dst, a, b } => {
                    regs[usize::from(dst)] = regs[usize::from(a)]
                        .checked_sub(regs[usize::from(b)])
                        .ok_or(VmError::ArithmeticUnderflow("SUB"))?;
                    pc += 1;
                }
                VmOp::Mul { dst, a, b } => {
                    regs[usize::from(dst)] = regs[usize::from(a)]
                        .checked_mul(regs[usize::from(b)])
                        .ok_or(VmError::ArithmeticOverflow("MUL"))?;
                    pc += 1;
                }
                VmOp::Div { dst, a, b } => {
                    let rhs = regs[usize::from(b)];
                    if rhs == 0 {
                        return Err(VmError::DivisionByZero);
                    }
                    regs[usize::from(dst)] = regs[usize::from(a)] / rhs;
                    pc += 1;
                }
                VmOp::Mod { dst, a, b } => {
                    let rhs = regs[usize::from(b)];
                    if rhs == 0 {
                        return Err(VmError::DivisionByZero);
                    }
                    regs[usize::from(dst)] = regs[usize::from(a)] % rhs;
                    pc += 1;
                }
                VmOp::FieldAdd { dst, a, b } => {
                    regs[usize::from(dst)] = add_mod(regs[usize::from(a)], regs[usize::from(b)]);
                    pc += 1;
                }
                VmOp::FieldMul { dst, a, b } => {
                    regs[usize::from(dst)] = mul_mod(regs[usize::from(a)], regs[usize::from(b)]);
                    pc += 1;
                }
                VmOp::Sha3Hash2 { dst, a, b } => {
                    let mut h = Sha3_256::new();
                    h.update(VM_SHA3_OP_DOMAIN);
                    h.update(&regs[usize::from(a)].to_le_bytes());
                    h.update(&regs[usize::from(b)].to_le_bytes());
                    let digest = h.finalize();
                    let mut lo = [0u8; 16];
                    lo.copy_from_slice(&digest[0..16]);
                    regs[usize::from(dst)] = u128::from_le_bytes(lo);
                    pc += 1;
                }
                VmOp::CmpEq { dst, a, b } => {
                    regs[usize::from(dst)] = u128::from(regs[usize::from(a)] == regs[usize::from(b)]);
                    pc += 1;
                }
                VmOp::CmpLt { dst, a, b } => {
                    regs[usize::from(dst)] = u128::from(regs[usize::from(a)] < regs[usize::from(b)]);
                    pc += 1;
                }
                VmOp::CmpGe { dst, a, b } => {
                    regs[usize::from(dst)] = u128::from(regs[usize::from(a)] >= regs[usize::from(b)]);
                    pc += 1;
                }
                VmOp::Jump { target } => {
                    pc = target as usize;
                }
                VmOp::JumpIfZero { cond, target } => {
                    if regs[usize::from(cond)] == 0 {
                        pc = target as usize;
                    } else {
                        pc += 1;
                    }
                }
                VmOp::JumpIfNonZero { cond, target } => {
                    if regs[usize::from(cond)] != 0 {
                        pc = target as usize;
                    } else {
                        pc += 1;
                    }
                }
                VmOp::Assert { cond } => {
                    if regs[usize::from(cond)] == 0 {
                        return Err(VmError::AssertionFailed { pc, reg: cond });
                    }
                    pc += 1;
                }
                VmOp::KvGet { dst, key } => {
                    regs[usize::from(dst)] = scratch.kv_overlay_get(store, key);
                    pc += 1;
                }
                VmOp::KvPut { key, src } => {
                    scratch.kv_overlay_put(
                        store,
                        base_kv_len,
                        &mut delta_kv_keys,
                        key,
                        regs[usize::from(src)],
                    )?;
                    pc += 1;
                }
                VmOp::KvGetReg { dst, key_reg } => {
                    let raw = regs[usize::from(key_reg)];
                    let key = u64::try_from(raw)
                        .map_err(|_| VmError::ArithmeticOverflow("KV_GET_REG key"))?;
                    regs[usize::from(dst)] = scratch.kv_overlay_get(store, key);
                    pc += 1;
                }
                VmOp::KvPutReg { key_reg, src } => {
                    let raw = regs[usize::from(key_reg)];
                    let key = u64::try_from(raw)
                        .map_err(|_| VmError::ArithmeticOverflow("KV_PUT_REG key"))?;
                    scratch.kv_overlay_put(
                        store,
                        base_kv_len,
                        &mut delta_kv_keys,
                        key,
                        regs[usize::from(src)],
                    )?;
                    pc += 1;
                }
                VmOp::EmitTransfer {
                    cap_idx,
                    recipient_reg,
                    amount_reg,
                } => {
                    let idx = usize::from(cap_idx);
                    if idx >= caps.len() {
                        return Err(VmError::InvalidCapabilityIndex {
                            idx: cap_idx,
                            available: caps.len(),
                        });
                    }
                    if scratch.staged_transfers.len() >= MAX_VM_TRANSFERS_PER_EXEC {
                        return Err(VmError::TransferLimitExceeded {
                            max: MAX_VM_TRANSFERS_PER_EXEC,
                        });
                    }
                    let raw_amount = regs[usize::from(amount_reg)];
                    let amount = u64::try_from(raw_amount)
                        .map_err(|_| VmError::InvalidTransferAmount { amount: raw_amount })?;
                    if amount == 0 {
                        return Err(VmError::InvalidTransferAmount { amount: 0 });
                    }
                    let recipient = regs[usize::from(recipient_reg)];
                    let cap = &caps[idx];
                    if !cap.allows_recipient(recipient) {
                        return Err(VmError::CapabilityRecipientNotAllowed { cap_idx, recipient });
                    }
                    let remaining = scratch.cap_remaining[idx];
                    if amount > remaining {
                        return Err(VmError::CapabilityCapExceeded {
                            cap_idx,
                            requested: amount,
                            remaining,
                        });
                    }
                    scratch.cap_remaining[idx] = remaining - amount;
                    scratch.staged_transfers.push(VmTransfer {
                        cap_idx,
                        asset_id: cap.asset_id,
                        recipient,
                        amount,
                    });
                    pc += 1;
                }
                VmOp::EmitEvent { topic, value_reg } => {
                    if scratch.staged_events.len() >= MAX_VM_EVENTS_PER_EXEC {
                        return Err(VmError::EventLimitExceeded {
                            max: MAX_VM_EVENTS_PER_EXEC,
                        });
                    }
                    scratch.staged_events.push(VmEvent {
                        topic,
                        value: regs[usize::from(value_reg)],
                    });
                    pc += 1;
                }
                VmOp::Halt => {
                    // Atomic commit of transactional KV overlay on clean Halt.
                    let kv_writes_committed = scratch.commit_kv_overlay(store);
                    scratch.regs = regs;
                    return Ok(VmExecutionSummary {
                        return_value: regs[0],
                        gas_used,
                        kv_writes_committed,
                        transfers_emitted: scratch.staged_transfers.len(),
                        events_emitted: scratch.staged_events.len(),
                    });
                }
            }
        }

        Err(VmError::NoHaltReached)
    }
}

// ============================================================================
// Fast In-Memory `ProgramRegistry` & First-Class `VmSubnetEngine`
// ============================================================================

/// Zero-overhead in-memory program registry for microsecond compile-and-activate deployment.
#[derive(Debug, Clone, Default)]
pub struct ProgramRegistry {
    programs: BTreeMap<[u8; 32], VmProgram>,
}

impl ProgramRegistry {
    pub fn new() -> Self {
        Self {
            programs: BTreeMap::new(),
        }
    }

    /// Single-pass compile, validate, hash `program_id`, and activate in microseconds.
    pub fn deploy_source(&mut self, source: &str) -> Result<[u8; 32], VmError> {
        let program = compile_vernam_script(source)?;
        self.deploy_program(program)
    }

    /// Activate a pre-compiled [`VmProgram`] directly (idempotent if exact same program_id).
    pub fn deploy_program(&mut self, program: VmProgram) -> Result<[u8; 32], VmError> {
        let id = program.program_id();
        self.programs.insert(id, program);
        Ok(id)
    }

    #[inline]
    pub fn get(&self, program_id: &[u8; 32]) -> Option<&VmProgram> {
        self.programs.get(program_id)
    }

    #[inline]
    pub fn contains(&self, program_id: &[u8; 32]) -> bool {
        self.programs.contains_key(program_id)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.programs.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.programs.is_empty()
    }
}

/// Maximum system balance entries permitted in a single [`VmSubnetState`] snapshot.
const MAX_VM_BALANCE_ENTRIES: usize = 65_536;

/// Maximum per-program KV namespaces permitted in a single [`VmSubnetState`] snapshot.
const MAX_VM_PROGRAM_NAMESPACES: usize = 256;

/// Maximum tracked distinct active sender accounts in a single [`VmSubnetState`] (`HIGH-19`).
/// Each active account occupies O(1) constant space (52 bytes) regardless of lifetime tx count!
const MAX_VM_AUTH_ENTRIES: usize = 262_144;

/// Maximum active L2->L1 turnstile withdrawal leaves committed in a [`VmSubnetState`] (`CRIT-4`).
const MAX_VM_WITHDRAWAL_LEAVES: usize = 65_536;

/// Maximum serialized [`VmSubnetState`] byte size (`16 MiB`, decoupled from 1 MiB single-block
/// payload cap so active rollups do not brick at 1 MiB total state, `HIGH-19`).
pub const MAX_VM_STATE_BYTES: usize = 16 * 1024 * 1024;

/// Compact O(1)-space per-account anti-replay state (`HIGH-19`).
///
/// Replaces an unbounded global `BTreeSet<(VernamAddress, u32)>` with a monotonic leaf
/// high-water mark (`leaf_hwm`) plus a 64-bit sliding bitmap window covering
/// `[leaf_hwm .. leaf_hwm + 64)`. Storage is strictly constant per active account across
/// unlimited lifetime transactions.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct AccountAuthState {
    pub nonce: u64,
    pub leaf_hwm: u32,
    pub leaf_window: u64,
}

impl AccountAuthState {
    /// Returns `true` iff `leaf_idx` is already marked spent or below `leaf_hwm`.
    #[inline]
    pub const fn is_leaf_spent(&self, leaf_idx: u32) -> bool {
        if leaf_idx < self.leaf_hwm {
            return true;
        }
        let offset = leaf_idx - self.leaf_hwm;
        if offset >= 64 {
            return false;
        }
        (self.leaf_window & (1u64 << offset)) != 0
    }

    /// Check that `leaf_idx` has never been spent, mark it spent, and compact `leaf_hwm` so
    /// sequential usage consumes zero extra bits (`HIGH-19`).
    pub fn check_and_mark_leaf(&mut self, leaf_idx: u32) -> Result<(), SovereignSubnetError> {
        if leaf_idx < self.leaf_hwm {
            return Err(SovereignSubnetError::ReplayDetected(format!(
                "WOTS+ leaf {leaf_idx} below spent high-water mark {}",
                self.leaf_hwm
            )));
        }
        let offset = leaf_idx - self.leaf_hwm;
        if offset < 64 {
            let bit = 1u64 << offset;
            if (self.leaf_window & bit) != 0 {
                return Err(SovereignSubnetError::ReplayDetected(format!(
                    "WOTS+ leaf {leaf_idx} already spent by sender"
                )));
            }
            self.leaf_window |= bit;
        } else {
            let new_hwm = leaf_idx - 63;
            let shift = new_hwm - self.leaf_hwm;
            self.leaf_window = if shift >= 64 {
                0
            } else {
                self.leaf_window >> shift
            };
            self.leaf_hwm = new_hwm;
            self.leaf_window |= 1u64 << 63;
        }
        while (self.leaf_window & 1) != 0 && self.leaf_hwm < u32::MAX {
            self.leaf_hwm += 1;
            self.leaf_window >>= 1;
        }
        Ok(())
    }
}

/// Isolated, program-inaccessible system state for [`VmSubnetEngine`]
/// (`C-03`, `C-04`, `H-04`, `H-05`, `CRIT-4`, `HIGH-19`, `MED-13`).
///
/// Guarantees:
/// 1. Native and custom token balances live in `balances: BTreeMap<([u8; 32], VernamAddress), u128>`
///    keyed by full 32-byte `asset_id` and full 32-byte [`VernamAddress`] (full 256-bit post-quantum
///    account isolation, 100% unreachable from VM `KvPut`/`KvPutReg` opcodes, `MED-13`).
/// 2. Every deployed program receives its own isolated [`VmKvStore`] under `program_kv[program_id]`,
///    preventing cross-program state corruption and enforcing per-program storage quotas.
/// 3. Compact O(1)-per-account [`AccountAuthState`] tracks per-sender monotonic nonces and
///    spent WOTS+ leaf watermarks/bitmaps without unbounded per-tx state growth (`HIGH-19`).
/// 4. Canonical `withdrawal_leaves` commits L2->L1 turnstile withdrawals directly into
///    `StfOutput::withdrawals_root` under `VRNM-L2-WITHDRAWAL-LEAF-V1` (`CRIT-4`).
/// 5. Consensus block time watermark (`last_block_timestamp_secs`) prevents `LOAD_TIMESTAMP`
///    backdating or forgery.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VmSubnetState {
    balances: BTreeMap<([u8; 32], VernamAddress), u128>,
    program_kv: BTreeMap<[u8; 32], VmKvStore>,
    auth_states: BTreeMap<VernamAddress, AccountAuthState>,
    withdrawal_leaves: BTreeSet<[u8; 32]>,
    last_block_timestamp_secs: u64,
}

impl VmSubnetState {
    pub fn new() -> Self {
        Self::default()
    }

    /// Read balance of `(asset_id, account)` using full 32-byte [`VernamAddress`] (`MED-13`).
    #[inline]
    pub fn balance_of(&self, asset_id: &[u8; 32], account: VernamAddress) -> u128 {
        self.balances
            .get(&(*asset_id, account))
            .copied()
            .unwrap_or(0)
    }

    /// Credit `amount` to `(asset_id, account)` in system balance storage (used for genesis
    /// funding or L1 turnstile deposits, `MED-13`).
    pub fn credit_balance(
        &mut self,
        asset_id: [u8; 32],
        account: VernamAddress,
        amount: u128,
    ) -> Result<(), VmError> {
        if amount == 0 {
            return Ok(());
        }
        let key = (asset_id, account);
        let cur = self.balances.get(&key).copied().unwrap_or(0);
        if cur == 0 && self.balances.len() >= MAX_VM_BALANCE_ENTRIES {
            return Err(VmError::KvCapacityExceeded {
                max: MAX_VM_BALANCE_ENTRIES,
            });
        }
        let next = cur
            .checked_add(amount)
            .ok_or(VmError::ArithmeticOverflow("vm_balance_credit"))?;
        self.balances.insert(key, next);
        Ok(())
    }

    /// Inspect a program's isolated [`VmKvStore`].
    #[inline]
    pub fn program_kv(&self, program_id: &[u8; 32]) -> Option<&VmKvStore> {
        self.program_kv.get(program_id)
    }

    /// Mutably access a program's isolated [`VmKvStore`] (e.g., for genesis seeding).
    pub fn program_kv_mut(&mut self, program_id: [u8; 32]) -> Result<&mut VmKvStore, VmError> {
        if !self.program_kv.contains_key(&program_id)
            && self.program_kv.len() >= MAX_VM_PROGRAM_NAMESPACES
        {
            return Err(VmError::KvCapacityExceeded {
                max: MAX_VM_PROGRAM_NAMESPACES,
            });
        }
        Ok(self.program_kv.entry(program_id).or_default())
    }

    /// Query next expected anti-replay nonce for `sender`.
    #[inline]
    pub fn nonce_of(&self, sender: VernamAddress) -> u64 {
        self.auth_states.get(&sender).map_or(0, |a| a.nonce)
    }

    /// Query compact [`AccountAuthState`] for `sender` (`HIGH-19`).
    #[inline]
    pub fn auth_state_of(&self, sender: VernamAddress) -> AccountAuthState {
        self.auth_states.get(&sender).copied().unwrap_or_default()
    }

    /// Query last consensus block timestamp observed by this subnet state.
    #[inline]
    pub const fn last_block_timestamp_secs(&self) -> u64 {
        self.last_block_timestamp_secs
    }

    /// Compute the canonical L2 withdrawals Merkle root (`VRNM-L2-WITHDRAWAL-LEAF-V1` /
    /// `VRNM-L2-MERKLE-NODE-V1`) over all committed withdrawal leaves (`CRIT-4`).
    pub fn compute_withdrawals_root(&self) -> Result<[u8; 32], SovereignSubnetError> {
        let leaves: Vec<[u8; 32]> = self.withdrawal_leaves.iter().copied().collect();
        compute_withdrawals_merkle_root(&leaves)
    }

    /// Build the canonical `(withdrawals_root, ExitMerkleProof)` for a committed withdrawal `leaf`
    /// so honest users can prove exits against [`crate::sovereign_subnet::SubnetTurnstileVault`]
    /// or its emergency escape hatch (`CRIT-4`).
    pub fn build_withdrawal_proof(
        &self,
        leaf: [u8; 32],
    ) -> Result<([u8; 32], ExitMerkleProof), SovereignSubnetError> {
        let leaves: Vec<[u8; 32]> = self.withdrawal_leaves.iter().copied().collect();
        let idx = leaves.binary_search(&leaf).map_err(|_| {
            SovereignSubnetError::InvalidAnchor("withdrawal leaf not present in VmSubnetState".into())
        })?;
        build_exit_merkle_proof(&leaves, idx)
    }

    /// Canonical bounded binary encoding with deterministic ascending BTree ordering.
    pub fn to_canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            64 + self.balances.len() * 80
                + self.auth_states.len() * 52
                + self.withdrawal_leaves.len() * 32,
        );
        out.extend_from_slice(&VM_SUBNET_STATE_MAGIC);
        out.extend_from_slice(&self.last_block_timestamp_secs.to_le_bytes());

        out.extend_from_slice(&(self.balances.len() as u32).to_le_bytes());
        for (&(asset_id, acct), &bal) in &self.balances {
            out.extend_from_slice(&asset_id);
            out.extend_from_slice(acct.as_bytes());
            out.extend_from_slice(&bal.to_le_bytes());
        }

        out.extend_from_slice(&(self.program_kv.len() as u32).to_le_bytes());
        for (prog_id, kv) in &self.program_kv {
            out.extend_from_slice(prog_id);
            let kv_bytes = kv.to_canonical_bytes();
            out.extend_from_slice(&(kv_bytes.len() as u32).to_le_bytes());
            out.extend_from_slice(&kv_bytes);
        }

        out.extend_from_slice(&(self.auth_states.len() as u32).to_le_bytes());
        for (addr, auth) in &self.auth_states {
            out.extend_from_slice(addr.as_bytes());
            out.extend_from_slice(&auth.nonce.to_le_bytes());
            out.extend_from_slice(&auth.leaf_hwm.to_le_bytes());
            out.extend_from_slice(&auth.leaf_window.to_le_bytes());
        }

        out.extend_from_slice(&(self.withdrawal_leaves.len() as u32).to_le_bytes());
        for leaf in &self.withdrawal_leaves {
            out.extend_from_slice(leaf);
        }
        out
    }

    /// Decode a canonical binary [`VmSubnetState`] with strict ascending-key checks and zero
    /// trailing bytes. An empty slice decodes to an empty genesis state.
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Self, VmError> {
        if bytes.is_empty() {
            return Ok(Self::new());
        }
        if bytes.len() > MAX_VM_STATE_BYTES {
            return Err(VmError::InvalidEncoding(
                "VmSubnetState exceeds MAX_VM_STATE_BYTES".into(),
            ));
        }
        let mut cursor = SliceCursor::new(bytes);
        let magic = cursor.read_bytes(4)?;
        if magic != VM_SUBNET_STATE_MAGIC {
            return Err(VmError::InvalidEncoding(
                "bad VmSubnetState magic".into(),
            ));
        }
        let last_block_timestamp_secs = cursor.read_u64()?;

        let bal_count = cursor.read_u32()? as usize;
        if bal_count > MAX_VM_BALANCE_ENTRIES {
            return Err(VmError::KvCapacityExceeded {
                max: MAX_VM_BALANCE_ENTRIES,
            });
        }
        let mut balances = BTreeMap::new();
        let mut prev_bal_key: Option<([u8; 32], VernamAddress)> = None;
        for _ in 0..bal_count {
            let asset_id = cursor.read_array_32()?;
            let acct = VernamAddress::from_bytes(cursor.read_array_32()?);
            let bal = cursor.read_u128()?;
            if bal == 0 {
                return Err(VmError::InvalidEncoding(
                    "VmSubnetState balance entries must be non-zero".into(),
                ));
            }
            let key = (asset_id, acct);
            if let Some(prev) = prev_bal_key
                && key <= prev
            {
                return Err(VmError::InvalidEncoding(
                    "VmSubnetState balance keys must be strictly ascending".into(),
                ));
            }
            prev_bal_key = Some(key);
            balances.insert(key, bal);
        }

        let ns_count = cursor.read_u32()? as usize;
        if ns_count > MAX_VM_PROGRAM_NAMESPACES {
            return Err(VmError::KvCapacityExceeded {
                max: MAX_VM_PROGRAM_NAMESPACES,
            });
        }
        let mut program_kv = BTreeMap::new();
        let mut prev_prog: Option<[u8; 32]> = None;
        for _ in 0..ns_count {
            let prog_id = cursor.read_array_32()?;
            if let Some(prev) = prev_prog
                && prog_id <= prev
            {
                return Err(VmError::InvalidEncoding(
                    "VmSubnetState program_kv keys must be strictly ascending".into(),
                ));
            }
            prev_prog = Some(prog_id);
            let kv_len = cursor.read_u32()? as usize;
            if kv_len > MAX_STF_PAYLOAD_BYTES as usize {
                return Err(VmError::InvalidEncoding(
                    "VmSubnetState program_kv blob exceeds limit".into(),
                ));
            }
            let kv_bytes = cursor.read_bytes(kv_len)?;
            let kv = VmKvStore::from_canonical_bytes(kv_bytes)?;
            program_kv.insert(prog_id, kv);
        }

        let auth_count = cursor.read_u32()? as usize;
        if auth_count > MAX_VM_AUTH_ENTRIES {
            return Err(VmError::KvCapacityExceeded {
                max: MAX_VM_AUTH_ENTRIES,
            });
        }
        let mut auth_states = BTreeMap::new();
        let mut prev_addr: Option<VernamAddress> = None;
        for _ in 0..auth_count {
            let addr = VernamAddress::from_bytes(cursor.read_array_32()?);
            let nonce = cursor.read_u64()?;
            let leaf_hwm = cursor.read_u32()?;
            let leaf_window = cursor.read_u64()?;
            if (leaf_window & 1) != 0 && leaf_hwm < u32::MAX {
                return Err(VmError::InvalidEncoding(
                    "VmSubnetState AccountAuthState leaf_window bit 0 must be compacted into leaf_hwm".into(),
                ));
            }
            if let Some(prev) = prev_addr
                && addr <= prev
            {
                return Err(VmError::InvalidEncoding(
                    "VmSubnetState auth_states keys must be strictly ascending".into(),
                ));
            }
            prev_addr = Some(addr);
            auth_states.insert(
                addr,
                AccountAuthState {
                    nonce,
                    leaf_hwm,
                    leaf_window,
                },
            );
        }

        let w_count = cursor.read_u32()? as usize;
        if w_count > MAX_VM_WITHDRAWAL_LEAVES {
            return Err(VmError::KvCapacityExceeded {
                max: MAX_VM_WITHDRAWAL_LEAVES,
            });
        }
        let mut withdrawal_leaves = BTreeSet::new();
        let mut prev_leaf: Option<[u8; 32]> = None;
        for _ in 0..w_count {
            let leaf = cursor.read_array_32()?;
            if let Some(prev) = prev_leaf
                && leaf <= prev
            {
                return Err(VmError::InvalidEncoding(
                    "VmSubnetState withdrawal_leaves must be strictly ascending".into(),
                ));
            }
            prev_leaf = Some(leaf);
            withdrawal_leaves.insert(leaf);
        }

        cursor.finish()?;
        Ok(Self {
            balances,
            program_kv,
            auth_states,
            withdrawal_leaves,
            last_block_timestamp_secs,
        })
    }
}

/// Derive the canonical 128-bit VM register identifier for a full 32-byte [`VernamAddress`].
///
/// NOTE (`MED-13`): This 128-bit tag is ONLY used inside 128-bit VM registers (`LOAD_SENDER`,
/// `EMIT_TRANSFER`). All system balances in [`VmSubnetState`] are strictly keyed by full 32-byte
/// [`VernamAddress`], resolved via the WOTS+-signed `recipient_addresses` directory.
#[inline]
pub fn vm_account_id_from_address(addr: VernamAddress) -> u128 {
    let b = addr.as_bytes();
    u128::from_le_bytes([
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13],
        b[14], b[15],
    ])
}

/// Derive the canonical 128-bit `sender_id` register value bound to an [`OtsPublicKey`]'s
/// [`VernamAddress`] (`MED-07`).
pub fn vm_sender_id_from_pubkey(pubkey: &OtsPublicKey) -> u128 {
    vm_account_id_from_address(pubkey.address())
}

/// Derive the deterministic, sender-bound L2->L1 exit nullifier (`H-08`).
///
/// Binding `(subnet_id, sender_addr, sender_nonce)` under domain-separated SHA3-256 makes
/// cross-user nullifier collisions and 1-vern front-run nullifier burning cryptographically
/// impossible because each sender's `nonce` is strictly monotonic and `sender_addr` is WOTS+-authenticated.
pub fn derive_vm_exit_nullifier(
    subnet_id: SubnetId,
    sender_addr: VernamAddress,
    sender_nonce: u64,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(VM_EXIT_NULLIFIER_DOMAIN);
    h.update(subnet_id.as_bytes());
    h.update(sender_addr.as_bytes());
    h.update(&sender_nonce.to_le_bytes());
    h.finalize()
}

/// Authenticated L2-to-L1 turnstile withdrawal request bundled inside [`VmBlockPayload`]
/// (`CRIT-4`, `H-08`). Debits the sender's isolated balance and appends the canonical
/// `VRNM-L2-WITHDRAWAL-LEAF-V1` commitment into `VmSubnetState::withdrawal_leaves`.
///
/// `nullifier` MUST equal [`derive_vm_exit_nullifier(subnet_id, sender_addr, block_payload.nonce)`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VmExitRequest {
    pub asset_id: [u8; 32],
    pub recipient: VernamAddress,
    pub amount: u64,
    pub nullifier: [u8; 32],
}

impl VmExitRequest {
    /// Construct a [`VmExitRequest`] with its canonical deterministic nullifier (`H-08`).
    pub fn new(
        subnet_id: SubnetId,
        sender_addr: VernamAddress,
        sender_nonce: u64,
        asset_id: [u8; 32],
        recipient: VernamAddress,
        amount: u64,
    ) -> Self {
        Self {
            asset_id,
            recipient,
            amount,
            nullifier: derive_vm_exit_nullifier(subnet_id, sender_addr, sender_nonce),
        }
    }
}

/// Canonical WOTS+-authenticated block payload handed to [`VmSubnetEngine`] inside
/// `StfInput::payload` (`C-04`, `MED-07`, `MED-13`, `CRIT-4`).
///
/// Cryptographically binds `chain_id`, `subnet_id`, `nonce`, `program_id`, `sender_id`,
/// `gas_limit`, `args`, `capabilities`, `recipient_addresses`, optional `exit_request`,
/// and `sender_pubkey` so payloads can never be replayed across blocks, chains, or subnets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VmBlockPayload {
    pub chain_id: u64,
    pub subnet_id: SubnetId,
    pub nonce: u64,
    pub program_id: [u8; 32],
    pub sender_id: u128,
    pub gas_limit: u64,
    pub args: Vec<u128>,
    pub capabilities: Vec<VmAssetCapability>,
    /// Full 32-byte recipient [`VernamAddress`] directory used to resolve 128-bit VM transfer
    /// recipient IDs with full 256-bit post-quantum isolation (`MED-13`).
    pub recipient_addresses: Vec<VernamAddress>,
    /// Optional L2->L1 turnstile withdrawal committed into `StfOutput::withdrawals_root` (`CRIT-4`).
    pub exit_request: Option<VmExitRequest>,
    pub sender_pubkey: OtsPublicKey,
    pub sender_sig: OtsSignature,
}

impl VmBlockPayload {
    /// Canonical unsigned payload body bytes used for WOTS+ authentication and serialization.
    #[allow(clippy::too_many_arguments)]
    fn write_unsigned_body(
        chain_id: u64,
        subnet_id: SubnetId,
        nonce: u64,
        program_id: &[u8; 32],
        sender_id: u128,
        gas_limit: u64,
        args: &[u128],
        capabilities: &[VmAssetCapability],
        recipient_addresses: &[VernamAddress],
        exit_request: Option<&VmExitRequest>,
        sender_pubkey: &OtsPublicKey,
        out: &mut Vec<u8>,
    ) -> Result<(), VmError> {
        if args.len() > MAX_VM_ARGS {
            return Err(VmError::InvalidArgIndex {
                idx: args.len().min(u8::MAX as usize) as u8,
                available: MAX_VM_ARGS,
            });
        }
        if capabilities.len() > MAX_VM_CAPABILITIES {
            return Err(VmError::InvalidCapabilityIndex {
                idx: capabilities.len().min(u8::MAX as usize) as u8,
                available: MAX_VM_CAPABILITIES,
            });
        }
        if recipient_addresses.len() > MAX_VM_ALLOWED_RECIPIENTS {
            return Err(VmError::InvalidCapabilityConfig(
                "recipient_addresses exceeds MAX_VM_ALLOWED_RECIPIENTS",
            ));
        }
        out.extend_from_slice(&chain_id.to_le_bytes());
        out.extend_from_slice(subnet_id.as_bytes());
        out.extend_from_slice(&nonce.to_le_bytes());
        out.extend_from_slice(program_id);
        out.extend_from_slice(&sender_id.to_le_bytes());
        out.extend_from_slice(&gas_limit.to_le_bytes());
        out.push(args.len() as u8);
        for &arg in args {
            out.extend_from_slice(&arg.to_le_bytes());
        }
        out.push(capabilities.len() as u8);
        for cap in capabilities {
            cap.validate()?;
            out.extend_from_slice(&cap.asset_id);
            out.extend_from_slice(&cap.max_amount.to_le_bytes());
            out.push(u8::from(cap.allow_any_recipient));
            out.push(cap.allowed_recipients.len() as u8);
            for &r in &cap.allowed_recipients {
                out.extend_from_slice(&r.to_le_bytes());
            }
        }
        out.push(recipient_addresses.len() as u8);
        for recip in recipient_addresses {
            out.extend_from_slice(recip.as_bytes());
        }
        match exit_request {
            None => out.push(0),
            Some(ex) => {
                out.push(1);
                out.extend_from_slice(&ex.asset_id);
                out.extend_from_slice(ex.recipient.as_bytes());
                out.extend_from_slice(&ex.amount.to_le_bytes());
                out.extend_from_slice(&ex.nullifier);
            }
        }
        out.extend_from_slice(&sender_pubkey.to_bytes());
        Ok(())
    }

    /// Compute the canonical signing digest binding chain_id, subnet_id, nonce, sender, program,
    /// args, capabilities, recipient_addresses, and optional exit_request (`C-04`, `MED-13`, `CRIT-4`).
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_signing_digest(
        chain_id: u64,
        subnet_id: SubnetId,
        nonce: u64,
        program_id: &[u8; 32],
        sender_id: u128,
        gas_limit: u64,
        args: &[u128],
        capabilities: &[VmAssetCapability],
        recipient_addresses: &[VernamAddress],
        exit_request: Option<&VmExitRequest>,
        sender_pubkey: &OtsPublicKey,
    ) -> Result<[u8; 32], VmError> {
        let mut body = Vec::with_capacity(
            256 + args.len() * 16
                + capabilities.len() * 48
                + recipient_addresses.len() * 32
                + 104,
        );
        body.extend_from_slice(VM_PAYLOAD_SIGN_DOMAIN);
        Self::write_unsigned_body(
            chain_id,
            subnet_id,
            nonce,
            program_id,
            sender_id,
            gas_limit,
            args,
            capabilities,
            recipient_addresses,
            exit_request,
            sender_pubkey,
            &mut body,
        )?;
        Ok(hash_domain(VM_PAYLOAD_SIGN_DOMAIN, &body))
    }

    /// Production constructor signing a [`VmBlockPayload`] with a durably WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`C-04`, `MED-03`, `MED-07`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        sender_tree: &OtsMerkleTree,
        sender_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        subnet_id: SubnetId,
        nonce: u64,
        program_id: [u8; 32],
        gas_limit: u64,
        args: Vec<u128>,
        capabilities: Vec<VmAssetCapability>,
    ) -> Result<Self, VmError> {
        Self::sign_with_verified_leaf_and_options(
            sender_tree,
            sender_seed,
            leaf,
            chain_id,
            subnet_id,
            nonce,
            program_id,
            gas_limit,
            args,
            capabilities,
            Vec::new(),
            None,
        )
    }

    /// Production constructor signing a [`VmBlockPayload`] with explicit full 32-byte
    /// `recipient_addresses` and optional [`VmExitRequest`] (`MED-13`, `CRIT-4`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf_and_options(
        sender_tree: &OtsMerkleTree,
        sender_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        subnet_id: SubnetId,
        nonce: u64,
        program_id: [u8; 32],
        gas_limit: u64,
        args: Vec<u128>,
        capabilities: Vec<VmAssetCapability>,
        recipient_addresses: Vec<VernamAddress>,
        exit_request: Option<VmExitRequest>,
    ) -> Result<Self, VmError> {
        let sender_pubkey = sender_tree.public_key();
        let sender_id = vm_sender_id_from_pubkey(&sender_pubkey);
        let digest = Self::canonical_signing_digest(
            chain_id,
            subnet_id,
            nonce,
            &program_id,
            sender_id,
            gas_limit,
            &args,
            &capabilities,
            &recipient_addresses,
            exit_request.as_ref(),
            &sender_pubkey,
        )?;
        let sender_sig = sender_tree.sign_with_verified_leaf(
            sender_seed,
            leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            subnet_id,
            nonce,
            program_id,
            sender_id,
            gas_limit,
            args,
            capabilities,
            recipient_addresses,
            exit_request,
            sender_pubkey,
            sender_sig,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        sender_tree: &OtsMerkleTree,
        sender_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        subnet_id: SubnetId,
        nonce: u64,
        program_id: [u8; 32],
        gas_limit: u64,
        args: Vec<u128>,
        capabilities: Vec<VmAssetCapability>,
    ) -> Result<Self, VmError> {
        Self::sign_with_options(
            sender_tree,
            sender_seed,
            leaf_index,
            chain_id,
            subnet_id,
            nonce,
            program_id,
            gas_limit,
            args,
            capabilities,
            Vec::new(),
            None,
        )
    }

    /// Test/bench-sim raw leaf signing constructor with explicit full 32-byte `recipient_addresses`
    /// and optional [`VmExitRequest`] (`MED-13`, `CRIT-4`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_options(
        sender_tree: &OtsMerkleTree,
        sender_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        subnet_id: SubnetId,
        nonce: u64,
        program_id: [u8; 32],
        gas_limit: u64,
        args: Vec<u128>,
        capabilities: Vec<VmAssetCapability>,
        recipient_addresses: Vec<VernamAddress>,
        exit_request: Option<VmExitRequest>,
    ) -> Result<Self, VmError> {
        let sender_pubkey = sender_tree.public_key();
        let sender_id = vm_sender_id_from_pubkey(&sender_pubkey);
        let digest = Self::canonical_signing_digest(
            chain_id,
            subnet_id,
            nonce,
            &program_id,
            sender_id,
            gas_limit,
            &args,
            &capabilities,
            &recipient_addresses,
            exit_request.as_ref(),
            &sender_pubkey,
        )?;
        let sender_sig = sender_tree.sign_leaf_raw(
            sender_seed,
            leaf_index,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            subnet_id,
            nonce,
            program_id,
            sender_id,
            gas_limit,
            args,
            capabilities,
            recipient_addresses,
            exit_request,
            sender_pubkey,
            sender_sig,
        })
    }

    /// Verify verifier-pinned `(expected_chain_id, expected_subnet_id)`, sender identity binding,
    /// and WOTS+ signature on this block payload (`C-04`).
    pub fn verify_auth(
        &self,
        expected_chain_id: u64,
        expected_subnet_id: SubnetId,
    ) -> Result<[u8; 32], VmError> {
        if self.chain_id != expected_chain_id {
            return Err(VmError::CapTreeError(format!(
                "VmBlockPayload chain_id mismatch: expected {expected_chain_id}, got {}",
                self.chain_id
            )));
        }
        if !self.subnet_id.ct_eq(&expected_subnet_id) {
            return Err(VmError::CapTreeError(
                "VmBlockPayload subnet_id mismatch".into(),
            ));
        }
        let expected_sender_id = vm_sender_id_from_pubkey(&self.sender_pubkey);
        if self.sender_id != expected_sender_id {
            return Err(VmError::CapTreeError(
                "VmBlockPayload sender_id does not match sender_pubkey address".into(),
            ));
        }
        let digest = Self::canonical_signing_digest(
            expected_chain_id,
            expected_subnet_id,
            self.nonce,
            &self.program_id,
            self.sender_id,
            self.gas_limit,
            &self.args,
            &self.capabilities,
            &self.recipient_addresses,
            self.exit_request.as_ref(),
            &self.sender_pubkey,
        )?;
        verify_ots_signature(
            &self.sender_pubkey,
            TxDomain::Express,
            expected_chain_id,
            &digest,
            &self.sender_sig,
        )?;
        Ok(digest)
    }

    /// Canonical bounded binary encoding for L1 payload hashing and rollup re-execution.
    pub fn to_canonical_bytes(&self) -> Result<Vec<u8>, VmError> {
        let sig_bytes = self.sender_sig.to_bytes();
        let sig_len = u32::try_from(sig_bytes.len())
            .map_err(|_| VmError::InvalidEncoding("signature exceeds u32 length".into()))?;
        let mut out = Vec::with_capacity(
            256 + self.args.len() * 16
                + self.capabilities.len() * 48
                + self.recipient_addresses.len() * 32
                + sig_bytes.len()
                + 104,
        );
        out.extend_from_slice(&VM_PAYLOAD_MAGIC);
        Self::write_unsigned_body(
            self.chain_id,
            self.subnet_id,
            self.nonce,
            &self.program_id,
            self.sender_id,
            self.gas_limit,
            &self.args,
            &self.capabilities,
            &self.recipient_addresses,
            self.exit_request.as_ref(),
            &self.sender_pubkey,
            &mut out,
        )?;
        out.extend_from_slice(&sig_len.to_le_bytes());
        out.extend_from_slice(&sig_bytes);
        Ok(out)
    }

    /// Strictly bounded canonical decoder with zero trailing bytes.
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Self, VmError> {
        let mut cursor = SliceCursor::new(bytes);
        let magic = cursor.read_bytes(4)?;
        if magic != VM_PAYLOAD_MAGIC {
            return Err(VmError::InvalidEncoding("bad VmBlockPayload magic".into()));
        }
        let chain_id = cursor.read_u64()?;
        let subnet_id = SubnetId::from_bytes(cursor.read_array_32()?);
        let nonce = cursor.read_u64()?;
        let program_id = cursor.read_array_32()?;
        let sender_id = cursor.read_u128()?;
        let gas_limit = cursor.read_u64()?;
        let arg_count = usize::from(cursor.read_u8()?);
        if arg_count > MAX_VM_ARGS {
            return Err(VmError::InvalidArgIndex {
                idx: arg_count as u8,
                available: MAX_VM_ARGS,
            });
        }
        let mut args = Vec::with_capacity(arg_count);
        for _ in 0..arg_count {
            args.push(cursor.read_u128()?);
        }
        let cap_count = usize::from(cursor.read_u8()?);
        if cap_count > MAX_VM_CAPABILITIES {
            return Err(VmError::InvalidCapabilityIndex {
                idx: cap_count as u8,
                available: MAX_VM_CAPABILITIES,
            });
        }
        let mut capabilities = Vec::with_capacity(cap_count);
        for _ in 0..cap_count {
            let asset_id = cursor.read_array_32()?;
            let max_amount = cursor.read_u64()?;
            let allow_any_byte = cursor.read_u8()?;
            let allow_any_recipient = match allow_any_byte {
                0 => false,
                1 => true,
                other => {
                    return Err(VmError::InvalidEncoding(format!(
                        "invalid bool byte {other} in VmAssetCapability"
                    )));
                }
            };
            let rec_count = usize::from(cursor.read_u8()?);
            if rec_count > MAX_VM_ALLOWED_RECIPIENTS {
                return Err(VmError::InvalidCapabilityConfig(
                    "decoded allowed_recipients exceeds MAX_VM_ALLOWED_RECIPIENTS",
                ));
            }
            let mut allowed_recipients = Vec::with_capacity(rec_count);
            for _ in 0..rec_count {
                allowed_recipients.push(cursor.read_u128()?);
            }
            capabilities.push(VmAssetCapability {
                asset_id,
                max_amount,
                allowed_recipients,
                allow_any_recipient,
            });
        }
        let recip_addr_count = usize::from(cursor.read_u8()?);
        if recip_addr_count > MAX_VM_ALLOWED_RECIPIENTS {
            return Err(VmError::InvalidCapabilityConfig(
                "decoded recipient_addresses exceeds MAX_VM_ALLOWED_RECIPIENTS",
            ));
        }
        let mut recipient_addresses = Vec::with_capacity(recip_addr_count);
        for _ in 0..recip_addr_count {
            recipient_addresses.push(VernamAddress::from_bytes(cursor.read_array_32()?));
        }
        let has_exit = cursor.read_u8()?;
        let exit_request = match has_exit {
            0 => None,
            1 => {
                let asset_id = cursor.read_array_32()?;
                let recipient = VernamAddress::from_bytes(cursor.read_array_32()?);
                let amount = cursor.read_u64()?;
                let nullifier = cursor.read_array_32()?;
                Some(VmExitRequest {
                    asset_id,
                    recipient,
                    amount,
                    nullifier,
                })
            }
            other => {
                return Err(VmError::InvalidEncoding(format!(
                    "invalid exit_request presence tag {other}"
                )));
            }
        };
        let pk_bytes = cursor.read_bytes(OTS_PUBKEY_BYTES)?;
        let sender_pubkey = OtsPublicKey::from_bytes(pk_bytes)
            .map_err(|e| VmError::InvalidEncoding(e.to_string()))?;
        let sig_len = cursor.read_u32()? as usize;
        if sig_len > MAX_STF_PAYLOAD_BYTES as usize {
            return Err(VmError::InvalidEncoding(
                "VmBlockPayload signature length exceeds limit".into(),
            ));
        }
        let sig_bytes = cursor.read_bytes(sig_len)?;
        let sender_sig = OtsSignature::from_bytes(sig_bytes)
            .map_err(|e| VmError::InvalidEncoding(e.to_string()))?;
        cursor.finish()?;
        Ok(Self {
            chain_id,
            subnet_id,
            nonce,
            program_id,
            sender_id,
            gas_limit,
            args,
            capabilities,
            recipient_addresses,
            exit_request,
            sender_pubkey,
            sender_sig,
        })
    }
}

/// First-class [`CustomStateMachine`] adapter that plugs any compiled [`VmProgram`] directly
/// into [`crate::sovereign_subnet::OptimisticSubnetRollup`] with genesis-frozen registry
/// determinism, verifier-pinned `expected_chain_id`, `subnet_id`-bound WOTS+ auth, monotonic
/// nonces + spent-leaf replay protection, isolated system balances & per-program KV namespaces,
/// consensus block timestamps, and 1-of-N `OptimisticStfFraudProof` verification (`C-03`, `C-04`,
/// `H-04`, `H-05`).
#[derive(Debug, Clone)]
pub struct VmSubnetEngine {
    adapter_id: String,
    expected_chain_id: u64,
    registry: ProgramRegistry,
    frozen: bool,
    max_payload_bytes: usize,
    max_state_bytes: usize,
    max_gas_limit: u64,
    min_sender_balance: Option<([u8; 32], u128)>,
}

impl VmSubnetEngine {
    /// Create a new VM subnet engine pinned to `chain_id = 1` by default (override via
    /// [`Self::new_for_chain`] or [`Self::with_chain_id`]).
    pub fn new(
        adapter_id: impl Into<String>,
        max_gas_limit: u64,
    ) -> Result<Self, SovereignSubnetError> {
        Self::new_for_chain(adapter_id, 1, max_gas_limit)
    }

    /// Create a new VM subnet engine pinned to an explicit non-zero `expected_chain_id` (`C-04`).
    pub fn new_for_chain(
        adapter_id: impl Into<String>,
        expected_chain_id: u64,
        max_gas_limit: u64,
    ) -> Result<Self, SovereignSubnetError> {
        let adapter_id = adapter_id.into();
        if !is_safe_ascii_name(&adapter_id, 1, MAX_ADAPTER_ID_LEN) {
            return Err(SovereignSubnetError::InvalidManifest(
                "VmSubnetEngine adapter_id invalid".into(),
            ));
        }
        if expected_chain_id == 0 {
            return Err(SovereignSubnetError::InvalidManifest(
                "VmSubnetEngine expected_chain_id must be > 0".into(),
            ));
        }
        if max_gas_limit == 0 || max_gas_limit > MAX_VM_GAS_LIMIT {
            return Err(SovereignSubnetError::InvalidManifest(format!(
                "VmSubnetEngine max_gas_limit must be in 1..={MAX_VM_GAS_LIMIT}"
            )));
        }
        Ok(Self {
            adapter_id,
            expected_chain_id,
            registry: ProgramRegistry::new(),
            frozen: false,
            max_payload_bytes: MAX_STF_PAYLOAD_BYTES as usize,
            max_state_bytes: MAX_VM_STATE_BYTES,
            max_gas_limit,
            min_sender_balance: None,
        })
    }

    /// Require senders to hold at least `min_balance` of `asset_id` before allocating a new
    /// [`AccountAuthState`] slot (prevents unfunded throwaway-account spam, `HIGH-19`).
    pub fn with_min_sender_balance(mut self, asset_id: [u8; 32], min_balance: u128) -> Self {
        self.min_sender_balance = Some((asset_id, min_balance));
        self
    }

    /// Query the verifier-pinned `expected_chain_id` (`C-04`).
    #[inline]
    pub const fn expected_chain_id(&self) -> u64 {
        self.expected_chain_id
    }

    /// Freeze the `ProgramRegistry` at genesis so sequencers and fraud-proof challengers are
    /// guaranteed to execute against the exact same immutable program set (`MED-07`).
    pub fn freeze_registry(&mut self) {
        self.frozen = true;
    }

    #[inline]
    pub const fn is_registry_frozen(&self) -> bool {
        self.frozen
    }

    /// Compile, validate, hash `program_id`, and activate a custom script in microseconds
    /// with zero disk or subprocess overhead (only allowed before [`Self::freeze_registry`]).
    pub fn deploy_program_fast(&mut self, source: &str) -> Result<[u8; 32], VmError> {
        if self.frozen {
            return Err(VmError::RegistryFrozen);
        }
        self.registry.deploy_source(source)
    }

    /// Deploy a pre-compiled [`VmProgram`] directly (only allowed before [`Self::freeze_registry`]).
    pub fn deploy_compiled_program(&mut self, program: VmProgram) -> Result<[u8; 32], VmError> {
        if self.frozen {
            return Err(VmError::RegistryFrozen);
        }
        self.registry.deploy_program(program)
    }

    #[inline]
    pub fn registry(&self) -> &ProgramRegistry {
        &self.registry
    }

    /// Compute the deterministic receipts commitment over a VM execution result.
    pub fn compute_receipts_root(program_id: &[u8; 32], result: &VmExecutionResult) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(VM_RECEIPTS_DOMAIN);
        h.update(program_id);
        h.update(&result.return_value.to_le_bytes());
        h.update(&result.gas_used.to_le_bytes());
        h.update(&(result.transfers.len() as u32).to_le_bytes());
        for t in &result.transfers {
            h.update(&[t.cap_idx]);
            h.update(&t.asset_id);
            h.update(&t.recipient.to_le_bytes());
            h.update(&t.amount.to_le_bytes());
        }
        h.update(&(result.events.len() as u32).to_le_bytes());
        for ev in &result.events {
            h.update(&ev.topic.to_le_bytes());
            h.update(&ev.value.to_le_bytes());
        }
        h.finalize()
    }
}

impl CustomStateMachine for VmSubnetEngine {
    fn adapter_id(&self) -> &str {
        &self.adapter_id
    }

    fn deterministic_hash(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(VM_ENGINE_HASH_DOMAIN);
        h.update(&(self.adapter_id.len() as u32).to_le_bytes());
        h.update(self.adapter_id.as_bytes());
        h.update(&self.expected_chain_id.to_le_bytes());
        h.update(&self.max_gas_limit.to_le_bytes());
        h.update(&[u8::from(self.frozen)]);
        match self.min_sender_balance {
            None => h.update(&[0u8]),
            Some((asset, min_bal)) => {
                h.update(&[1u8]);
                h.update(&asset);
                h.update(&min_bal.to_le_bytes());
            }
        }
        h.update(&(self.registry.programs.len() as u32).to_le_bytes());
        for id in self.registry.programs.keys() {
            h.update(id);
        }
        h.finalize()
    }

    fn execute_step(&self, input: &StfInput) -> Result<StfOutput, SovereignSubnetError> {
        if !self.frozen {
            return Err(SovereignSubnetError::StfExecutionFailed(
                "VmSubnetEngine registry must be frozen via freeze_registry() before rollup execution".into(),
            ));
        }
        if input.payload.len() > self.max_payload_bytes {
            return Err(SovereignSubnetError::StfPayloadTooLarge {
                actual: input.payload.len(),
                max: self.max_payload_bytes,
            });
        }
        if input.prev_state.len() > self.max_state_bytes {
            return Err(SovereignSubnetError::StfPayloadTooLarge {
                actual: input.prev_state.len(),
                max: self.max_state_bytes,
            });
        }
        let mut state = VmSubnetState::from_canonical_bytes(&input.prev_state)
            .map_err(|e| SovereignSubnetError::StfExecutionFailed(e.to_string()))?;

        // H-04: Enforce monotonic consensus-validated block timestamp.
        if input.block_timestamp_secs < state.last_block_timestamp_secs {
            return Err(SovereignSubnetError::StfExecutionFailed(format!(
                "consensus block_timestamp_secs {} regressed below last_block_timestamp_secs {}",
                input.block_timestamp_secs, state.last_block_timestamp_secs
            )));
        }

        let block_payload = VmBlockPayload::from_canonical_bytes(&input.payload)
            .map_err(|e| SovereignSubnetError::StfExecutionFailed(e.to_string()))?;

        // C-04: Authenticate sender, verifier-pinned expected_chain_id, and input.subnet_id via WOTS+.
        block_payload
            .verify_auth(self.expected_chain_id, input.subnet_id)
            .map_err(|e| SovereignSubnetError::StfExecutionFailed(e.to_string()))?;

        // C-04 & HIGH-19: Enforce strictly monotonic per-sender nonce and O(1) compacted WOTS+
        // leaf watermark/bitmap replay protection without unbounded global spent_leaves growth.
        let sender_addr = block_payload.sender_pubkey.address();
        let is_new_sender = !state.auth_states.contains_key(&sender_addr);
        if is_new_sender {
            if let Some((fee_asset, min_bal)) = self.min_sender_balance
                && state.balance_of(&fee_asset, sender_addr) < min_bal
            {
                return Err(SovereignSubnetError::StfExecutionFailed(
                    "unfunded sender below min_sender_balance threshold".into(),
                ));
            }
            if state.auth_states.len() >= MAX_VM_AUTH_ENTRIES {
                return Err(SovereignSubnetError::StfExecutionFailed(
                    "VmSubnetState auth_states table capacity exceeded".into(),
                ));
            }
        }
        let mut sender_auth = state.auth_state_of(sender_addr);
        if block_payload.nonce != sender_auth.nonce {
            return Err(SovereignSubnetError::ReplayDetected(format!(
                "VmBlockPayload nonce mismatch: expected {}, got {}",
                sender_auth.nonce, block_payload.nonce
            )));
        }
        sender_auth.check_and_mark_leaf(block_payload.sender_sig.leaf_index)?;
        sender_auth.nonce = sender_auth
            .nonce
            .checked_add(1)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("vm_sender_nonce"))?;

        // MED-13: Build collision-free 128-bit VM ID -> full 32-byte VernamAddress lookup map
        // from the WOTS+-signed recipient_addresses directory (including sender_addr itself).
        let mut recip_map: BTreeMap<u128, VernamAddress> = BTreeMap::new();
        recip_map.insert(block_payload.sender_id, sender_addr);
        for &recip_addr in &block_payload.recipient_addresses {
            let short_id = vm_account_id_from_address(recip_addr);
            if let Some(&existing) = recip_map.get(&short_id)
                && existing != recip_addr
            {
                return Err(SovereignSubnetError::StfExecutionFailed(
                    "ambiguous 128-bit recipient ID collision in VmBlockPayload recipient_addresses"
                        .into(),
                ));
            }
            recip_map.insert(short_id, recip_addr);
        }

        let program = self
            .registry
            .get(&block_payload.program_id)
            .ok_or_else(|| {
                SovereignSubnetError::StfExecutionFailed("VM program_id not deployed".into())
            })?;
        let capped_gas = block_payload.gas_limit.min(self.max_gas_limit);
        let ctx = VmExecutionContext {
            sender_id: block_payload.sender_id,
            // H-04: Bind LOAD_TIMESTAMP strictly to consensus input.block_timestamp_secs.
            timestamp_secs: input.block_timestamp_secs,
            block_height: input.block_height,
            gas_limit: capped_gas,
            args: block_payload.args,
            capabilities: block_payload.capabilities,
        };

        // C-03: Execute strictly inside this program's isolated KV namespace (cannot touch
        // balances or any other program's KV state!).
        let prog_kv = state
            .program_kv_mut(block_payload.program_id)
            .map_err(|e| SovereignSubnetError::StfExecutionFailed(e.to_string()))?;
        let result = VernamCustomVm::execute(program, &ctx, prog_kv)
            .map_err(|e| SovereignSubnetError::StfExecutionFailed(e.to_string()))?;
        if prog_kv.is_empty() {
            state.program_kv.remove(&block_payload.program_id);
        }

        // C-03, H-05, MED-13: Settle every emitted VmTransfer strictly in program-inaccessible
        // system `balances` keyed by full 32-byte asset_id + full 32-byte VernamAddress!
        for t in &result.transfers {
            let recip_addr = *recip_map.get(&t.recipient).ok_or_else(|| {
                SovereignSubnetError::StfExecutionFailed(
                    "emitted VmTransfer recipient not resolved in signed recipient_addresses"
                        .into(),
                )
            })?;
            let amt = u128::from(t.amount);
            let sender_key = (t.asset_id, sender_addr);
            let recip_key = (t.asset_id, recip_addr);
            let sender_bal = state.balances.get(&sender_key).copied().unwrap_or(0);
            let next_sender = sender_bal.checked_sub(amt).ok_or_else(|| {
                SovereignSubnetError::StfExecutionFailed(
                    "insufficient sender balance to settle emitted VmTransfer".into(),
                )
            })?;
            if next_sender == 0 {
                state.balances.remove(&sender_key);
            } else {
                state.balances.insert(sender_key, next_sender);
            }
            let recip_bal = state.balances.get(&recip_key).copied().unwrap_or(0);
            if recip_bal == 0 && state.balances.len() >= MAX_VM_BALANCE_ENTRIES {
                return Err(SovereignSubnetError::StfExecutionFailed(
                    "VmSubnetState balance table capacity exceeded".into(),
                ));
            }
            let next_recip = recip_bal
                .checked_add(amt)
                .ok_or(SovereignSubnetError::ArithmeticOverflow("vm_transfer_credit"))?;
            state.balances.insert(recip_key, next_recip);
        }

        // CRIT-4 & H-08: Process optional authenticated L2->L1 turnstile exit request and commit its
        // canonical `VRNM-L2-WITHDRAWAL-LEAF-V1` leaf into `withdrawal_leaves`!
        if let Some(ex) = block_payload.exit_request {
            if ex.amount == 0 {
                return Err(SovereignSubnetError::InvalidAmount(
                    "VmExitRequest amount must be > 0",
                ));
            }
            if ex.recipient == VernamAddress::ZERO {
                return Err(SovereignSubnetError::StfExecutionFailed(
                    "VmExitRequest recipient cannot be zero address".into(),
                ));
            }
            // H-08: Enforce deterministic sender+nonce-bound nullifier derivation so an attacker
            // can NEVER submit a 1-vern front-run exit carrying another user's nullifier to burn
            // their L1 turnstile withdrawal slot.
            let expected_nullifier =
                derive_vm_exit_nullifier(input.subnet_id, sender_addr, block_payload.nonce);
            if !ct_eq_32(&ex.nullifier, &expected_nullifier) {
                return Err(SovereignSubnetError::StfExecutionFailed(
                    "VmExitRequest nullifier mismatch: must equal derive_vm_exit_nullifier(subnet_id, sender_addr, nonce)".into(),
                ));
            }
            let amt = u128::from(ex.amount);
            let sender_key = (ex.asset_id, sender_addr);
            let sender_bal = state.balances.get(&sender_key).copied().unwrap_or(0);
            let next_sender = sender_bal.checked_sub(amt).ok_or_else(|| {
                SovereignSubnetError::StfExecutionFailed(
                    "insufficient sender balance for VmExitRequest".into(),
                )
            })?;
            if next_sender == 0 {
                state.balances.remove(&sender_key);
            } else {
                state.balances.insert(sender_key, next_sender);
            }
            let leaf = compute_exit_withdrawal_leaf(
                input.subnet_id,
                AssetId::from_bytes(ex.asset_id),
                ex.recipient,
                ex.amount,
                &ex.nullifier,
            );
            if state.withdrawal_leaves.contains(&leaf) {
                return Err(SovereignSubnetError::ReplayDetected(
                    "duplicate withdrawal leaf in VmSubnetState".into(),
                ));
            }
            if state.withdrawal_leaves.len() >= MAX_VM_WITHDRAWAL_LEAVES {
                return Err(SovereignSubnetError::StfExecutionFailed(
                    "VmSubnetState withdrawal_leaves capacity exceeded".into(),
                ));
            }
            state.withdrawal_leaves.insert(leaf);
        }

        // Commit O(1) anti-replay state and monotonic timestamp only after execution succeeds.
        state.auth_states.insert(sender_addr, sender_auth);
        state.last_block_timestamp_secs = input.block_timestamp_secs;

        let new_state = state.to_canonical_bytes();
        if new_state.len() > self.max_state_bytes {
            return Err(SovereignSubnetError::StfOutputTooLarge {
                max: self.max_state_bytes,
            });
        }
        let new_state_root =
            compute_stf_state_root(input.subnet_id, input.block_height, &new_state);
        let receipts_root = Self::compute_receipts_root(&block_payload.program_id, &result);
        let withdrawals_root = state.compute_withdrawals_root()?;
        Ok(StfOutput {
            new_state,
            new_state_root,
            receipts_root,
            withdrawals_root,
        })
    }
}

// ============================================================================
// Attenuating Agent-Swarm Capability Trees (`AttenuatingCapTree`)
// ============================================================================

/// Cold human root capability grant signed offline via WOTS+ (`depth == 0`).
///
/// The sum of all spends across the entire delegated agent swarm beneath this root
/// can NEVER exceed `max_spend` by even 1 vern.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RootCapGrant {
    pub cap_id: [u8; 32],
    pub chain_id: u64,
    pub root_owner_pubkey: OtsPublicKey,
    pub delegate_pubkey: OtsPublicKey,
    pub max_spend: u64,
    pub epoch_start: u64,
    pub epoch_end: u64,
    pub allowed_recipients: Vec<VernamAddress>,
    pub allowed_assets: Vec<[u8; 32]>,
    pub owner_sig: OtsSignature,
}

impl RootCapGrant {
    #[allow(clippy::too_many_arguments)]
    fn canonical_body(
        chain_id: u64,
        root_owner_pubkey: &OtsPublicKey,
        delegate_pubkey: &OtsPublicKey,
        max_spend: u64,
        epoch_start: u64,
        epoch_end: u64,
        allowed_recipients: &[VernamAddress],
        allowed_assets: &[[u8; 32]],
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            192 + allowed_recipients.len() * 32 + allowed_assets.len() * 32,
        );
        out.extend_from_slice(VM_CAP_ROOT_DOMAIN);
        out.extend_from_slice(&chain_id.to_le_bytes());
        out.extend_from_slice(&root_owner_pubkey.to_bytes());
        out.extend_from_slice(&delegate_pubkey.to_bytes());
        out.extend_from_slice(&max_spend.to_le_bytes());
        out.extend_from_slice(&epoch_start.to_le_bytes());
        out.extend_from_slice(&epoch_end.to_le_bytes());
        out.extend_from_slice(&(allowed_recipients.len() as u16).to_le_bytes());
        for r in allowed_recipients {
            out.extend_from_slice(r.as_bytes());
        }
        out.extend_from_slice(&(allowed_assets.len() as u16).to_le_bytes());
        for a in allowed_assets {
            out.extend_from_slice(a);
        }
        out
    }

    /// Production constructor issuing a cold human root grant using a WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`MED-03`).
    #[allow(clippy::too_many_arguments)]
    pub fn issue_with_verified_leaf(
        owner_tree: &OtsMerkleTree,
        owner_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        delegate_pubkey: OtsPublicKey,
        chain_id: u64,
        max_spend: u64,
        epoch_start: u64,
        epoch_end: u64,
        mut allowed_recipients: Vec<VernamAddress>,
        mut allowed_assets: Vec<[u8; 32]>,
    ) -> Result<Self, VmError> {
        if max_spend == 0 || epoch_start > epoch_end {
            return Err(VmError::CapTreeError(
                "root grant requires max_spend > 0 and epoch_start <= epoch_end".into(),
            ));
        }
        if allowed_recipients.is_empty()
            || allowed_recipients.len() > MAX_CAP_TREE_ALLOWLIST
            || allowed_assets.is_empty()
            || allowed_assets.len() > MAX_CAP_TREE_ALLOWLIST
        {
            return Err(VmError::CapTreeError(
                "root grant requires non-empty bounded recipient and asset allowlists".into(),
            ));
        }
        allowed_recipients.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
        allowed_recipients.dedup();
        allowed_assets.sort();
        allowed_assets.dedup();

        let root_owner_pubkey = owner_tree.public_key();
        let body = Self::canonical_body(
            chain_id,
            &root_owner_pubkey,
            &delegate_pubkey,
            max_spend,
            epoch_start,
            epoch_end,
            &allowed_recipients,
            &allowed_assets,
        );
        let cap_id = hash_domain(VM_CAP_ROOT_DOMAIN, &body);
        let owner_sig = owner_tree.sign_with_verified_leaf(
            owner_seed,
            leaf,
            TxDomain::KeyRotate,
            chain_id,
            &body,
        )?;
        Ok(Self {
            cap_id,
            chain_id,
            root_owner_pubkey,
            delegate_pubkey,
            max_spend,
            epoch_start,
            epoch_end,
            allowed_recipients,
            allowed_assets,
            owner_sig,
        })
    }

    /// Issue and WOTS+-sign a cold human root grant using a raw leaf index
    /// (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn issue_signed(
        owner_tree: &OtsMerkleTree,
        owner_seed: &OtsSecretSeed,
        owner_leaf_index: u32,
        delegate_pubkey: OtsPublicKey,
        chain_id: u64,
        max_spend: u64,
        epoch_start: u64,
        epoch_end: u64,
        mut allowed_recipients: Vec<VernamAddress>,
        mut allowed_assets: Vec<[u8; 32]>,
    ) -> Result<Self, VmError> {
        if max_spend == 0 || epoch_start > epoch_end {
            return Err(VmError::CapTreeError(
                "root grant requires max_spend > 0 and epoch_start <= epoch_end".into(),
            ));
        }
        if allowed_recipients.is_empty()
            || allowed_recipients.len() > MAX_CAP_TREE_ALLOWLIST
            || allowed_assets.is_empty()
            || allowed_assets.len() > MAX_CAP_TREE_ALLOWLIST
        {
            return Err(VmError::CapTreeError(
                "root grant requires non-empty bounded recipient and asset allowlists".into(),
            ));
        }
        allowed_recipients.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
        allowed_recipients.dedup();
        allowed_assets.sort();
        allowed_assets.dedup();

        let root_owner_pubkey = owner_tree.public_key();
        let body = Self::canonical_body(
            chain_id,
            &root_owner_pubkey,
            &delegate_pubkey,
            max_spend,
            epoch_start,
            epoch_end,
            &allowed_recipients,
            &allowed_assets,
        );
        let cap_id = hash_domain(VM_CAP_ROOT_DOMAIN, &body);
        let owner_sig = owner_tree.sign_leaf_raw(
            owner_seed,
            owner_leaf_index,
            TxDomain::KeyRotate,
            chain_id,
            &body,
        )?;
        Ok(Self {
            cap_id,
            chain_id,
            root_owner_pubkey,
            delegate_pubkey,
            max_spend,
            epoch_start,
            epoch_end,
            allowed_recipients,
            allowed_assets,
            owner_sig,
        })
    }

    /// Stateless verification of the root grant's structure, ordering, and WOTS+ signature.
    pub fn verify(&self, expected_chain_id: u64) -> Result<[u8; 32], VmError> {
        if self.chain_id != expected_chain_id {
            return Err(VmError::CapTreeError("root grant chain_id mismatch".into()));
        }
        if self.max_spend == 0 || self.epoch_start > self.epoch_end {
            return Err(VmError::CapTreeError(
                "invalid root grant budget or epoch range".into(),
            ));
        }
        if self.allowed_recipients.is_empty()
            || self.allowed_recipients.len() > MAX_CAP_TREE_ALLOWLIST
            || self.allowed_assets.is_empty()
            || self.allowed_assets.len() > MAX_CAP_TREE_ALLOWLIST
        {
            return Err(VmError::CapTreeError(
                "invalid root grant allowlist bounds".into(),
            ));
        }
        if !self
            .allowed_recipients
            .windows(2)
            .all(|w| w[0].as_bytes() < w[1].as_bytes())
            || !self.allowed_assets.windows(2).all(|w| w[0] < w[1])
        {
            return Err(VmError::CapTreeError(
                "root grant allowlists must be strictly sorted and deduplicated".into(),
            ));
        }
        let body = Self::canonical_body(
            self.chain_id,
            &self.root_owner_pubkey,
            &self.delegate_pubkey,
            self.max_spend,
            self.epoch_start,
            self.epoch_end,
            &self.allowed_recipients,
            &self.allowed_assets,
        );
        let expected_id = hash_domain(VM_CAP_ROOT_DOMAIN, &body);
        if !ct_eq_32(&expected_id, &self.cap_id) {
            return Err(VmError::CapTreeError("root cap_id mismatch".into()));
        }
        verify_ots_signature(
            &self.root_owner_pubkey,
            TxDomain::KeyRotate,
            expected_chain_id,
            &body,
            &self.owner_sig,
        )?;
        Ok(expected_id)
    }
}

/// WOTS+-signed monotonic sub-delegation certificate (`Orchestrator -> Sub-Agent -> Tool Call`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubDelegationCert {
    pub cert_id: [u8; 32],
    pub chain_id: u64,
    pub root_cap_id: [u8; 32],
    pub parent_cap_id: [u8; 32],
    pub depth: u8,
    pub parent_pubkey: OtsPublicKey,
    pub child_pubkey: OtsPublicKey,
    pub max_spend: u64,
    pub epoch_start: u64,
    pub epoch_end: u64,
    pub allowed_recipients: Vec<VernamAddress>,
    pub allowed_assets: Vec<[u8; 32]>,
    pub parent_sig: OtsSignature,
}

impl SubDelegationCert {
    #[allow(clippy::too_many_arguments)]
    fn canonical_body(
        chain_id: u64,
        root_cap_id: &[u8; 32],
        parent_cap_id: &[u8; 32],
        depth: u8,
        parent_pubkey: &OtsPublicKey,
        child_pubkey: &OtsPublicKey,
        max_spend: u64,
        epoch_start: u64,
        epoch_end: u64,
        allowed_recipients: &[VernamAddress],
        allowed_assets: &[[u8; 32]],
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            256 + allowed_recipients.len() * 32 + allowed_assets.len() * 32,
        );
        out.extend_from_slice(VM_CAP_SUB_DOMAIN);
        out.extend_from_slice(&chain_id.to_le_bytes());
        out.extend_from_slice(root_cap_id);
        out.extend_from_slice(parent_cap_id);
        out.push(depth);
        out.extend_from_slice(&parent_pubkey.to_bytes());
        out.extend_from_slice(&child_pubkey.to_bytes());
        out.extend_from_slice(&max_spend.to_le_bytes());
        out.extend_from_slice(&epoch_start.to_le_bytes());
        out.extend_from_slice(&epoch_end.to_le_bytes());
        out.extend_from_slice(&(allowed_recipients.len() as u16).to_le_bytes());
        for r in allowed_recipients {
            out.extend_from_slice(r.as_bytes());
        }
        out.extend_from_slice(&(allowed_assets.len() as u16).to_le_bytes());
        for a in allowed_assets {
            out.extend_from_slice(a);
        }
        out
    }

    /// Production constructor issuing a sub-delegation certificate using a WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`MED-03`).
    #[allow(clippy::too_many_arguments)]
    pub fn issue_with_verified_leaf(
        parent_tree: &OtsMerkleTree,
        parent_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        child_pubkey: OtsPublicKey,
        chain_id: u64,
        root_cap_id: [u8; 32],
        parent_cap_id: [u8; 32],
        depth: u8,
        max_spend: u64,
        epoch_start: u64,
        epoch_end: u64,
        mut allowed_recipients: Vec<VernamAddress>,
        mut allowed_assets: Vec<[u8; 32]>,
    ) -> Result<Self, VmError> {
        if depth == 0 || depth > MAX_CAP_TREE_DEPTH {
            return Err(VmError::CapTreeError(format!(
                "sub-delegation depth {depth} must be in 1..={MAX_CAP_TREE_DEPTH}"
            )));
        }
        if max_spend == 0 || epoch_start > epoch_end {
            return Err(VmError::CapTreeError(
                "sub-delegation requires max_spend > 0 and epoch_start <= epoch_end".into(),
            ));
        }
        if allowed_recipients.is_empty()
            || allowed_recipients.len() > MAX_CAP_TREE_ALLOWLIST
            || allowed_assets.is_empty()
            || allowed_assets.len() > MAX_CAP_TREE_ALLOWLIST
        {
            return Err(VmError::CapTreeError(
                "sub-delegation requires non-empty bounded recipient and asset allowlists".into(),
            ));
        }
        allowed_recipients.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
        allowed_recipients.dedup();
        allowed_assets.sort();
        allowed_assets.dedup();

        let parent_pubkey = parent_tree.public_key();
        let body = Self::canonical_body(
            chain_id,
            &root_cap_id,
            &parent_cap_id,
            depth,
            &parent_pubkey,
            &child_pubkey,
            max_spend,
            epoch_start,
            epoch_end,
            &allowed_recipients,
            &allowed_assets,
        );
        let cert_id = hash_domain(VM_CAP_SUB_DOMAIN, &body);
        let parent_sig = parent_tree.sign_with_verified_leaf(
            parent_seed,
            leaf,
            TxDomain::KeyRotate,
            chain_id,
            &body,
        )?;
        Ok(Self {
            cert_id,
            chain_id,
            root_cap_id,
            parent_cap_id,
            depth,
            parent_pubkey,
            child_pubkey,
            max_spend,
            epoch_start,
            epoch_end,
            allowed_recipients,
            allowed_assets,
            parent_sig,
        })
    }

    /// Issue and WOTS+-sign a strictly attenuated sub-delegation certificate using a raw leaf index
    /// (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn issue_signed(
        parent_tree: &OtsMerkleTree,
        parent_seed: &OtsSecretSeed,
        parent_leaf_index: u32,
        child_pubkey: OtsPublicKey,
        chain_id: u64,
        root_cap_id: [u8; 32],
        parent_cap_id: [u8; 32],
        depth: u8,
        max_spend: u64,
        epoch_start: u64,
        epoch_end: u64,
        mut allowed_recipients: Vec<VernamAddress>,
        mut allowed_assets: Vec<[u8; 32]>,
    ) -> Result<Self, VmError> {
        if depth == 0 || depth > MAX_CAP_TREE_DEPTH {
            return Err(VmError::CapTreeError(format!(
                "sub-delegation depth {depth} must be in 1..={MAX_CAP_TREE_DEPTH}"
            )));
        }
        if max_spend == 0 || epoch_start > epoch_end {
            return Err(VmError::CapTreeError(
                "sub-delegation requires max_spend > 0 and epoch_start <= epoch_end".into(),
            ));
        }
        if allowed_recipients.is_empty()
            || allowed_recipients.len() > MAX_CAP_TREE_ALLOWLIST
            || allowed_assets.is_empty()
            || allowed_assets.len() > MAX_CAP_TREE_ALLOWLIST
        {
            return Err(VmError::CapTreeError(
                "sub-delegation requires non-empty bounded recipient and asset allowlists".into(),
            ));
        }
        allowed_recipients.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
        allowed_recipients.dedup();
        allowed_assets.sort();
        allowed_assets.dedup();

        let parent_pubkey = parent_tree.public_key();
        let body = Self::canonical_body(
            chain_id,
            &root_cap_id,
            &parent_cap_id,
            depth,
            &parent_pubkey,
            &child_pubkey,
            max_spend,
            epoch_start,
            epoch_end,
            &allowed_recipients,
            &allowed_assets,
        );
        let cert_id = hash_domain(VM_CAP_SUB_DOMAIN, &body);
        let parent_sig = parent_tree.sign_leaf_raw(
            parent_seed,
            parent_leaf_index,
            TxDomain::KeyRotate,
            chain_id,
            &body,
        )?;
        Ok(Self {
            cert_id,
            chain_id,
            root_cap_id,
            parent_cap_id,
            depth,
            parent_pubkey,
            child_pubkey,
            max_spend,
            epoch_start,
            epoch_end,
            allowed_recipients,
            allowed_assets,
            parent_sig,
        })
    }

    /// Stateless verification of the certificate structure and parent WOTS+ signature.
    pub fn verify(&self, expected_chain_id: u64) -> Result<[u8; 32], VmError> {
        if self.chain_id != expected_chain_id {
            return Err(VmError::CapTreeError(
                "sub-delegation chain_id mismatch".into(),
            ));
        }
        if self.depth == 0 || self.depth > MAX_CAP_TREE_DEPTH {
            return Err(VmError::CapTreeError(format!(
                "sub-delegation depth {} exceeds max {MAX_CAP_TREE_DEPTH}",
                self.depth
            )));
        }
        if self.max_spend == 0 || self.epoch_start > self.epoch_end {
            return Err(VmError::CapTreeError(
                "invalid sub-delegation budget or epoch range".into(),
            ));
        }
        if self.allowed_recipients.is_empty()
            || self.allowed_recipients.len() > MAX_CAP_TREE_ALLOWLIST
            || self.allowed_assets.is_empty()
            || self.allowed_assets.len() > MAX_CAP_TREE_ALLOWLIST
        {
            return Err(VmError::CapTreeError(
                "invalid sub-delegation allowlist bounds".into(),
            ));
        }
        if !self
            .allowed_recipients
            .windows(2)
            .all(|w| w[0].as_bytes() < w[1].as_bytes())
            || !self.allowed_assets.windows(2).all(|w| w[0] < w[1])
        {
            return Err(VmError::CapTreeError(
                "sub-delegation allowlists must be strictly sorted and deduplicated".into(),
            ));
        }
        let body = Self::canonical_body(
            self.chain_id,
            &self.root_cap_id,
            &self.parent_cap_id,
            self.depth,
            &self.parent_pubkey,
            &self.child_pubkey,
            self.max_spend,
            self.epoch_start,
            self.epoch_end,
            &self.allowed_recipients,
            &self.allowed_assets,
        );
        let expected_id = hash_domain(VM_CAP_SUB_DOMAIN, &body);
        if !ct_eq_32(&expected_id, &self.cert_id) {
            return Err(VmError::CapTreeError("sub-delegation cert_id mismatch".into()));
        }
        verify_ots_signature(
            &self.parent_pubkey,
            TxDomain::KeyRotate,
            expected_chain_id,
            &body,
            &self.parent_sig,
        )?;
        Ok(expected_id)
    }
}

/// WOTS+-signed spend request submitted by any node in an [`AttenuatingCapTree`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwarmSpendRequest {
    pub chain_id: u64,
    pub cap_id: [u8; 32],
    pub asset_id: [u8; 32],
    pub recipient: VernamAddress,
    pub amount: u64,
    pub epoch: u64,
    pub nonce: u64,
    pub spender_pubkey: OtsPublicKey,
    pub spender_sig: OtsSignature,
}

impl SwarmSpendRequest {
    fn canonical_body(
        chain_id: u64,
        cap_id: &[u8; 32],
        asset_id: &[u8; 32],
        recipient: VernamAddress,
        amount: u64,
        epoch: u64,
        nonce: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(VM_CAP_SPEND_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(cap_id);
        h.update(asset_id);
        h.update(recipient.as_bytes());
        h.update(&amount.to_le_bytes());
        h.update(&epoch.to_le_bytes());
        h.update(&nonce.to_le_bytes());
        h.finalize()
    }

    /// Production constructor signing a bounded spend request using a WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`MED-03`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        agent_tree: &OtsMerkleTree,
        agent_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        cap_id: [u8; 32],
        asset_id: [u8; 32],
        recipient: VernamAddress,
        amount: u64,
        epoch: u64,
        nonce: u64,
    ) -> Result<Self, VmError> {
        if amount == 0 {
            return Err(VmError::CapTreeError("spend amount must be > 0".into()));
        }
        let digest = Self::canonical_body(
            chain_id, &cap_id, &asset_id, recipient, amount, epoch, nonce,
        );
        let spender_sig = agent_tree.sign_with_verified_leaf(
            agent_seed,
            leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            cap_id,
            asset_id,
            recipient,
            amount,
            epoch,
            nonce,
            spender_pubkey: agent_tree.public_key(),
            spender_sig,
        })
    }

    /// Sign a bounded spend request using a raw WOTS+ leaf index
    /// (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        agent_tree: &OtsMerkleTree,
        agent_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        cap_id: [u8; 32],
        asset_id: [u8; 32],
        recipient: VernamAddress,
        amount: u64,
        epoch: u64,
        nonce: u64,
    ) -> Result<Self, VmError> {
        if amount == 0 {
            return Err(VmError::CapTreeError("spend amount must be > 0".into()));
        }
        let digest = Self::canonical_body(
            chain_id, &cap_id, &asset_id, recipient, amount, epoch, nonce,
        );
        let spender_sig = agent_tree.sign_leaf_raw(
            agent_seed,
            leaf_index,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            cap_id,
            asset_id,
            recipient,
            amount,
            epoch,
            nonce,
            spender_pubkey: agent_tree.public_key(),
            spender_sig,
        })
    }
}

/// WOTS+-signed revocation request authorized by either the root owner (`root_owner_pubkey`) or
/// any strict ancestor's `delegate_pubkey` (`HIGH-05`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapTreeRevokeRequest {
    pub chain_id: u64,
    pub cap_id: [u8; 32],
    pub nonce: u64,
    pub revoker_pubkey: OtsPublicKey,
    pub revoker_sig: OtsSignature,
}

impl CapTreeRevokeRequest {
    /// Canonical domain-separated SHA3-256 digest signed by the root owner or strict ancestor.
    pub fn canonical_body(
        chain_id: u64,
        cap_id: &[u8; 32],
        nonce: u64,
        revoker_pubkey: &OtsPublicKey,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(VM_CAP_REVOKE_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(cap_id);
        h.update(&nonce.to_le_bytes());
        h.update(&revoker_pubkey.to_bytes());
        h.finalize()
    }

    /// Production constructor signing a revocation using a WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`HIGH-05`, `MED-03`).
    pub fn sign_with_verified_leaf(
        revoker_tree: &OtsMerkleTree,
        revoker_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        cap_id: [u8; 32],
        nonce: u64,
    ) -> Result<Self, VmError> {
        let revoker_pubkey = revoker_tree.public_key();
        let digest = Self::canonical_body(chain_id, &cap_id, nonce, &revoker_pubkey);
        let revoker_sig = revoker_tree.sign_with_verified_leaf(
            revoker_seed,
            leaf,
            TxDomain::KeyRotate,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            cap_id,
            nonce,
            revoker_pubkey,
            revoker_sig,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn sign(
        revoker_tree: &OtsMerkleTree,
        revoker_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        cap_id: [u8; 32],
        nonce: u64,
    ) -> Result<Self, VmError> {
        let revoker_pubkey = revoker_tree.public_key();
        let digest = Self::canonical_body(chain_id, &cap_id, nonce, &revoker_pubkey);
        let revoker_sig = revoker_tree.sign_leaf_raw(
            revoker_seed,
            leaf_index,
            TxDomain::KeyRotate,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            cap_id,
            nonce,
            revoker_pubkey,
            revoker_sig,
        })
    }
}

#[derive(Debug, Clone)]
struct CapTreeNode {
    cap_id: [u8; 32],
    root_cap_id: [u8; 32],
    parent_cap_id: Option<[u8; 32]>,
    depth: u8,
    root_owner_pubkey: OtsPublicKey,
    delegate_pubkey: OtsPublicKey,
    max_spend: u64,
    spent: u64,
    epoch_start: u64,
    epoch_end: u64,
    allowed_recipients: Vec<VernamAddress>,
    allowed_assets: Vec<[u8; 32]>,
}

impl CapTreeNode {
    #[inline]
    fn remaining(&self) -> u64 {
        self.max_spend.saturating_sub(self.spent)
    }
}

/// Receipt emitted upon an authorized spend inside an [`AttenuatingCapTree`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SwarmSpendReceipt {
    pub cap_id: [u8; 32],
    pub root_cap_id: [u8; 32],
    pub amount: u64,
    pub node_remaining: u64,
    pub root_remaining: u64,
}

/// Multi-level attenuating capability tree (`Human Cold Root -> Orchestrator -> Sub-Agent -> Tool Call`)
/// enforcing strict monotonic attenuation at every hop, cycle prevention, depth limit `<= 8`,
/// WOTS+ anti-replay, authenticated revocation (`HIGH-05`), consensus epoch enforcement
/// (`HIGH-06`), and global root-budget conservation across the entire swarm.
#[derive(Debug, Clone)]
pub struct AttenuatingCapTree {
    chain_id: u64,
    nodes: BTreeMap<[u8; 32], CapTreeNode>,
    revoked: BTreeSet<[u8; 32]>,
    spent_leaves: SpentLeafRegistry,
    last_observed_epoch: u64,
}

impl AttenuatingCapTree {
    pub fn new(chain_id: u64) -> Self {
        Self {
            chain_id,
            nodes: BTreeMap::new(),
            revoked: BTreeSet::new(),
            spent_leaves: SpentLeafRegistry::default(),
            last_observed_epoch: 0,
        }
    }

    /// Register a cold-signed [`RootCapGrant`] at depth `0`.
    pub fn register_root_grant(&mut self, grant: RootCapGrant) -> Result<[u8; 32], VmError> {
        let digest = grant.verify(self.chain_id)?;
        if self.nodes.contains_key(&grant.cap_id) {
            return Err(VmError::CapTreeError(
                "root grant cap_id already registered".into(),
            ));
        }
        let owner_addr = grant.root_owner_pubkey.address();
        self.spent_leaves
            .check_unspent(owner_addr, grant.owner_sig.leaf_index, digest)?;
        self.spent_leaves
            .mark_spent(owner_addr, grant.owner_sig.leaf_index, digest)?;

        let id = grant.cap_id;
        self.nodes.insert(
            id,
            CapTreeNode {
                cap_id: id,
                root_cap_id: id,
                parent_cap_id: None,
                depth: 0,
                root_owner_pubkey: grant.root_owner_pubkey,
                delegate_pubkey: grant.delegate_pubkey,
                max_spend: grant.max_spend,
                spent: 0,
                epoch_start: grant.epoch_start,
                epoch_end: grant.epoch_end,
                allowed_recipients: grant.allowed_recipients,
                allowed_assets: grant.allowed_assets,
            },
        );
        Ok(id)
    }

    /// Register a WOTS+-signed [`SubDelegationCert`], mathematically enforcing monotonic
    /// attenuation at every hop, bounded depth `<= 8`, and zero cycles.
    pub fn register_sub_delegation(
        &mut self,
        cert: SubDelegationCert,
    ) -> Result<[u8; 32], VmError> {
        let digest = cert.verify(self.chain_id)?;
        if self.nodes.contains_key(&cert.cert_id) {
            return Err(VmError::CapTreeError(
                "sub-delegation cert_id already registered".into(),
            ));
        }
        if ct_eq_32(&cert.cert_id, &cert.parent_cap_id) {
            return Err(VmError::CapTreeError("self-cycle rejected".into()));
        }
        let parent = self
            .nodes
            .get(&cert.parent_cap_id)
            .ok_or_else(|| VmError::CapTreeError("parent capability not found".into()))?;

        // Ensure no ancestor along the chain is revoked.
        let ancestors = self.collect_ancestor_chain(cert.parent_cap_id)?;
        for &anc_id in &ancestors {
            if self.revoked.contains(&anc_id) {
                return Err(VmError::CapTreeError(
                    "cannot sub-delegate beneath a revoked capability".into(),
                ));
            }
            let anc = &self.nodes[&anc_id];
            // Zero cycles: child_pubkey cannot match any ancestor's delegate_pubkey.
            if ct_eq_32(&anc.delegate_pubkey.root, &cert.child_pubkey.root) {
                return Err(VmError::CapTreeError(
                    "delegation cycle detected: child pubkey already present in ancestor chain"
                        .into(),
                ));
            }
        }

        // Verify signer is the parent node's authorized delegate.
        if !ct_eq_32(&parent.delegate_pubkey.root, &cert.parent_pubkey.root)
            || !ct_eq_32(&parent.delegate_pubkey.pub_seed, &cert.parent_pubkey.pub_seed)
        {
            return Err(VmError::CapTreeError(
                "sub-delegation signer does not match parent delegate pubkey".into(),
            ));
        }

        // Verify root lineage and exact depth progression.
        if !ct_eq_32(&parent.root_cap_id, &cert.root_cap_id) {
            return Err(VmError::CapTreeError(
                "sub-delegation root_cap_id mismatch".into(),
            ));
        }
        let expected_depth = parent
            .depth
            .checked_add(1)
            .ok_or_else(|| VmError::CapTreeError("depth overflow".into()))?;
        if cert.depth != expected_depth || cert.depth > MAX_CAP_TREE_DEPTH {
            return Err(VmError::CapTreeError(format!(
                "invalid sub-delegation depth {} (expected {expected_depth}, max {MAX_CAP_TREE_DEPTH})",
                cert.depth
            )));
        }

        // Monotonic attenuation checks:
        // 1. child.max_spend <= parent.remaining
        if cert.max_spend > parent.remaining() {
            return Err(VmError::CapTreeError(format!(
                "spend escalation blocked: child.max_spend ({}) > parent.remaining ({})",
                cert.max_spend,
                parent.remaining()
            )));
        }
        // 2. child.epoch_start >= parent.epoch_start && child.epoch_end <= parent.epoch_end
        if cert.epoch_start < parent.epoch_start || cert.epoch_end > parent.epoch_end {
            return Err(VmError::CapTreeError(
                "epoch escalation blocked: child epoch window outside parent window".into(),
            ));
        }
        // 3. child.allowed_recipients subseteq parent.allowed_recipients
        for r in &cert.allowed_recipients {
            if !parent.allowed_recipients.contains(r) {
                return Err(VmError::CapTreeError(
                    "recipient escalation blocked: child recipient not in parent allowlist".into(),
                ));
            }
        }
        // 4. child.allowed_assets subseteq parent.allowed_assets
        for a in &cert.allowed_assets {
            if !parent.allowed_assets.contains(a) {
                return Err(VmError::CapTreeError(
                    "asset escalation blocked: child asset not in parent allowlist".into(),
                ));
            }
        }

        // Anti-replay for parent's WOTS+ leaf.
        let parent_root_owner = parent.root_owner_pubkey;
        let parent_addr = cert.parent_pubkey.address();
        self.spent_leaves
            .check_unspent(parent_addr, cert.parent_sig.leaf_index, digest)?;
        self.spent_leaves
            .mark_spent(parent_addr, cert.parent_sig.leaf_index, digest)?;

        let id = cert.cert_id;
        self.nodes.insert(
            id,
            CapTreeNode {
                cap_id: id,
                root_cap_id: cert.root_cap_id,
                parent_cap_id: Some(cert.parent_cap_id),
                depth: cert.depth,
                root_owner_pubkey: parent_root_owner,
                delegate_pubkey: cert.child_pubkey,
                max_spend: cert.max_spend,
                spent: 0,
                epoch_start: cert.epoch_start,
                epoch_end: cert.epoch_end,
                allowed_recipients: cert.allowed_recipients,
                allowed_assets: cert.allowed_assets,
            },
        );
        Ok(id)
    }

    /// Revoke a node in the tree via a WOTS+-signed [`CapTreeRevokeRequest`] authenticated by
    /// either the root grant's `root_owner_pubkey` or any strict ancestor's `delegate_pubkey`,
    /// tracked in `spent_leaves` (`HIGH-05`).
    pub fn revoke_node(&mut self, req: &CapTreeRevokeRequest) -> Result<(), VmError> {
        if req.chain_id != self.chain_id {
            return Err(VmError::CapTreeError("revoke chain_id mismatch".into()));
        }
        let chain = self.collect_ancestor_chain(req.cap_id)?;
        let target = &self.nodes[&req.cap_id];

        // Caller MUST be either `root_owner_pubkey` or a strict ancestor's `delegate_pubkey`
        // (`chain[1..]`, excluding `target` itself so leaves/siblings cannot revoke peers or roots).
        let is_root_owner = ct_eq_32(&target.root_owner_pubkey.root, &req.revoker_pubkey.root)
            && ct_eq_32(
                &target.root_owner_pubkey.pub_seed,
                &req.revoker_pubkey.pub_seed,
            );
        let is_strict_ancestor = chain.iter().skip(1).any(|anc_id| {
            let anc = &self.nodes[anc_id];
            ct_eq_32(&anc.delegate_pubkey.root, &req.revoker_pubkey.root)
                && ct_eq_32(&anc.delegate_pubkey.pub_seed, &req.revoker_pubkey.pub_seed)
        });
        if !is_root_owner && !is_strict_ancestor {
            return Err(VmError::CapTreeError(
                "unauthorized revocation: signer must be root_owner_pubkey or a strict ancestor delegate".into(),
            ));
        }

        let digest = CapTreeRevokeRequest::canonical_body(
            req.chain_id,
            &req.cap_id,
            req.nonce,
            &req.revoker_pubkey,
        );
        verify_ots_signature(
            &req.revoker_pubkey,
            TxDomain::KeyRotate,
            self.chain_id,
            &digest,
            &req.revoker_sig,
        )?;
        let revoker_addr = req.revoker_pubkey.address();
        self.spent_leaves
            .check_unspent(revoker_addr, req.revoker_sig.leaf_index, digest)?;
        self.spent_leaves
            .mark_spent(revoker_addr, req.revoker_sig.leaf_index, digest)?;

        self.revoked.insert(req.cap_id);
        Ok(())
    }

    /// Authorize and record a WOTS+-signed spend against `req.cap_id` at consensus
    /// `current_epoch` (`HIGH-06`).
    ///
    /// Walks the ENTIRE chain from leaf to root before mutating any state:
    /// - Rejects if `current_epoch < last_observed_epoch` or `req.epoch != current_epoch`
    /// - Rejects if any ancestor is revoked
    /// - Rejects if `current_epoch`, recipient, or asset violates any node on the chain
    /// - Rejects if `ancestor.spent + amount > ancestor.max_spend` for ANY ancestor (including root!)
    /// - Atomically increments `spent` on the leaf and every ancestor up to the root so the
    ///   entire swarm can NEVER spend 1 vern above the human cold-signed root cap.
    pub fn authorize_spend(
        &mut self,
        req: &SwarmSpendRequest,
        current_epoch: u64,
    ) -> Result<SwarmSpendReceipt, VmError> {
        if req.chain_id != self.chain_id {
            return Err(VmError::CapTreeError("spend chain_id mismatch".into()));
        }
        // HIGH-06: Enforce monotonic consensus epoch and exact match with `req.epoch`.
        if current_epoch < self.last_observed_epoch {
            return Err(VmError::CapTreeError(format!(
                "consensus epoch regression: {current_epoch} < {}",
                self.last_observed_epoch
            )));
        }
        if req.epoch != current_epoch {
            return Err(VmError::CapTreeError(format!(
                "spend request epoch {} does not match consensus current_epoch {current_epoch}",
                req.epoch
            )));
        }
        if req.amount == 0 {
            return Err(VmError::CapTreeError("spend amount must be > 0".into()));
        }
        let chain = self.collect_ancestor_chain(req.cap_id)?;
        let leaf = &self.nodes[&req.cap_id];

        // Verify signer matches leaf's delegate pubkey.
        if !ct_eq_32(&leaf.delegate_pubkey.root, &req.spender_pubkey.root)
            || !ct_eq_32(&leaf.delegate_pubkey.pub_seed, &req.spender_pubkey.pub_seed)
        {
            return Err(VmError::CapTreeError(
                "spend signer does not match capability delegate pubkey".into(),
            ));
        }

        // Validate every ancestor from leaf up to root BEFORE burning leaf or mutating spent.
        for &node_id in &chain {
            if self.revoked.contains(&node_id) {
                return Err(VmError::CapTreeError(
                    "spend blocked: capability or ancestor has been revoked".into(),
                ));
            }
            let node = &self.nodes[&node_id];
            if current_epoch < node.epoch_start || current_epoch > node.epoch_end {
                return Err(VmError::CapTreeError(format!(
                    "spend epoch {current_epoch} outside capability window {}..={}",
                    node.epoch_start, node.epoch_end
                )));
            }
            if !node.allowed_recipients.contains(&req.recipient) {
                return Err(VmError::CapTreeError(
                    "spend blocked: recipient not in capability allowlist".into(),
                ));
            }
            if !node.allowed_assets.contains(&req.asset_id) {
                return Err(VmError::CapTreeError(
                    "spend blocked: asset not in capability allowlist".into(),
                ));
            }
            let new_spent = node
                .spent
                .checked_add(req.amount)
                .ok_or(VmError::ArithmeticOverflow("cap_tree_spent"))?;
            if new_spent > node.max_spend {
                return Err(VmError::CapTreeError(format!(
                    "budget exceeded at depth {}: {} > {}",
                    node.depth, new_spent, node.max_spend
                )));
            }
        }

        // Verify WOTS+ signature and anti-replay leaf registry.
        let digest = SwarmSpendRequest::canonical_body(
            req.chain_id,
            &req.cap_id,
            &req.asset_id,
            req.recipient,
            req.amount,
            req.epoch,
            req.nonce,
        );
        verify_ots_signature(
            &req.spender_pubkey,
            TxDomain::Express,
            self.chain_id,
            &digest,
            &req.spender_sig,
        )?;
        let spender_addr = req.spender_pubkey.address();
        self.spent_leaves
            .check_unspent(spender_addr, req.spender_sig.leaf_index, digest)?;
        self.spent_leaves
            .mark_spent(spender_addr, req.spender_sig.leaf_index, digest)?;

        // Commit spend monotonically up the entire chain to the root.
        for &node_id in &chain {
            if let Some(node) = self.nodes.get_mut(&node_id) {
                node.spent = node
                    .spent
                    .checked_add(req.amount)
                    .ok_or(VmError::ArithmeticOverflow("cap_tree_commit"))?;
            }
        }
        self.last_observed_epoch = current_epoch;

        let root_id = *chain
            .last()
            .ok_or_else(|| VmError::CapTreeError("empty ancestor chain".into()))?;
        let node_remaining = self.nodes[&req.cap_id].remaining();
        let root_remaining = self.nodes[&root_id].remaining();

        Ok(SwarmSpendReceipt {
            cap_id: req.cap_id,
            root_cap_id: root_id,
            amount: req.amount,
            node_remaining,
            root_remaining,
        })
    }

    /// Return `(spent, max_spend)` for any registered node in the tree.
    pub fn node_budget(&self, cap_id: &[u8; 32]) -> Option<(u64, u64)> {
        self.nodes.get(cap_id).map(|n| (n.spent, n.max_spend))
    }

    fn collect_ancestor_chain(&self, start_id: [u8; 32]) -> Result<Vec<[u8; 32]>, VmError> {
        let mut chain = Vec::with_capacity(usize::from(MAX_CAP_TREE_DEPTH) + 1);
        let mut cur = start_id;
        for _ in 0..=(MAX_CAP_TREE_DEPTH as usize + 1) {
            if chain.contains(&cur) {
                return Err(VmError::CapTreeError("cycle detected in capability tree".into()));
            }
            let node = self
                .nodes
                .get(&cur)
                .ok_or_else(|| VmError::CapTreeError("capability node not found".into()))?;
            chain.push(node.cap_id);
            match node.parent_cap_id {
                Some(parent_id) => cur = parent_id,
                None => return Ok(chain),
            }
        }
        Err(VmError::CapTreeError("capability tree depth exceeded".into()))
    }
}

fn hash_domain(domain: &[u8], body: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(domain);
    h.update(body);
    h.finalize()
}

// ============================================================================
// Unit, Adversarial & ASI-Speed Benchmark Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use std::hint::black_box;
    use std::time::{Duration, Instant};

    use super::*;
    use vernam_rs::ots_sig::MIN_TREE_HEIGHT;
    use crate::sovereign_subnet::{
        ConsensusProfile, ExecutionEngine, OptimisticStfFraudProof, OptimisticSubnetRollup,
        SubnetPreset, SubnetStateAnchor, compute_stf_payload_hash, compute_stf_state_root,
    };

    fn make_keypair(seed_byte: u8) -> (OtsSecretSeed, OtsMerkleTree, VernamAddress) {
        let seed = OtsSecretSeed::from_master_seed(&[seed_byte; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), MIN_TREE_HEIGHT)
            .expect("ots tree");
        let addr = tree.address();
        (seed, tree, addr)
    }

    #[test]
    fn test_compile_and_execute_custom_constant_product_amm_script() {
        // Constant-product AMM swap script (x * y = k, 0.3% fee = 997/1000):
        // KV[1] = reserve_x, KV[2] = reserve_y, KV[3] = swap_count
        // arg0 = dx (input amount), arg1 = min_dy (slippage guard), arg2 = recipient
        // cap0 = pool output asset capability
        let amm_script = r#"
            # Constant-product AMM swap with slippage check & capability-bounded payout
            LOAD_ARG r0, 0           // r0 = dx
            LOAD_ARG r1, 1           // r1 = min_dy
            LOAD_ARG r2, 2           // r2 = recipient
            KV_GET r3, 1             // r3 = reserve_x
            KV_GET r4, 2             // r4 = reserve_y

            LOAD_CONST r5, 997
            LOAD_CONST r6, 1000
            MUL r7, r0, r5           // r7 = dx_with_fee = dx * 997
            MUL r8, r7, r4           // r8 = numerator = dx_with_fee * reserve_y
            MUL r9, r3, r6           // r9 = reserve_x * 1000
            ADD r10, r9, r7          // r10 = denominator = reserve_x * 1000 + dx_with_fee
            DIV r11, r8, r10         // r11 = dy_out

            CMP_GE r12, r11, r1      // slippage guard: dy_out >= min_dy
            ASSERT r12

            ADD r3, r3, r0           // new_reserve_x = reserve_x + dx
            SUB r4, r4, r11          // new_reserve_y = reserve_y - dy_out
            KV_PUT 1, r3
            KV_PUT 2, r4

            KV_GET r13, 3
            LOAD_CONST r14, 1
            ADD r13, r13, r14
            KV_PUT 3, r13

            EMIT_TRANSFER 0, r2, r11
            EMIT_EVENT 42, r11
            MOV r0, r11              // return dy_out in r0
            HALT
        "#;

        let prog = compile_vernam_script(amm_script).expect("compile AMM script");
        // Verify canonical binary round-trip and exact program_id determinism.
        let bytes = prog.to_canonical_bytes();
        let decoded = VmProgram::from_canonical_bytes(&bytes).expect("decode VmProgram");
        assert_eq!(prog, decoded);
        assert_eq!(prog.program_id(), decoded.program_id());
        // Trailing byte MUST be rejected.
        let mut padded = bytes.clone();
        padded.push(0x00);
        assert!(matches!(
            VmProgram::from_canonical_bytes(&padded),
            Err(VmError::TrailingBytes { remaining: 1 })
        ));

        let mut kv = VmKvStore::new();
        kv.put(1, 100_000).unwrap(); // reserve_x = 100,000
        kv.put(2, 200_000).unwrap(); // reserve_y = 200,000

        let asset_y = [0xAAu8; 32];
        let recipient: u128 = 0xDEAD_BEEF_CAFE;
        let ctx = VmExecutionContext {
            sender_id: 7,
            timestamp_secs: 1_700_000_000,
            block_height: 10,
            gas_limit: 500,
            args: vec![10_000, 18_000, recipient],
            capabilities: vec![VmAssetCapability {
                asset_id: asset_y,
                max_amount: 25_000,
                allowed_recipients: vec![recipient],
                allow_any_recipient: false,
            }],
        };

        let res = VernamCustomVm::execute(&prog, &ctx, &mut kv).expect("AMM swap executes");
        // Expected dy = (10_000 * 997 * 200_000) / (100_000 * 1000 + 10_000 * 997)
        //             = 1_994_000_000_000 / 109_970_000 = 18_132
        assert_eq!(res.return_value, 18_132);
        assert_eq!(kv.get_or_zero(1), 110_000);
        assert_eq!(kv.get_or_zero(2), 200_000 - 18_132);
        assert_eq!(kv.get_or_zero(3), 1);
        assert_eq!(res.transfers.len(), 1);
        assert_eq!(res.transfers[0].amount, 18_132);
        assert_eq!(res.transfers[0].recipient, recipient);
        assert_eq!(res.transfers[0].asset_id, asset_y);
        assert_eq!(res.remaining_caps, vec![25_000 - 18_132]);
        assert_eq!(res.events, vec![VmEvent { topic: 42, value: 18_132 }]);
    }

    #[test]
    fn test_field_ops_sha3_and_bounded_loop_script() {
        // Sums i = 1..=arg0 in GF(2^127-1) and hashes final accumulator with sender_id.
        let script = r#"
            LOAD_ARG r1, 0
            LOAD_CONST r2, 1
            LOAD_CONST r3, 0
            LOAD_CONST r4, 1
        loop_start:
            CMP_LT r5, r1, r2
            JUMP_IF_NON_ZERO r5, loop_done
            FIELD_ADD r3, r3, r2
            FIELD_MUL r4, r4, r2
            LOAD_CONST r6, 1
            ADD r2, r2, r6
            JUMP loop_start
        loop_done:
            LOAD_SENDER_ID r7
            SHA3_HASH2 r8, r3, r7
            KV_PUT 10, r3
            KV_PUT 11, r4
            KV_PUT 12, r8
            MOV r0, r4
            HALT
        "#;
        let prog = compile_vernam_script(script).expect("compile loop");
        let mut kv = VmKvStore::new();
        let ctx = VmExecutionContext {
            sender_id: 99,
            timestamp_secs: 500,
            block_height: 3,
            gas_limit: 5_000,
            args: vec![6], // sum 1..=6 = 21, 6! = 720
            capabilities: vec![],
        };
        let res = VernamCustomVm::execute(&prog, &ctx, &mut kv).expect("loop executes");
        assert_eq!(res.return_value, 720);
        assert_eq!(kv.get_or_zero(10), 21);
        assert_eq!(kv.get_or_zero(11), 720);
        assert_ne!(kv.get_or_zero(12), 0);
    }

    #[test]
    fn test_transactional_rollback_on_assert_gas_overflow_and_cap_breach() {
        let mut kv = VmKvStore::new();
        kv.put(10, 777).unwrap();
        let snapshot = kv.clone();

        // 1. Assert failure MUST roll back prior KV_PUT and EMIT_TRANSFER.
        let assert_prog = compile_vernam_script(
            r#"
            LOAD_CONST r0, 999
            KV_PUT 10, r0
            LOAD_CONST r1, 42
            LOAD_CONST r2, 100
            EMIT_TRANSFER 0, r1, r2
            LOAD_CONST r3, 0
            ASSERT r3
            HALT
        "#,
        )
        .unwrap();
        let ctx = VmExecutionContext {
            sender_id: 1,
            timestamp_secs: 100,
            block_height: 1,
            gas_limit: 500,
            args: vec![],
            capabilities: vec![VmAssetCapability {
                asset_id: [1u8; 32],
                max_amount: 500,
                allowed_recipients: vec![42],
                allow_any_recipient: false,
            }],
        };
        assert!(matches!(
            VernamCustomVm::execute(&assert_prog, &ctx, &mut kv),
            Err(VmError::AssertionFailed { .. })
        ));
        assert_eq!(kv, snapshot, "KV MUST be rolled back on Assert failure");

        // 2. Infinite loop MUST hit GasExhausted and roll back KV_PUT.
        let loop_prog = compile_vernam_script(
            r#"
            LOAD_CONST r0, 12345
            KV_PUT 10, r0
        spin:
            JUMP spin
            HALT
        "#,
        )
        .unwrap();
        let gas_ctx = VmExecutionContext {
            gas_limit: 50,
            ..ctx.clone()
        };
        assert!(matches!(
            VernamCustomVm::execute(&loop_prog, &gas_ctx, &mut kv),
            Err(VmError::GasExhausted { .. })
        ));
        assert_eq!(kv, snapshot, "KV MUST be rolled back on GasExhausted");

        // 3. Checked u128 overflow MUST abort and roll back KV_PUT.
        let overflow_prog = compile_vernam_script(
            r#"
            LOAD_CONST r0, 555
            KV_PUT 10, r0
            LOAD_CONST r1, 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
            LOAD_CONST r2, 1
            ADD r3, r1, r2
            HALT
        "#,
        )
        .unwrap();
        assert!(matches!(
            VernamCustomVm::execute(&overflow_prog, &ctx, &mut kv),
            Err(VmError::ArithmeticOverflow("ADD"))
        ));
        assert_eq!(kv, snapshot, "KV MUST be rolled back on overflow");

        // 4. Capability cap breach MUST abort and roll back KV_PUT.
        let over_cap_prog = compile_vernam_script(
            r#"
            LOAD_CONST r0, 888
            KV_PUT 10, r0
            LOAD_CONST r1, 42
            LOAD_CONST r2, 501
            EMIT_TRANSFER 0, r1, r2
            HALT
        "#,
        )
        .unwrap();
        assert!(matches!(
            VernamCustomVm::execute(&over_cap_prog, &ctx, &mut kv),
            Err(VmError::CapabilityCapExceeded {
                cap_idx: 0,
                requested: 501,
                remaining: 500
            })
        ));
        assert_eq!(kv, snapshot, "KV MUST be rolled back on capability breach");

        // 5. Fail-closed recipient check: empty allowlist + allow_any_recipient=false rejects!
        let closed_ctx = VmExecutionContext {
            capabilities: vec![VmAssetCapability {
                asset_id: [1u8; 32],
                max_amount: 1_000,
                allowed_recipients: vec![],
                allow_any_recipient: false,
            }],
            ..ctx.clone()
        };
        let send_prog = compile_vernam_script(
            r#"
            LOAD_CONST r0, 42
            LOAD_CONST r1, 10
            EMIT_TRANSFER 0, r0, r1
            HALT
        "#,
        )
        .unwrap();
        assert!(matches!(
            VernamCustomVm::execute(&send_prog, &closed_ctx, &mut kv),
            Err(VmError::CapabilityRecipientNotAllowed {
                cap_idx: 0,
                recipient: 42
            })
        ));
        assert_eq!(kv, snapshot);
    }

    #[test]
    fn test_zero_reentrancy_isa_guarantee() {
        assert!(!VmOp::has_external_call_opcode());
        // Any attempt to compile an external CALL/DELEGATECALL opcode MUST fail at compile time.
        for forbidden in ["CALL r0, r1", "DELEGATECALL r0, r1", "EXTCALL r0"] {
            assert!(matches!(
                compile_vernam_script(forbidden),
                Err(VmError::CompileError { .. })
            ));
        }
    }

    #[test]
    fn test_vm_subnet_engine_in_optimistic_rollup_slashes_lying_sequencer() {
        let (_, _, creator) = make_keypair(0x11);
        let (seq_seed, seq_tree, seq_addr) = make_keypair(0x22);
        let (_, _, challenger) = make_keypair(0x33);
        let (user_seed, user_tree, _) = make_keypair(0x44);

        // Deploy a custom deterministic counter + escrow VM script into VmSubnetEngine.
        let mut engine = VmSubnetEngine::new("vernam-vm-v1", 100_000).expect("engine");
        let prog_id = engine
            .deploy_program_fast(
                r#"
                LOAD_ARG r0, 0
                KV_GET r1, 1
                ADD r1, r1, r0
                KV_PUT 1, r1
                MOV r0, r1
                HALT
            "#,
            )
            .expect("fast deploy");
        // MED-07: Freeze ProgramRegistry at genesis before deriving manifest deterministic_hash.
        engine.freeze_registry();

        // Build an L2OptimisticRollup manifest bound to VmSubnetEngine.
        let mut manifest =
            SubnetPreset::AiAgentSwarm.build_manifest("vm-rollup-alpha", 1, creator, 7);
        manifest.consensus = ConsensusProfile::L2OptimisticRollup {
            challenge_window_secs: 600,
            sequencer: seq_addr,
        };
        manifest.execution = ExecutionEngine::CustomStfAdapter {
            adapter_id: engine.adapter_id().to_string(),
            max_step_ms: 50,
            max_payload_bytes: 65_536,
            deterministic_hash: engine.deterministic_hash(),
        };
        let subnet_id = manifest.derive_subnet_id().expect("subnet_id");

        let genesis_state = VmSubnetState::new().to_canonical_bytes();
        let mut rollup =
            OptimisticSubnetRollup::from_manifest(&manifest, &genesis_state, 1_000_000)
                .expect("rollup");

        let block_payload = VmBlockPayload::sign(
            &user_tree,
            &user_seed,
            0,
            1,
            subnet_id,
            0,
            prog_id,
            5_000,
            vec![250],
            vec![],
        )
        .expect("sign payload")
        .to_canonical_bytes()
        .expect("encode payload");

        // Compute honest step via VmSubnetEngine.
        let genesis_root = compute_stf_state_root(subnet_id, 0, &genesis_state);
        let honest = engine
            .execute_step(&StfInput {
                subnet_id,
                block_height: 1,
                block_timestamp_secs: 1_000,
                prev_state_root: genesis_root,
                prev_state: genesis_state.clone(),
                payload: block_payload.clone(),
            })
            .expect("honest execution");

        // Malicious sequencer posts a FAKE state root to L1!
        let fake_root = [0xEEu8; 32];
        assert_ne!(fake_root, honest.new_state_root);
        let payload_hash = compute_stf_payload_hash(subnet_id, &block_payload);
        let lying_anchor = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            0,
            1,
            subnet_id,
            manifest.crypto_suite,
            1,
            genesis_root,
            fake_root,
            honest.receipts_root,
            honest.withdrawals_root,
            payload_hash,
            1_000,
            600,
        )
        .expect("sign lying anchor");
        rollup
            .submit_anchor(lying_anchor.clone(), 1_000)
            .expect("submit anchor");

        // 1-of-N challenger commits then reveals OptimisticStfFraudProof; L1 re-executes
        // VmSubnetEngine and slashes 100% of the lying sequencer's bond!
        let salt = [0x66; 32];
        let anchor_digest = lying_anchor.verify_signature(1).unwrap();
        rollup
            .commit_fraud_proof(
                challenger,
                crate::sovereign_subnet::compute_fraud_proof_commitment(
                    challenger,
                    &salt,
                    &anchor_digest,
                ),
                1_050,
            )
            .unwrap();
        let fraud_proof = OptimisticStfFraudProof {
            anchor: lying_anchor,
            prev_state: genesis_state,
            payload: block_payload,
            challenger,
            challenger_salt: salt,
        };
        let slash = rollup
            .verify_and_slash_fraud_proof(&fraud_proof, &engine, 1_100, None)
            .expect("fraud proof slashes lying sequencer");
        assert_eq!(slash.honest_root, honest.new_state_root);
        assert_eq!(slash.claimed_root, fake_root);
        assert_eq!(slash.total_slashed, 1_000_000);
        assert_eq!(slash.challenger_reward, 500_000);
        assert_eq!(slash.burned_bond, 500_000);
        assert_eq!(rollup.sequencer_bond(), 0);
        assert_eq!(rollup.latest_height(), 0);
        assert_eq!(rollup.latest_state_root(), genesis_root);
    }

    #[test]
    fn test_attenuating_cap_tree_3_levels_blocks_escalation_and_enforces_root_cap_across_5_agents()
    {
        let chain_id = 1u64;
        let (human_seed, human_tree, _) = make_keypair(0x01);
        let (orch_seed, orch_tree, _) = make_keypair(0x02);
        let (_, _, rec_a) = make_keypair(0x50);
        let (_, _, rec_b) = make_keypair(0x51);
        let (_, _, forbidden_rec) = make_keypair(0x52);

        let asset_vrnm = [0u8; 32];
        let asset_usdc = [0x22u8; 32];
        let forbidden_asset = [0x99u8; 32];

        let mut tree = AttenuatingCapTree::new(chain_id);

        // Level 0: Human cold key grants 1,000 VRNM max total cap to Orchestrator (epochs 10..=100).
        let root_grant = RootCapGrant::issue_signed(
            &human_tree,
            &human_seed,
            0,
            orch_tree.public_key(),
            chain_id,
            1_000,
            10,
            100,
            vec![rec_a, rec_b],
            vec![asset_vrnm, asset_usdc],
        )
        .expect("root grant");
        let root_id = tree.register_root_grant(root_grant).expect("register root");

        // Escalation tests at Level 1:
        // (a) Budget escalation (> 1,000) MUST fail.
        let (bad_seed, bad_tree, _) = make_keypair(0x09);
        let _ = bad_seed;
        let bad_budget = SubDelegationCert::issue_signed(
            &orch_tree,
            &orch_seed,
            0,
            bad_tree.public_key(),
            chain_id,
            root_id,
            root_id,
            1,
            1_001,
            10,
            100,
            vec![rec_a],
            vec![asset_vrnm],
        )
        .unwrap();
        assert!(tree.register_sub_delegation(bad_budget).is_err());

        // (b) Epoch escalation (end=101 > 100) MUST fail.
        let bad_epoch = SubDelegationCert::issue_signed(
            &orch_tree,
            &orch_seed,
            1,
            bad_tree.public_key(),
            chain_id,
            root_id,
            root_id,
            1,
            500,
            10,
            101,
            vec![rec_a],
            vec![asset_vrnm],
        )
        .unwrap();
        assert!(tree.register_sub_delegation(bad_epoch).is_err());

        // (c) Recipient escalation (forbidden_rec not in parent) MUST fail.
        let bad_rec = SubDelegationCert::issue_signed(
            &orch_tree,
            &orch_seed,
            2,
            bad_tree.public_key(),
            chain_id,
            root_id,
            root_id,
            1,
            500,
            10,
            100,
            vec![forbidden_rec],
            vec![asset_vrnm],
        )
        .unwrap();
        assert!(tree.register_sub_delegation(bad_rec).is_err());

        // (d) Asset escalation (forbidden_asset not in parent) MUST fail.
        let bad_asset = SubDelegationCert::issue_signed(
            &orch_tree,
            &orch_seed,
            3,
            bad_tree.public_key(),
            chain_id,
            root_id,
            root_id,
            1,
            500,
            10,
            100,
            vec![rec_a],
            vec![forbidden_asset],
        )
        .unwrap();
        assert!(tree.register_sub_delegation(bad_asset).is_err());

        // (e) Cycle attack (orchestrator delegating back to itself) MUST fail.
        let cycle = SubDelegationCert::issue_signed(
            &orch_tree,
            &orch_seed,
            4,
            orch_tree.public_key(),
            chain_id,
            root_id,
            root_id,
            1,
            500,
            10,
            100,
            vec![rec_a],
            vec![asset_vrnm],
        )
        .unwrap();
        assert!(tree.register_sub_delegation(cycle).is_err());

        // Level 1 -> Level 2 (3-level chain: Human -> Orchestrator -> Sub-Agent -> Tool Call)
        // Spawn 5 sub-agents, each with individual cap 300 (sum of caps = 1,500 > root cap 1,000!).
        // Each sub-agent delegates to a depth-2 Tool Call with cap 300.
        let mut tool_agents = Vec::new();
        for i in 0u8..5 {
            let (sub_seed, sub_tree, _) = make_keypair(0x20 + i);
            let (tool_seed, tool_tree, _) = make_keypair(0x30 + i);

            let sub_cert = SubDelegationCert::issue_signed(
                &orch_tree,
                &orch_seed,
                5 + u32::from(i),
                sub_tree.public_key(),
                chain_id,
                root_id,
                root_id,
                1,
                300,
                15,
                90,
                vec![rec_a],
                vec![asset_vrnm],
            )
            .expect("sub cert");
            let sub_id = tree.register_sub_delegation(sub_cert).expect("register sub");

            let tool_cert = SubDelegationCert::issue_signed(
                &sub_tree,
                &sub_seed,
                0,
                tool_tree.public_key(),
                chain_id,
                root_id,
                sub_id,
                2,
                300,
                20,
                80,
                vec![rec_a],
                vec![asset_vrnm],
            )
            .expect("tool cert");
            let tool_id = tree
                .register_sub_delegation(tool_cert)
                .expect("register tool");
            tool_agents.push((tool_seed, tool_tree, tool_id));
        }

        // First 4 tool calls spend 250 each = 1,000 total (exhausting exact human root cap!).
        for (i, (t_seed, t_tree, tool_id)) in tool_agents.iter().take(4).enumerate() {
            let req = SwarmSpendRequest::sign(
                t_tree,
                t_seed,
                0,
                chain_id,
                *tool_id,
                asset_vrnm,
                rec_a,
                250,
                25,
                i as u64 + 1,
            )
            .unwrap();
            let rcpt = tree.authorize_spend(&req, 25).expect("within root budget");
            assert_eq!(rcpt.root_remaining, 1_000 - ((i as u64 + 1) * 250));
        }

        // 5th tool call still has 300 local cap remaining, yet trying to spend EVEN 1 vern
        // MUST be blocked by global root-budget enforcement!
        let (t5_seed, t5_tree, t5_id) = &tool_agents[4];
        let over_root_req = SwarmSpendRequest::sign(
            t5_tree,
            t5_seed,
            0,
            chain_id,
            *t5_id,
            asset_vrnm,
            rec_a,
            1,
            25,
            99,
        )
        .unwrap();
        assert!(
            tree.authorize_spend(&over_root_req, 25).is_err(),
            "entire swarm MUST never spend 1 vern above human root cap"
        );
        assert_eq!(tree.node_budget(&root_id), Some((1_000, 1_000)));
    }

    #[test]
    fn test_asi_speed_compile_deploy_and_exec() {
        let script = r#"
            LOAD_ARG r0, 0
            LOAD_ARG r1, 1
            KV_GET r2, 10
            ADD r2, r2, r0
            FIELD_MUL r3, r2, r1
            KV_PUT 10, r2
            MOV r0, r3
            HALT
        "#;

        // 1. Measure single-pass compile + validate + hash + activate latency.
        let mut engine = VmSubnetEngine::new("asi-speed-vm", 100_000).expect("engine");
        let compile_iters: u128 = 500;
        let t0 = Instant::now();
        let mut last_id = [0u8; 32];
        for _ in 0..compile_iters {
            last_id = engine
                .deploy_program_fast(black_box(script))
                .expect("fast deploy");
        }
        let compile_elapsed_ns = t0.elapsed().as_nanos().max(1);
        let avg_compile_deploy_us = compile_elapsed_ns / (compile_iters * 1_000);
        black_box(last_id);

        // 2. Measure sustained single-core zero-alloc hot-path execution throughput.
        let prog = engine.registry().get(&last_id).expect("deployed").clone();
        let mut kv = VmKvStore::new();
        kv.put(10, 1).unwrap();
        let mut scratch = VmScratchpad::new();
        let ctx = VmExecutionContext {
            sender_id: 1,
            timestamp_secs: 1_700_000_000,
            block_height: 1,
            gas_limit: 500,
            args: vec![3, 7],
            capabilities: vec![],
        };

        let exec_iters: u128 = 200_000;
        let t1 = Instant::now();
        let mut acc: u128 = 0;
        for _ in 0..exec_iters {
            let summary = VernamCustomVm::execute_with_scratch(
                black_box(&prog),
                black_box(&ctx),
                black_box(&mut kv),
                &mut scratch,
            )
            .expect("hot exec");
            acc = acc.wrapping_add(summary.return_value);
        }
        let exec_elapsed_ns = t1.elapsed().as_nanos().max(1);
        let execs_per_sec = (exec_iters * 1_000_000_000) / exec_elapsed_ns;
        black_box(acc);

        eprintln!(
            "[ASI-SPEED] compile+deploy avg = {} us ({} ns/op) | hot-path exec = {} execs/sec ({} ns/exec)",
            avg_compile_deploy_us,
            compile_elapsed_ns / compile_iters,
            execs_per_sec,
            exec_elapsed_ns / exec_iters
        );

        // Hard assertions: compile+deploy well under 1 ms even in debug builds;
        // in release builds this targets < 50 us and > 500k-1M+ execs/sec.
        assert!(
            avg_compile_deploy_us < 1_000,
            "compile+deploy too slow: {avg_compile_deploy_us} us"
        );
        #[cfg(not(debug_assertions))]
        {
            assert!(
                avg_compile_deploy_us < 100,
                "release compile+deploy exceeded 100 us: {avg_compile_deploy_us} us"
            );
            assert!(
                execs_per_sec >= 500_000,
                "release hot-path exec throughput below 500k/sec: {execs_per_sec} execs/sec"
            );
        }
    }

    #[test]
    fn test_compiler_and_canonical_decoder_strict_validation() {
        // Out-of-bounds register r32 MUST fail at compile time.
        assert!(matches!(
            compile_vernam_script("LOAD_CONST r32, 1\nHALT"),
            Err(VmError::CompileError { line: 1, .. })
        ));
        // Duplicate label MUST fail.
        assert!(matches!(
            compile_vernam_script("dup:\nLOAD_CONST r0, 1\ndup:\nHALT"),
            Err(VmError::CompileError { line: 3, .. })
        ));
        // Undefined branch target MUST fail.
        assert!(matches!(
            compile_vernam_script("JUMP nowhere\nHALT"),
            Err(VmError::CompileError { line: 1, .. })
        ));
        // Numeric jump target out of range MUST fail at program validation.
        assert!(matches!(
            compile_vernam_script("JUMP 99\nHALT"),
            Err(VmError::InvalidJumpTarget { target: 99, len: 2 })
        ));
        // Trailing bytes in VmKvStore and VmBlockPayload MUST fail.
        let mut kv = VmKvStore::new();
        kv.put(5, 100).unwrap();
        let mut kv_bytes = kv.to_canonical_bytes();
        kv_bytes.push(0xFF);
        assert!(matches!(
            VmKvStore::from_canonical_bytes(&kv_bytes),
            Err(VmError::TrailingBytes { remaining: 1 })
        ));
        let (u_seed, u_tree, _) = make_keypair(0xD1);
        let payload = VmBlockPayload::sign(
            &u_tree,
            &u_seed,
            0,
            1,
            SubnetId::from_bytes([0x22u8; 32]),
            0,
            [0x11u8; 32],
            500,
            vec![1, 2],
            vec![],
        )
        .unwrap();
        let mut pl_bytes = payload.to_canonical_bytes().unwrap();
        assert_eq!(VmBlockPayload::from_canonical_bytes(&pl_bytes).unwrap(), payload);
        pl_bytes.push(0x01);
        assert!(matches!(
            VmBlockPayload::from_canonical_bytes(&pl_bytes),
            Err(VmError::TrailingBytes { remaining: 1 })
        ));
    }

    #[test]
    fn test_dynamic_kv_reg_div_zero_rollback_and_allow_any_opt_in() {
        let script = r#"
            LOAD_TIMESTAMP r1
            LOAD_HEIGHT r2
            ADD r3, r1, r2
            LOAD_ARG r4, 0         // dynamic KV key
            KV_PUT_REG r4, r3
            KV_GET_REG r5, r4
            CMP_EQ r6, r3, r5
            ASSERT r6
            LOAD_CAP_REMAINING r7, 0
            LOAD_CONST r8, 250
            EMIT_TRANSFER 0, r4, r8
            LOAD_CAP_REMAINING r9, 0
            SUB r0, r7, r9         // should equal 250
            HALT
        "#;
        let prog = compile_vernam_script(script).unwrap();
        let mut kv = VmKvStore::new();
        let ctx = VmExecutionContext {
            sender_id: 1,
            timestamp_secs: 1_000,
            block_height: 23,
            gas_limit: 500,
            args: vec![9001],
            capabilities: vec![VmAssetCapability {
                asset_id: [0x55u8; 32],
                max_amount: 1_000,
                allowed_recipients: vec![],
                allow_any_recipient: true, // Explicit opt-in for any recipient.
            }],
        };
        let res = VernamCustomVm::execute(&prog, &ctx, &mut kv).unwrap();
        assert_eq!(res.return_value, 250);
        assert_eq!(kv.get_or_zero(9001), 1_023);
        assert_eq!(res.remaining_caps, vec![750]);

        // Division by zero MUST roll back KV writes atomically.
        let div_zero = compile_vernam_script(
            r#"
            LOAD_CONST r0, 55
            KV_PUT 9001, r0
            LOAD_CONST r1, 10
            LOAD_CONST r2, 0
            DIV r3, r1, r2
            HALT
        "#,
        )
        .unwrap();
        assert_eq!(
            VernamCustomVm::execute(&div_zero, &ctx, &mut kv),
            Err(VmError::DivisionByZero)
        );
        assert_eq!(kv.get_or_zero(9001), 1_023);
    }

    #[test]
    fn test_attenuating_cap_tree_revocation_cascade_and_max_depth_8() {
        let chain_id = 1u64;
        let (human_seed, human_tree, _) = make_keypair(0xA0);
        let (k0_seed, k0_tree, _) = make_keypair(0xA1);
        let (_, _, rec) = make_keypair(0xAF);
        let asset = [0u8; 32];

        let mut tree = AttenuatingCapTree::new(chain_id);
        let root_grant = RootCapGrant::issue_signed(
            &human_tree,
            &human_seed,
            0,
            k0_tree.public_key(),
            chain_id,
            10_000,
            1,
            1_000,
            vec![rec],
            vec![asset],
        )
        .unwrap();
        let root_id = tree.register_root_grant(root_grant).unwrap();

        // Build exact depth-8 chain: depth 0 -> 1 -> 2 -> ... -> 8.
        let mut parent_seed = k0_seed;
        let mut parent_tree = k0_tree;
        let mut parent_id = root_id;
        let mut depth1_id = [0u8; 32];
        for depth in 1..=MAX_CAP_TREE_DEPTH {
            let (child_seed, child_tree, _) = make_keypair(0xB0 + depth);
            let cert = SubDelegationCert::issue_signed(
                &parent_tree,
                &parent_seed,
                0,
                child_tree.public_key(),
                chain_id,
                root_id,
                parent_id,
                depth,
                10_000 - u64::from(depth) * 100,
                1 + u64::from(depth),
                1_000 - u64::from(depth),
                vec![rec],
                vec![asset],
            )
            .unwrap();
            let cid = tree.register_sub_delegation(cert).expect("depth <= 8 allowed");
            if depth == 1 {
                depth1_id = cid;
            }
            parent_seed = child_seed;
            parent_tree = child_tree;
            parent_id = cid;
        }

        // Depth 9 MUST be rejected!
        let (_, d9_tree, _) = make_keypair(0xC0);
        assert!(
            SubDelegationCert::issue_signed(
                &parent_tree,
                &parent_seed,
                0,
                d9_tree.public_key(),
                chain_id,
                root_id,
                parent_id,
                MAX_CAP_TREE_DEPTH + 1,
                100,
                20,
                500,
                vec![rec],
                vec![asset],
            )
            .is_err()
        );

        // Depth-8 node can spend before revocation.
        let ok_spend = SwarmSpendRequest::sign(
            &parent_tree,
            &parent_seed,
            0,
            chain_id,
            parent_id,
            asset,
            rec,
            100,
            50,
            1,
        )
        .unwrap();
        tree.authorize_spend(&ok_spend, 50)
            .expect("depth 8 spend works");

        // Revoking depth-1 ancestor (signed by human root owner, HIGH-05) immediately blocks depth-8 descendant!
        let revoke_req = CapTreeRevokeRequest::sign(
            &human_tree,
            &human_seed,
            1,
            chain_id,
            depth1_id,
            1,
        )
        .unwrap();
        tree.revoke_node(&revoke_req).unwrap();
        let blocked_spend = SwarmSpendRequest::sign(
            &parent_tree,
            &parent_seed,
            1,
            chain_id,
            parent_id,
            asset,
            rec,
            50,
            50,
            2,
        )
        .unwrap();
        assert!(tree.authorize_spend(&blocked_spend, 50).is_err());
    }

    #[test]
    fn test_high05_high06_authenticated_revocation_and_consensus_epoch_enforcement() {
        let chain_id = 1u64;
        let (human_seed, human_tree, _) = make_keypair(0xE1);
        let (orch_seed, orch_tree, _) = make_keypair(0xE2);
        let (leaf_seed, leaf_tree, _) = make_keypair(0xE3);
        let (stranger_seed, stranger_tree, _) = make_keypair(0xE4);
        let (_, _, rec) = make_keypair(0xE5);
        let asset = [0u8; 32];

        let mut tree = AttenuatingCapTree::new(chain_id);
        let root_grant = RootCapGrant::issue_signed(
            &human_tree,
            &human_seed,
            0,
            orch_tree.public_key(),
            chain_id,
            1_000,
            10,
            20,
            vec![rec],
            vec![asset],
        )
        .unwrap();
        let root_id = tree.register_root_grant(root_grant).unwrap();

        let sub_cert = SubDelegationCert::issue_signed(
            &orch_tree,
            &orch_seed,
            0,
            leaf_tree.public_key(),
            chain_id,
            root_id,
            root_id,
            1,
            500,
            10,
            20,
            vec![rec],
            vec![asset],
        )
        .unwrap();
        let sub_id = tree.register_sub_delegation(sub_cert).unwrap();

        // HIGH-05: Unprivileged stranger CANNOT revoke root_id or sub_id
        let stranger_rev =
            CapTreeRevokeRequest::sign(&stranger_tree, &stranger_seed, 0, chain_id, root_id, 1)
                .unwrap();
        assert!(tree.revoke_node(&stranger_rev).is_err());

        // HIGH-05: Leaf delegate CANNOT revoke root_id or its own node
        let leaf_rev_root =
            CapTreeRevokeRequest::sign(&leaf_tree, &leaf_seed, 0, chain_id, root_id, 1).unwrap();
        assert!(tree.revoke_node(&leaf_rev_root).is_err());
        let leaf_rev_self =
            CapTreeRevokeRequest::sign(&leaf_tree, &leaf_seed, 1, chain_id, sub_id, 2).unwrap();
        assert!(tree.revoke_node(&leaf_rev_self).is_err());

        // HIGH-06: Expired capability at consensus epoch 21 CANNOT bypass expiry by setting req.epoch=10
        let spoof_req = SwarmSpendRequest::sign(
            &leaf_tree,
            &leaf_seed,
            2,
            chain_id,
            sub_id,
            asset,
            rec,
            50,
            10, // spoofed in-window epoch
            1,
        )
        .unwrap();
        assert!(tree.authorize_spend(&spoof_req, 21).is_err());

        // Valid spend at consensus epoch 15 succeeds, then consensus regression (14 < 15) fails
        let ok_req = SwarmSpendRequest::sign(
            &leaf_tree,
            &leaf_seed,
            3,
            chain_id,
            sub_id,
            asset,
            rec,
            50,
            15,
            2,
        )
        .unwrap();
        tree.authorize_spend(&ok_req, 15).unwrap();
        let reg_req = SwarmSpendRequest::sign(
            &leaf_tree,
            &leaf_seed,
            4,
            chain_id,
            sub_id,
            asset,
            rec,
            50,
            14,
            3,
        )
        .unwrap();
        assert!(tree.authorize_spend(&reg_req, 14).is_err());

        // HIGH-05: Strict ancestor (orchestrator) CAN revoke sub_id, and replay of same revoke fails
        let orch_rev =
            CapTreeRevokeRequest::sign(&orch_tree, &orch_seed, 1, chain_id, sub_id, 1).unwrap();
        tree.revoke_node(&orch_rev).unwrap();
        assert!(tree.revoke_node(&orch_rev).is_err());
    }

    #[test]
    fn test_high07_med05_med06_kv_overlay_scaling_scratchpad_abort_clean_and_compiler_bounds() {
        // MED-06: Oversized source (> 256 KiB) and excessive labels (> MAX_VM_LABELS) rejected fast
        let huge_source = "HALT\n".repeat((MAX_VM_SOURCE_BYTES / 5) + 10);
        assert!(compile_vernam_script(&huge_source).is_err());
        let mut many_labels = String::new();
        for i in 0..=(MAX_VM_LABELS + 1) {
            many_labels.push_str(&format!("L{i}:\n"));
        }
        many_labels.push_str("HALT\n");
        assert!(compile_vernam_script(&many_labels).is_err());

        // MED-05: Aborted execute_with_scratch MUST leave scratchpad completely clean
        let abort_prog = compile_vernam_script(
            r#"
            LOAD_CONST r0, 42
            LOAD_CONST r1, 100
            KV_PUT 7, r1
            EMIT_TRANSFER 0, r0, r1
            EMIT_EVENT 9, r1
            LOAD_CONST r2, 0
            ASSERT r2
            HALT
        "#,
        )
        .unwrap();
        let mut kv = VmKvStore::new();
        let mut scratch = VmScratchpad::new();
        let ctx = VmExecutionContext {
            sender_id: 1,
            timestamp_secs: 100,
            block_height: 1,
            gas_limit: 500,
            args: vec![],
            capabilities: vec![VmAssetCapability {
                asset_id: [1u8; 32],
                max_amount: 500,
                allowed_recipients: vec![42],
                allow_any_recipient: false,
            }],
        };
        assert!(VernamCustomVm::execute_with_scratch(&abort_prog, &ctx, &mut kv, &mut scratch).is_err());
        assert!(scratch.transfers().is_empty());
        assert!(scratch.events().is_empty());
        assert!(scratch.remaining_caps().is_empty());
        assert_eq!(scratch.regs()[0], 0);
        assert!(kv.get(7).is_none());

        // HIGH-07: Write 2,000 keys (spilling well past VM_KV_SMALL_CAP into BTreeMap) then
        // execute 10,000 KV_GET lookups on missing keys -> must complete in milliseconds, not seconds!
        let dos_prog = compile_vernam_script(
            r#"
            LOAD_CONST r0, 0
            LOAD_CONST r1, 2000
            LOAD_CONST r2, 1
        fill:
            KV_PUT_REG r0, r0
            ADD r0, r0, r2
            CMP_LT r3, r0, r1
            JUMP_IF_NONZERO r3, fill
            LOAD_CONST r4, 0
            LOAD_CONST r5, 10000
            LOAD_CONST r6, 999999
        probe:
            KV_GET_REG r7, r6
            ADD r4, r4, r2
            CMP_LT r3, r4, r5
            JUMP_IF_NONZERO r3, probe
            KV_GET r0, 1999
            HALT
        "#,
        )
        .unwrap();
        let mut dos_kv = VmKvStore::new();
        let dos_ctx = VmExecutionContext {
            sender_id: 1,
            timestamp_secs: 1,
            block_height: 1,
            gas_limit: 2_000_000,
            args: vec![],
            capabilities: vec![],
        };
        let t0 = Instant::now();
        let res = VernamCustomVm::execute(&dos_prog, &dos_ctx, &mut dos_kv).expect("O(log N) exec");
        assert_eq!(res.return_value, 1_999);
        // H-05: key 0 received value 0 and is evicted while preserving get_or_zero(0) == 0.
        assert_eq!(dos_kv.len(), 1_999);
        assert_eq!(dos_kv.get_or_zero(0), 0);
        assert!(
            t0.elapsed() < Duration::from_secs(2),
            "KV overlay lookup regressed to quadratic: {:?}",
            t0.elapsed()
        );
    }

    #[test]
    fn test_med07_frozen_registry_authenticated_payload_and_transfer_settlement() {
        let (sender_seed, sender_tree, sender_addr) = make_keypair(0xF1);
        let (_, _, recip_addr) = make_keypair(0xF2);
        let recip_id = vm_account_id_from_address(recip_addr);
        let asset_id = [0x33u8; 32];

        let mut engine = VmSubnetEngine::new("med07-vm", 50_000).unwrap();
        let prog_id = engine
            .deploy_program_fast(
                r#"
                LOAD_ARG r0, 0
                LOAD_ARG r1, 1
                EMIT_TRANSFER 0, r0, r1
                MOV r0, r1
                HALT
            "#,
            )
            .unwrap();

        let subnet_id = crate::sovereign_subnet::SubnetId::from_bytes([0x12; 32]);
        let mut state = VmSubnetState::new();
        state.credit_balance(asset_id, sender_addr, 1_000).unwrap();
        let prev_state = state.to_canonical_bytes();
        let prev_root = compute_stf_state_root(subnet_id, 0, &prev_state);

        let payload = VmBlockPayload::sign_with_options(
            &sender_tree,
            &sender_seed,
            0,
            1,
            subnet_id,
            0,
            prog_id,
            10_000,
            vec![recip_id, 400],
            vec![VmAssetCapability {
                asset_id,
                max_amount: 500,
                allowed_recipients: vec![recip_id],
                allow_any_recipient: false,
            }],
            vec![recip_addr],
            None,
        )
        .unwrap();
        let payload_bytes = payload.to_canonical_bytes().unwrap();

        // 1. Unfrozen engine MUST refuse execute_step (MED-07)
        assert!(engine
            .execute_step(&StfInput {
                subnet_id,
                block_height: 1,
                block_timestamp_secs: 1_000,
                prev_state_root: prev_root,
                prev_state: prev_state.clone(),
                payload: payload_bytes.clone(),
            })
            .is_err());

        // 2. Freeze registry -> post-freeze deployment MUST fail
        engine.freeze_registry();
        assert_eq!(engine.deploy_program_fast("HALT"), Err(VmError::RegistryFrozen));

        // 3. Tampered payload signature MUST be rejected
        let mut tampered = payload.clone();
        tampered.args[1] = 450;
        let tampered_bytes = tampered.to_canonical_bytes().unwrap();
        assert!(engine
            .execute_step(&StfInput {
                subnet_id,
                block_height: 1,
                block_timestamp_secs: 1_000,
                prev_state_root: prev_root,
                prev_state: prev_state.clone(),
                payload: tampered_bytes,
            })
            .is_err());

        // 4. Valid authenticated payload settles VmTransfer directly into isolated system balances!
        let out = engine
            .execute_step(&StfInput {
                subnet_id,
                block_height: 1,
                block_timestamp_secs: 1_000,
                prev_state_root: prev_root,
                prev_state,
                payload: payload_bytes,
            })
            .expect("settled transfer step");
        let settled_state = VmSubnetState::from_canonical_bytes(&out.new_state).unwrap();
        assert_eq!(settled_state.balance_of(&asset_id, sender_addr), 600);
        assert_eq!(settled_state.balance_of(&asset_id, recip_addr), 400);
        assert_eq!(settled_state.nonce_of(sender_tree.address()), 1);
    }

    #[test]
    fn test_r14_c03_c04_h04_h05_isolated_balances_per_program_kv_replay_timestamp_and_eviction() {
        let (alice_seed, alice_tree, alice_addr) = make_keypair(0xE1);
        let asset_id = [0xAAu8; 32];
        let subnet_a = SubnetId::from_bytes([0x11; 32]);
        let subnet_b = SubnetId::from_bytes([0x22; 32]);

        // Pin engine to chain_id = 777
        let mut engine = VmSubnetEngine::new_for_chain("r14-vm", 777, 200_000).unwrap();
        let prog_a = engine
            .deploy_program_fast(
                r#"
                LOAD_ARG r0, 0
                LOAD_ARG r1, 1
                KV_PUT_REG r0, r1
                LOAD_TIMESTAMP r2
                KV_PUT 999, r2
                MOV r0, r2
                HALT
            "#,
            )
            .unwrap();
        let prog_b = engine
            .deploy_program_fast(
                r#"
                LOAD_ARG r0, 0
                KV_GET_REG r1, r0
                KV_PUT_REG r0, r1
                MOV r0, r1
                HALT
            "#,
            )
            .unwrap();
        engine.freeze_registry();

        let mut init_state = VmSubnetState::new();
        init_state.credit_balance(asset_id, alice_addr, 500).unwrap();
        let s0 = init_state.to_canonical_bytes();

        // C-03: Program A attempts to mint u128::MAX via KV_PUT_REG at arbitrary key 42;
        // balances MUST remain completely untouched and Program B's KV MUST stay isolated!
        let p0 = VmBlockPayload::sign(
            &alice_tree,
            &alice_seed,
            0,
            777,
            subnet_a,
            0,
            prog_a,
            50_000,
            vec![42, u128::MAX],
            vec![],
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();
        let out1 = engine
            .execute_step(&StfInput {
                subnet_id: subnet_a,
                block_height: 1,
                block_timestamp_secs: 5_000,
                prev_state_root: compute_stf_state_root(subnet_a, 0, &s0),
                prev_state: s0.clone(),
                payload: p0.clone(),
            })
            .expect("prog_a step");
        let st1 = VmSubnetState::from_canonical_bytes(&out1.new_state).unwrap();
        assert_eq!(st1.balance_of(&asset_id, alice_addr), 500);
        assert_eq!(st1.program_kv(&prog_a).unwrap().get_or_zero(42), u128::MAX);
        // H-04: LOAD_TIMESTAMP recorded consensus input.block_timestamp_secs = 5_000
        assert_eq!(st1.program_kv(&prog_a).unwrap().get_or_zero(999), 5_000);
        // C-03: Program B cannot see Program A's KV key 42!
        assert!(st1.program_kv(&prog_b).is_none());

        // C-04 (1): Replaying exact same payload p0 at block 2 MUST fail (nonce + spent leaf)!
        assert!(engine
            .execute_step(&StfInput {
                subnet_id: subnet_a,
                block_height: 2,
                block_timestamp_secs: 5_010,
                prev_state_root: out1.new_state_root,
                prev_state: out1.new_state.clone(),
                payload: p0.clone(),
            })
            .is_err());

        // C-04 (2): Cross-subnet replay of p0 (signed for subnet_a) on subnet_b MUST fail!
        assert!(engine
            .execute_step(&StfInput {
                subnet_id: subnet_b,
                block_height: 1,
                block_timestamp_secs: 5_000,
                prev_state_root: compute_stf_state_root(subnet_b, 0, &s0),
                prev_state: s0.clone(),
                payload: p0,
            })
            .is_err());

        // C-04 (3): Wrong chain_id (999 != pinned 777) MUST fail!
        let wrong_chain = VmBlockPayload::sign(
            &alice_tree,
            &alice_seed,
            1,
            999,
            subnet_a,
            1,
            prog_b,
            50_000,
            vec![42],
            vec![],
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();
        assert!(engine
            .execute_step(&StfInput {
                subnet_id: subnet_a,
                block_height: 2,
                block_timestamp_secs: 5_010,
                prev_state_root: out1.new_state_root,
                prev_state: out1.new_state.clone(),
                payload: wrong_chain,
            })
            .is_err());

        // C-04 (4): Reusing spent WOTS+ leaf 0 even with next nonce=1 MUST fail!
        let reused_leaf = VmBlockPayload::sign(
            &alice_tree,
            &alice_seed,
            0,
            777,
            subnet_a,
            1,
            prog_b,
            50_000,
            vec![42],
            vec![],
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();
        assert!(engine
            .execute_step(&StfInput {
                subnet_id: subnet_a,
                block_height: 2,
                block_timestamp_secs: 5_010,
                prev_state_root: out1.new_state_root,
                prev_state: out1.new_state.clone(),
                payload: reused_leaf,
            })
            .is_err());

        // H-04: Consensus timestamp regression (4_999 < 5_000) MUST fail!
        let valid_next = VmBlockPayload::sign(
            &alice_tree,
            &alice_seed,
            2,
            777,
            subnet_a,
            1,
            prog_a,
            50_000,
            vec![42, 0], // H-05: writing 0 evicts key 42!
            vec![],
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();
        assert!(engine
            .execute_step(&StfInput {
                subnet_id: subnet_a,
                block_height: 2,
                block_timestamp_secs: 4_999,
                prev_state_root: out1.new_state_root,
                prev_state: out1.new_state.clone(),
                payload: valid_next.clone(),
            })
            .is_err());

        // H-05: Writing 0 to key 42 evicts it from prog_a's KV store cleanly!
        let out2 = engine
            .execute_step(&StfInput {
                subnet_id: subnet_a,
                block_height: 2,
                block_timestamp_secs: 5_010,
                prev_state_root: out1.new_state_root,
                prev_state: out1.new_state,
                payload: valid_next,
            })
            .expect("eviction step");
        let st2 = VmSubnetState::from_canonical_bytes(&out2.new_state).unwrap();
        assert_eq!(st2.nonce_of(alice_addr), 2);
        assert!(st2.program_kv(&prog_a).unwrap().get(42).is_none());
        assert_eq!(st2.program_kv(&prog_a).unwrap().get_or_zero(42), 0);

        // H-05: Direct VmKvStore capacity ceiling recovery via zero-eviction
        let mut full_kv = VmKvStore::new();
        for k in 0..MAX_VM_KV_ENTRIES as u64 {
            full_kv.put(k, 1).unwrap();
        }
        assert!(full_kv.put(999_999, 1).is_err());
        // Writing 0 frees a slot so new key insertion succeeds!
        full_kv.put(0, 0).unwrap();
        assert_eq!(full_kv.len(), MAX_VM_KV_ENTRIES - 1);
        full_kv.put(999_999, 7).unwrap();
        assert_eq!(full_kv.get_or_zero(999_999), 7);
    }

    #[test]
    fn test_r15_crit4_vm_subnet_engine_honest_exit_and_emergency_escape_e2e() {
        use crate::sovereign_subnet::{
            ConsensusProfile, ExecutionEngine, OptimisticStfFraudProof, OptimisticSubnetRollup,
            SignedTurnstileExitProof, SubnetPreset, SubnetStateAnchor, SubnetTurnstileVault,
            compute_exit_withdrawal_leaf, compute_fraud_proof_commitment, compute_stf_payload_hash,
        };

        let (seq_seed, seq_tree, sequencer) = make_keypair(0xD1);
        let (alice_seed, alice_tree, alice) = make_keypair(0xD2);
        let (bob_seed, bob_tree, bob) = make_keypair(0xD3);
        let (_, _, challenger) = make_keypair(0xD4);

        let mut engine = VmSubnetEngine::new_for_chain("r15-vm-e2e", 1, 100_000).unwrap();
        let noop_prog = engine.deploy_program_fast("HALT").unwrap();
        engine.freeze_registry();

        let manifest = SubnetPreset::AiAgentSwarm
            .build_manifest("R15VmRollup", 1, sequencer, 9)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 600,
                sequencer,
            })
            .with_execution(ExecutionEngine::CustomStfAdapter {
                adapter_id: engine.adapter_id().to_owned(),
                max_step_ms: 1_000,
                max_payload_bytes: MAX_STF_PAYLOAD_BYTES,
                deterministic_hash: engine.deterministic_hash(),
            })
            .with_exit_maturity_secs(1_200);

        let mut genesis_vm = VmSubnetState::new();
        genesis_vm
            .credit_balance(*AssetId::VRNM.as_bytes(), alice, 10_000)
            .unwrap();
        genesis_vm
            .credit_balance(*AssetId::VRNM.as_bytes(), bob, 10_000)
            .unwrap();
        let genesis_bytes = genesis_vm.to_canonical_bytes();

        let mut rollup =
            OptimisticSubnetRollup::from_manifest(&manifest, &genesis_bytes, 50_000).unwrap();
        let sid = rollup.subnet_id();
        let mut vault = SubnetTurnstileVault::new();
        vault.register_manifest(&manifest).unwrap();
        vault.deposit(sid, AssetId::VRNM, 20_000).unwrap();

        // Block 1: Alice executes an authenticated VmExitRequest for 4_000 VRNM
        let alice_nullifier = derive_vm_exit_nullifier(sid, alice, 0);
        let p1 = VmBlockPayload::sign_with_options(
            &alice_tree,
            &alice_seed,
            0,
            1,
            sid,
            0,
            noop_prog,
            10_000,
            vec![],
            vec![],
            vec![],
            Some(VmExitRequest::new(
                sid,
                alice,
                0,
                *AssetId::VRNM.as_bytes(),
                alice,
                4_000,
            )),
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();
        let out1 = engine
            .execute_step(&StfInput {
                subnet_id: sid,
                block_height: 1,
                block_timestamp_secs: 1_000,
                prev_state_root: rollup.latest_state_root(),
                prev_state: genesis_bytes,
                payload: p1.clone(),
            })
            .unwrap();
        let a1 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            0,
            1,
            sid,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            out1.new_state_root,
            out1.receipts_root,
            out1.withdrawals_root,
            compute_stf_payload_hash(sid, &p1),
            1_000,
            600,
        )
        .unwrap();
        rollup.submit_anchor(a1, 1_000).unwrap();

        // Block 2: Bob executes an authenticated VmExitRequest for 6_000 VRNM
        let bob_nullifier = derive_vm_exit_nullifier(sid, bob, 0);
        let p2 = VmBlockPayload::sign_with_options(
            &bob_tree,
            &bob_seed,
            0,
            1,
            sid,
            0,
            noop_prog,
            10_000,
            vec![],
            vec![],
            vec![],
            Some(VmExitRequest::new(
                sid,
                bob,
                0,
                *AssetId::VRNM.as_bytes(),
                bob,
                6_000,
            )),
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();
        let out2 = engine
            .execute_step(&StfInput {
                subnet_id: sid,
                block_height: 2,
                block_timestamp_secs: 1_050,
                prev_state_root: rollup.latest_state_root(),
                prev_state: out1.new_state.clone(),
                payload: p2.clone(),
            })
            .unwrap();
        let a2 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            1,
            1,
            sid,
            manifest.crypto_suite,
            2,
            rollup.latest_state_root(),
            out2.new_state_root,
            out2.receipts_root,
            out2.withdrawals_root,
            compute_stf_payload_hash(sid, &p2),
            1_050,
            600,
        )
        .unwrap();
        rollup.submit_anchor(a2, 1_050).unwrap();

        let state2 = VmSubnetState::from_canonical_bytes(&out2.new_state).unwrap();
        assert_eq!(state2.balance_of(AssetId::VRNM.as_bytes(), alice), 6_000);
        assert_eq!(state2.balance_of(AssetId::VRNM.as_bytes(), bob), 4_000);

        let alice_leaf =
            compute_exit_withdrawal_leaf(sid, AssetId::VRNM, alice, 4_000, &alice_nullifier);
        let (wroot2, alice_proof) = state2.build_withdrawal_proof(alice_leaf).unwrap();
        assert_eq!(wroot2, out2.withdrawals_root);

        // Honest Alice exits end-to-end via OptimisticSubnetRollup + SubnetTurnstileVault!
        let alice_exit = SignedTurnstileExitProof::sign(
            &seq_tree,
            &seq_seed,
            2,
            1,
            sid,
            manifest.crypto_suite,
            AssetId::VRNM,
            alice,
            4_000,
            alice_nullifier,
            wroot2,
            alice_proof,
        )
        .unwrap();
        let pending_alice = vault
            .request_exit_with_rollup(&alice_exit, &rollup, 1_100)
            .unwrap();
        let claimed_alice = vault
            .claim_mature_exit(pending_alice.exit_id, 2_301)
            .unwrap();
        assert_eq!(claimed_alice.amount, 4_000);

        // Block 3 (after Block 2 finalized at t > 1_650): sequencer lies -> slashed -> Bob escapes!
        let p3 = VmBlockPayload::sign(
            &alice_tree,
            &alice_seed,
            1,
            1,
            sid,
            1,
            noop_prog,
            10_000,
            vec![],
            vec![],
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();
        let lying_a3 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            3,
            1,
            sid,
            manifest.crypto_suite,
            3,
            rollup.latest_state_root(),
            [0xFA; 32],
            [0xFA; 32],
            [0xFA; 32],
            compute_stf_payload_hash(sid, &p3),
            2_400,
            600,
        )
        .unwrap();
        rollup.submit_anchor(lying_a3.clone(), 2_400).unwrap();
        let salt = [0x55; 32];
        let a3_d = lying_a3.verify_signature(1).unwrap();
        rollup
            .commit_fraud_proof(
                challenger,
                compute_fraud_proof_commitment(challenger, &salt, &a3_d),
                2_410,
            )
            .unwrap();
        let fp3 = OptimisticStfFraudProof {
            anchor: lying_a3,
            prev_state: out2.new_state,
            payload: p3,
            challenger,
            challenger_salt: salt,
        };
        rollup
            .verify_and_slash_fraud_proof(&fp3, &engine, 2_420, Some(&mut vault))
            .unwrap();

        let bob_leaf =
            compute_exit_withdrawal_leaf(sid, AssetId::VRNM, bob, 6_000, &bob_nullifier);
        let (_, bob_proof) = state2.build_withdrawal_proof(bob_leaf).unwrap();
        let bob_escape = vault
            .emergency_withdraw_from_reverted_root(
                sid,
                AssetId::VRNM,
                bob,
                6_000,
                bob_nullifier,
                &bob_proof,
            )
            .expect("VmSubnetEngine honest emergency escape withdrawal must succeed");
        assert_eq!(bob_escape.amount, 6_000);
        vault.verify_containment_invariant().unwrap();
    }

    #[test]
    fn test_r15_high19_med13_low8_compact_auth_pq_balances_and_canonical_kv() {
        // HIGH-19: AccountAuthState handles > 20,000 sequential leaves in O(1) constant space
        // (zero growth beyond old 16,384 cap!) and rejects every replayed or out-of-order dup leaf.
        let mut auth = AccountAuthState::default();
        for leaf in 0u32..20_000 {
            auth.check_and_mark_leaf(leaf).unwrap();
        }
        assert_eq!(auth.leaf_hwm, 20_000);
        assert_eq!(auth.leaf_window, 0);
        assert!(auth.check_and_mark_leaf(0).is_err());
        assert!(auth.check_and_mark_leaf(19_999).is_err());
        // Out-of-order within window then backfill compacts hwm cleanly
        auth.check_and_mark_leaf(20_002).unwrap();
        assert!(auth.check_and_mark_leaf(20_002).is_err());
        auth.check_and_mark_leaf(20_000).unwrap();
        auth.check_and_mark_leaf(20_001).unwrap();
        assert_eq!(auth.leaf_hwm, 20_003);
        assert_eq!(auth.leaf_window, 0);

        // HIGH-19: Unfunded throwaway sender rejected when `with_min_sender_balance` is configured!
        let (spam_seed, spam_tree, _) = make_keypair(0xD5);
        let asset = [0x77u8; 32];
        let mut gated_engine = VmSubnetEngine::new_for_chain("gated", 1, 50_000)
            .unwrap()
            .with_min_sender_balance(asset, 100);
        let prog = gated_engine.deploy_program_fast("HALT").unwrap();
        gated_engine.freeze_registry();
        let sid = SubnetId::from_bytes([0x31; 32]);
        let spam_pl = VmBlockPayload::sign(
            &spam_tree,
            &spam_seed,
            0,
            1,
            sid,
            0,
            prog,
            10_000,
            vec![],
            vec![],
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();
        assert!(gated_engine
            .execute_step(&StfInput {
                subnet_id: sid,
                block_height: 1,
                block_timestamp_secs: 100,
                prev_state_root: compute_stf_state_root(sid, 0, &[]),
                prev_state: vec![],
                payload: spam_pl,
            })
            .is_err());

        // MED-13: Two distinct 32-byte VernamAddresses with IDENTICAL lower 128 bits remain
        // 100% isolated in VmSubnetState::balances!
        let mut raw_a = [0x11u8; 32];
        let mut raw_b = [0x11u8; 32];
        raw_a[31] = 0x01;
        raw_b[31] = 0x02;
        let addr_a = VernamAddress::from_bytes(raw_a);
        let addr_b = VernamAddress::from_bytes(raw_b);
        assert_eq!(
            vm_account_id_from_address(addr_a),
            vm_account_id_from_address(addr_b)
        );
        let mut st = VmSubnetState::new();
        st.credit_balance(asset, addr_a, 1_000).unwrap();
        st.credit_balance(asset, addr_b, 2_500).unwrap();
        assert_eq!(st.balance_of(&asset, addr_a), 1_000);
        assert_eq!(st.balance_of(&asset, addr_b), 2_500);
        let dec = VmSubnetState::from_canonical_bytes(&st.to_canonical_bytes()).unwrap();
        assert_eq!(dec.balance_of(&asset, addr_a), 1_000);
        assert_eq!(dec.balance_of(&asset, addr_b), 2_500);

        // LOW-8: VmKvStore::from_canonical_bytes MUST reject zero values to prevent state-root malleability!
        let mut bad_kv_bytes = Vec::new();
        bad_kv_bytes.extend_from_slice(&VM_KV_MAGIC);
        bad_kv_bytes.extend_from_slice(&1u32.to_le_bytes());
        bad_kv_bytes.extend_from_slice(&42u64.to_le_bytes());
        bad_kv_bytes.extend_from_slice(&0u128.to_le_bytes());
        assert!(matches!(
            VmKvStore::from_canonical_bytes(&bad_kv_bytes),
            Err(VmError::InvalidEncoding(_))
        ));
    }

    #[test]
    fn test_r16_h08_l01_deterministic_exit_nullifier_blocks_frontrun_and_noop_kv_zero() {
        // H-08: An attacker observing Alice's 100_000-vern exit nullifier CANNOT submit a 1-vern
        // front-run exit carrying Alice's nullifier on L2 to burn her L1 withdrawal slot!
        let (alice_seed, alice_tree, alice) = make_keypair(0xE1);
        let (mallory_seed, mallory_tree, mallory) = make_keypair(0xE2);

        let mut engine = VmSubnetEngine::new_for_chain("h08-test", 1, 50_000).unwrap();
        let noop_prog = engine.deploy_program_fast("HALT").unwrap();
        engine.freeze_registry();

        let sid = SubnetId::from_bytes([0xE3; 32]);
        let mut genesis = VmSubnetState::new();
        genesis
            .credit_balance(*AssetId::VRNM.as_bytes(), alice, 100_000)
            .unwrap();
        genesis
            .credit_balance(*AssetId::VRNM.as_bytes(), mallory, 1_000)
            .unwrap();
        let genesis_bytes = genesis.to_canonical_bytes();

        let alice_nullifier = derive_vm_exit_nullifier(sid, alice, 0);
        let mallory_nullifier = derive_vm_exit_nullifier(sid, mallory, 0);
        assert_ne!(alice_nullifier, mallory_nullifier);

        // Mallory attempts a 1-vern front-run exit carrying Alice's nullifier -> MUST REJECT!
        let mallory_frontrun = VmBlockPayload::sign_with_options(
            &mallory_tree,
            &mallory_seed,
            0,
            1,
            sid,
            0,
            noop_prog,
            10_000,
            vec![],
            vec![],
            vec![],
            Some(VmExitRequest {
                asset_id: *AssetId::VRNM.as_bytes(),
                recipient: mallory,
                amount: 1,
                nullifier: alice_nullifier,
            }),
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();

        let frontrun_err = engine
            .execute_step(&StfInput {
                subnet_id: sid,
                block_height: 1,
                block_timestamp_secs: 1_000,
                prev_state_root: compute_stf_state_root(sid, 0, &genesis_bytes),
                prev_state: genesis_bytes.clone(),
                payload: mallory_frontrun,
            })
            .expect_err("H-08: 1-vern front-run copying victim nullifier MUST be rejected");
        assert!(frontrun_err.to_string().contains("nullifier mismatch"));

        // Honest Alice succeeds with her deterministic nullifier.
        let alice_payload = VmBlockPayload::sign_with_options(
            &alice_tree,
            &alice_seed,
            0,
            1,
            sid,
            0,
            noop_prog,
            10_000,
            vec![],
            vec![],
            vec![],
            Some(VmExitRequest::new(
                sid,
                alice,
                0,
                *AssetId::VRNM.as_bytes(),
                alice,
                100_000,
            )),
        )
        .unwrap()
        .to_canonical_bytes()
        .unwrap();
        let out = engine
            .execute_step(&StfInput {
                subnet_id: sid,
                block_height: 1,
                block_timestamp_secs: 1_000,
                prev_state_root: compute_stf_state_root(sid, 0, &genesis_bytes),
                prev_state: genesis_bytes,
                payload: alice_payload,
            })
            .expect("honest deterministic VmExitRequest must succeed");
        let st = VmSubnetState::from_canonical_bytes(&out.new_state).unwrap();
        let leaf = compute_exit_withdrawal_leaf(sid, AssetId::VRNM, alice, 100_000, &alice_nullifier);
        assert!(st.build_withdrawal_proof(leaf).is_ok());

        // L-01: No-op zero KV writes to absent keys must NOT bloat kv_large or inflate kv_writes_committed.
        let prog = compile_vernam_script("KV_PUT 1, r0\nKV_PUT 2, r0\nKV_PUT 3, r0\nHALT").unwrap();
        let mut kv = VmKvStore::new();
        let ctx = VmExecutionContext {
            sender_id: 1,
            timestamp_secs: 100,
            block_height: 1,
            gas_limit: 10_000,
            args: vec![],
            capabilities: vec![],
        };
        let mut scratch = VmScratchpad::new();
        let res = VernamCustomVm::execute_with_scratch(&prog, &ctx, &mut kv, &mut scratch).unwrap();
        assert_eq!(res.kv_writes_committed, 0);
        assert!(kv.is_empty());
    }
}
