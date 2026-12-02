//! `#![no_std]`, `#![forbid(unsafe_code)]`, zero-heap static budget validator for
//! Vernam's Confidential IT-MPC Arithmetic Circuit VM.

pub const MAX_CIRCUIT_REGS: usize = 256;
pub const MAX_CIRCUIT_OPS: usize = 2_048;
pub const MAX_STATE_KEYS: usize = 256;
pub const MAX_RANGE_BITS: usize = 64;
pub const FEE_PER_TRIPLE_VERN: u64 = 1_000;
pub const FEE_PER_STATE_WRITE_VERN: u64 = 500;
pub const BASE_CIRCUIT_FEE_VERN: u64 = 100;
pub const FEE_PER_OP_VERN: u64 = 10;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelCircuitOpKind {
    LoadState,
    StoreState,
    LoadInput,
    LoadConst,
    Add,
    Sub,
    MulConst,
    Mul,
    Square,
    Mux,
    AssertZero,
    AssertBool,
    AssertRangeBits { bit_width: u8 },
    RevealOutput,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CircuitValidationError {
    EmptyCircuit,
    ZeroRegisters,
    TooManyOps,
    TooManyRegisters,
    TooManyInputs,
    TooManyStateWrites,
    InvalidRangeBitWidth,
    ArithmeticOverflow,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CircuitBudget {
    pub total_ops: usize,
    pub beaver_triples: usize,
    pub beaver_squares: usize,
    pub state_writes: usize,
    pub revealed_outputs: usize,
    pub fee_vern: u64,
}

impl CircuitBudget {
    #[inline]
    pub const fn total_beaver_consumptions(&self) -> Option<usize> {
        self.beaver_triples.checked_add(self.beaver_squares)
    }
}

pub fn validate_circuit_budget(
    ops: &[KernelCircuitOpKind],
    num_regs: usize,
    num_inputs: usize,
) -> Result<CircuitBudget, CircuitValidationError> {
    if ops.is_empty() {
        return Err(CircuitValidationError::EmptyCircuit);
    }
    if ops.len() > MAX_CIRCUIT_OPS {
        return Err(CircuitValidationError::TooManyOps);
    }
    if num_regs == 0 {
        return Err(CircuitValidationError::ZeroRegisters);
    }
    if num_regs > MAX_CIRCUIT_REGS {
        return Err(CircuitValidationError::TooManyRegisters);
    }
    if num_inputs > MAX_CIRCUIT_REGS {
        return Err(CircuitValidationError::TooManyInputs);
    }

    let mut beaver_triples = 0usize;
    let mut beaver_squares = 0usize;
    let mut state_writes = 0usize;
    let mut revealed_outputs = 0usize;
    let mut has_assertion = false;

    let mut idx = 0usize;
    while idx < ops.len() {
        match ops[idx] {
            KernelCircuitOpKind::LoadState
            | KernelCircuitOpKind::LoadInput
            | KernelCircuitOpKind::LoadConst
            | KernelCircuitOpKind::Add
            | KernelCircuitOpKind::Sub
            | KernelCircuitOpKind::MulConst => {}
            KernelCircuitOpKind::StoreState => {
                state_writes = state_writes
                    .checked_add(1)
                    .ok_or(CircuitValidationError::ArithmeticOverflow)?;
                if state_writes > MAX_STATE_KEYS {
                    return Err(CircuitValidationError::TooManyStateWrites);
                }
            }
            KernelCircuitOpKind::Mul => {
                beaver_triples = beaver_triples
                    .checked_add(1)
                    .ok_or(CircuitValidationError::ArithmeticOverflow)?;
            }
            KernelCircuitOpKind::Square => {
                beaver_squares = beaver_squares
                    .checked_add(1)
                    .ok_or(CircuitValidationError::ArithmeticOverflow)?;
            }
            KernelCircuitOpKind::Mux => {
                beaver_triples = beaver_triples
                    .checked_add(1)
                    .ok_or(CircuitValidationError::ArithmeticOverflow)?;
                beaver_squares = beaver_squares
                    .checked_add(1)
                    .ok_or(CircuitValidationError::ArithmeticOverflow)?;
                has_assertion = true;
            }
            KernelCircuitOpKind::AssertZero => {
                has_assertion = true;
            }
            KernelCircuitOpKind::AssertBool => {
                beaver_squares = beaver_squares
                    .checked_add(1)
                    .ok_or(CircuitValidationError::ArithmeticOverflow)?;
                has_assertion = true;
            }
            KernelCircuitOpKind::AssertRangeBits { bit_width } => {
                let width = bit_width as usize;
                if width == 0 || width > MAX_RANGE_BITS {
                    return Err(CircuitValidationError::InvalidRangeBitWidth);
                }
                beaver_squares = beaver_squares
                    .checked_add(width)
                    .ok_or(CircuitValidationError::ArithmeticOverflow)?;
                has_assertion = true;
            }
            KernelCircuitOpKind::RevealOutput => {
                revealed_outputs = revealed_outputs
                    .checked_add(1)
                    .ok_or(CircuitValidationError::ArithmeticOverflow)?;
            }
        }
        idx += 1;
    }

    if has_assertion {
        beaver_triples = beaver_triples
            .checked_add(1)
            .ok_or(CircuitValidationError::ArithmeticOverflow)?;
    }

    let total_beaver = beaver_triples
        .checked_add(beaver_squares)
        .ok_or(CircuitValidationError::ArithmeticOverflow)?;
    let total_beaver_u64 =
        u64::try_from(total_beaver).map_err(|_| CircuitValidationError::ArithmeticOverflow)?;
    let state_writes_u64 =
        u64::try_from(state_writes).map_err(|_| CircuitValidationError::ArithmeticOverflow)?;
    let ops_u64 =
        u64::try_from(ops.len()).map_err(|_| CircuitValidationError::ArithmeticOverflow)?;

    let ops_fee = ops_u64
        .checked_mul(FEE_PER_OP_VERN)
        .ok_or(CircuitValidationError::ArithmeticOverflow)?;
    let triple_fee = total_beaver_u64
        .checked_mul(FEE_PER_TRIPLE_VERN)
        .ok_or(CircuitValidationError::ArithmeticOverflow)?;
    let write_fee = state_writes_u64
        .checked_mul(FEE_PER_STATE_WRITE_VERN)
        .ok_or(CircuitValidationError::ArithmeticOverflow)?;
    let fee_vern = BASE_CIRCUIT_FEE_VERN
        .checked_add(ops_fee)
        .and_then(|v| v.checked_add(triple_fee))
        .and_then(|v| v.checked_add(write_fee))
        .ok_or(CircuitValidationError::ArithmeticOverflow)?;

    Ok(CircuitBudget {
        total_ops: ops.len(),
        beaver_triples,
        beaver_squares,
        state_writes,
        revealed_outputs,
        fee_vern,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_circuit_budget_exact() {
        let ops = [
            KernelCircuitOpKind::LoadState,
            KernelCircuitOpKind::Mul,
            KernelCircuitOpKind::AssertRangeBits { bit_width: 8 },
            KernelCircuitOpKind::StoreState,
            KernelCircuitOpKind::RevealOutput,
        ];
        let b = validate_circuit_budget(&ops, 16, 4).unwrap();
        assert_eq!(b.beaver_triples, 2);
        assert_eq!(b.beaver_squares, 8);
        assert_eq!(b.state_writes, 1);
        assert_eq!(b.revealed_outputs, 1);
    }
}
