/-!
# VernamKernel.Constants

Single-source canonical kernel constants aligned bit-for-bit with
`formal/spec_constants.json` and `vernam-kernel/src/`.
-/

namespace VernamKernel

-- Field F_(2^127 - 1) constants
def PRIME_P_BITS : Nat := 127
def PRIME_P : Nat := 2 ^ 127 - 1
def PRATT_PRIMITIVE_ROOT : Nat := 43
def MASK_52 : Nat := 2 ^ 52 - 1
def MASK_23 : Nat := 2 ^ 23 - 1
def U64_MAX : Nat := 2 ^ 64 - 1
def U128_MOD : Nat := 2 ^ 128

-- Supply and tokenomics constants (aligned with vernam-kernel/src/supply.rs)
def VERN_PER_VRNM : Nat := 100000000
def MAX_SUPPLY : Nat := 21000000 * VERN_PER_VRNM
def INITIAL_EMISSION_REFERENCE : Nat := MAX_SUPPLY
def EPOCHS_PER_HALVING : Nat := 210000
def INITIAL_EPOCH_REWARD : Nat := 50 * VERN_PER_VRNM
def TAIL_EMISSION_FLOOR : Nat := 50000000
def SMOOTH_DECAY_SHIFT : Nat := 14
def SMOOTH_DECAY_Q60_SCALE : Nat := 2 ^ 60
def SMOOTH_DECAY_Q60_STEP : Nat :=
  SMOOTH_DECAY_Q60_SCALE - SMOOTH_DECAY_Q60_SCALE / 2 ^ SMOOTH_DECAY_SHIFT
def SMOOTH_TAIL_REACHED_EPOCH : Nat := 80000
def BPS_DENOMINATOR : Nat := 10000
def FEE_BURN_BPS : Nat := 2000
def DEFAULT_FEE_BURN_BPS : Nat := FEE_BURN_BPS

-- Turnstile constants (Blueprint v3 Section 6.1)
def MAX_ACTIVE_POOLS : Nat := 4
def EPOCH_WITHDRAW_VELOCITY_DIVISOR : Nat := 10
def MIN_EPOCH_WITHDRAW_FLOOR : Nat := 100000000000

-- OTS sliding window constants (Blueprint v3 Section 4.1)
def MAX_OTS_JUMP : Nat := 64
def OTS_WINDOW_BITS : Nat := 64

-- BFT and BGW constants (vernam-kernel/src/bft_sm.rs, shamir.rs)
def MIN_BFT_COMMITTEE_SIZE : Nat := 4
def MAX_COMMITTEE : Nat := 32

-- SPDZ constants (vernam-kernel/src/spdz.rs, Blueprint v3 Section 2.3)
def DEFAULT_SPDZ_RANGE_BITS : Nat := 52
def MAX_SPDZ_RANGE_BITS : Nat := 64
def MAX_SPIN_ITERS : Nat := 64

-- Circuit budget constants (vernam-kernel/src/circuit.rs)
def MAX_CIRCUIT_REGS : Nat := 256
def MAX_CIRCUIT_OPS : Nat := 2048
def MAX_STATE_KEYS : Nat := 256
def MAX_RANGE_BITS : Nat := 64
def FEE_PER_TRIPLE_VERN : Nat := 1000
def FEE_PER_STATE_WRITE_VERN : Nat := 500
def BASE_CIRCUIT_FEE_VERN : Nat := 100
def FEE_PER_OP_VERN : Nat := 10

-- Certified randomness constants
def CHSH_CLASSICAL_BOUND : Nat := 2
def CHSH_MARGIN_SCALE : Nat := 1000000
def CHSH_DEFAULT_MARGIN_NUM : Nat := 10000

-- CommitGate economic spam-prevention constants
def MIN_BASE_FEE_VERN : Nat := 100
def ACCOUNT_CREATION_RESERVE_VERN : Nat := 1000000

theorem prime_p_value : PRIME_P = 170141183460469231731687303715884105727 := rfl
theorem max_supply_value : MAX_SUPPLY = 2100000000000000 := rfl
theorem smooth_decay_q60_step_value :
    SMOOTH_DECAY_Q60_STEP = 1152851135862669312 := rfl

end VernamKernel
