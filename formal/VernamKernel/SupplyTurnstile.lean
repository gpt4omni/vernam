import VernamKernel.Constants
import VernamKernel.Field127

/-!
# VernamKernel.SupplyTurnstile

Machine-checked formalization of VRNM tokenomics, Q60 smooth continuous decay,
perpetual tail emission floor, permanent 20% fee burn, global conservation,
unbounded `DrainingPoolsMerkleMap` Ironwood turnstile invariants, and
zero-privacy-loss epoch-boundary SPDZ conservation audit.

Aligned bit-for-bit with `vernam-kernel/src/supply.rs`,
`vernam-kernel/src/state_transition.rs`, and Blueprint v3 Section 6.1.
-/

namespace VernamKernel.SupplyTurnstile

open VernamKernel
open VernamKernel.Field127

-- ============================================================================
-- 1. Q60 Smooth Continuous Decay & Perpetual Tail Emission Floor
-- ============================================================================

/-- Fixed-point Q60 multiplication `(a * b) >> 60`. -/
def q60Mul (a b : Nat) : Nat :=
  (a * b) / SMOOTH_DECAY_Q60_SCALE

theorem q60Mul_mono_left {a1 a2 b : Nat} (h : a1 ≤ a2) : q60Mul a1 b ≤ q60Mul a2 b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right b h)

theorem q60Mul_le_left {a b : Nat} (hb : b ≤ SMOOTH_DECAY_Q60_SCALE) : q60Mul a b ≤ a := by
  unfold q60Mul
  have h1 : a * b ≤ a * SMOOTH_DECAY_Q60_SCALE := Nat.mul_le_mul_left a hb
  have h2 := Nat.div_le_div_right (c := SMOOTH_DECAY_Q60_SCALE) h1
  rwa [Nat.mul_div_cancel a (by decide : 0 < SMOOTH_DECAY_Q60_SCALE)] at h2

/-- Binary exponentiation loop matching `vernam-kernel/src/supply.rs::smooth_decay_factor_q60`. -/
def q60PowLoop : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, exp =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then q60Mul acc base else acc
      q60PowLoop fuel acc' (q60Mul base base) (exp / 2)

/-- Deterministic Q60 decay factor `(1 - 2^-14)^epoch` (exact Rust parity). -/
def smoothDecayFactorQ60 (epoch : Nat) : Nat :=
  if epoch == 0 then SMOOTH_DECAY_Q60_SCALE
  else if epoch ≥ SMOOTH_TAIL_REACHED_EPOCH then 0
  else q60PowLoop 18 SMOOTH_DECAY_Q60_SCALE SMOOTH_DECAY_Q60_STEP epoch

/-- Exact smooth continuous decay epoch reward with permanent `TAIL_EMISSION_FLOOR`. -/
def smoothEpochReward (epoch : Nat) : Nat :=
  if epoch == 0 then INITIAL_EPOCH_REWARD
  else if epoch ≥ SMOOTH_TAIL_REACHED_EPOCH then TAIL_EMISSION_FLOOR
  else
    let factor := smoothDecayFactorQ60 epoch
    let decayed := (INITIAL_EPOCH_REWARD * factor) / SMOOTH_DECAY_Q60_SCALE
    if decayed < TAIL_EMISSION_FLOOR then TAIL_EMISSION_FLOOR else decayed

/-- Upper bound on cumulative minted supply at `epoch` (matching `supply.rs`). -/
def maxCumulativeSupplyAtEpoch (epoch : Nat) : Nat :=
  if epoch < SMOOTH_TAIL_REACHED_EPOCH then
    MAX_SUPPLY
  else
    let tailEpochs := (epoch - SMOOTH_TAIL_REACHED_EPOCH) + 1
    MAX_SUPPLY + tailEpochs * TAIL_EMISSION_FLOOR

theorem max_cumulative_supply_monotone {e1 e2 : Nat} (h : e1 ≤ e2) :
    maxCumulativeSupplyAtEpoch e1 ≤ maxCumulativeSupplyAtEpoch e2 := by
  unfold maxCumulativeSupplyAtEpoch
  split <;> split
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _
  · omega
  · have hsub : e1 - SMOOTH_TAIL_REACHED_EPOCH + 1 ≤ e2 - SMOOTH_TAIL_REACHED_EPOCH + 1 := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right TAIL_EMISSION_FLOOR hsub) MAX_SUPPLY

/-- Squaring sequence `B_j = (1 - 2^-14)^(2^j)` in Q60. -/
def q60Base : Nat → Nat
  | 0 => SMOOTH_DECAY_Q60_STEP
  | j + 1 => q60Mul (q60Base j) (q60Base j)

/-- Cumulative trailing-1s product `F_j = prod_{i < j} B_i` in Q60. -/
def q60Trail : Nat → Nat
  | 0 => SMOOTH_DECAY_Q60_SCALE
  | j + 1 => q60Mul (q60Trail j) (q60Base j)

private theorem q60Base_le_scale : ∀ j, q60Base j ≤ SMOOTH_DECAY_Q60_SCALE
  | 0 => by decide
  | j + 1 =>
    Nat.le_trans (q60Mul_le_left (q60Base_le_scale j)) (q60Base_le_scale j)

private theorem q60Base_le_trail_17 : ∀ j, j < 18 → q60Base j ≤ q60Trail j := by
  intro j hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | 11 => decide
  | 12 => decide
  | 13 => decide
  | 14 => decide
  | 15 => decide
  | 16 => decide
  | 17 => decide
  | n + 18 => omega

private theorem q60PowLoop_mono_acc : ∀ (fuel acc1 acc2 base exp : Nat),
    acc1 ≤ acc2 →
    q60PowLoop fuel acc1 base exp ≤ q60PowLoop fuel acc2 base exp
  | 0, _, _, _, _, h => h
  | fuel + 1, acc1, acc2, base, exp, h => by
    unfold q60PowLoop
    by_cases he : exp = 0
    · simp [he, h]
    · have hb : (exp == 0) = false := beq_false_of_ne he
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        exact q60PowLoop_mono_acc fuel _ _ _ _ (q60Mul_mono_left h)
      · have hbf : (exp % 2 == 1) = false := by
          have : exp % 2 = 0 := by omega
          rw [this]; decide
        rw [hbf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact q60PowLoop_mono_acc fuel _ _ _ _ h

private theorem q60PowLoop_le_acc : ∀ (fuel acc base exp : Nat),
    base ≤ SMOOTH_DECAY_Q60_SCALE →
    q60PowLoop fuel acc base exp ≤ acc
  | 0, _, _, _, _ => Nat.le_refl _
  | fuel + 1, acc, base, exp, hb => by
    unfold q60PowLoop
    by_cases he : exp = 0
    · simp [he]
    · have hbf : (exp == 0) = false := beq_false_of_ne he
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hb2 : q60Mul base base ≤ SMOOTH_DECAY_Q60_SCALE :=
        Nat.le_trans (q60Mul_le_left hb) hb
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        exact Nat.le_trans (q60PowLoop_le_acc fuel _ _ _ hb2) (q60Mul_le_left hb)
      · have hodd_f : (exp % 2 == 1) = false := by
          have : exp % 2 = 0 := by omega
          rw [this]; decide
        rw [hodd_f]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact q60PowLoop_le_acc fuel _ _ _ hb2

private theorem q60PowLoop_succ_le : ∀ (fuel j e : Nat),
    j + fuel ≤ 18 → e + 1 < 2 ^ fuel →
    q60PowLoop fuel SMOOTH_DECAY_Q60_SCALE (q60Base j) (e + 1) ≤
    q60PowLoop fuel (q60Trail j) (q60Base j) e := by
  intro fuel
  induction fuel with
  | zero => intro j e _ he; omega
  | succ k ih =>
    intro j e hjk he
    have hj18 : j < 18 := by omega
    have hsucc_ne : (e + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero e)
    by_cases he0 : e = 0
    · subst he0
      unfold q60PowLoop
      simp only [beq_self_eq_true, ↓reduceIte, hsucc_ne, Bool.false_eq_true]
      have hmul : q60Mul SMOOTH_DECAY_Q60_SCALE (q60Base j) = q60Base j := by
        unfold q60Mul
        rw [Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < SMOOTH_DECAY_Q60_SCALE)]
      rw [hmul]
      have hdiv0 : (0 + 1 : Nat) / 2 = 0 := rfl
      rw [hdiv0]
      have hzero : q60PowLoop k (q60Base j) (q60Mul (q60Base j) (q60Base j)) 0 = q60Base j := by
        cases k with
        | zero => rfl
        | succ _ => simp [q60PowLoop]
      rw [hzero]
      exact q60Base_le_trail_17 j hj18
    · have he_ne : (e == 0) = false := beq_false_of_ne he0
      unfold q60PowLoop
      rw [hsucc_ne, he_ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases heven : e % 2 = 0
      · have he_odd_f : (e % 2 == 1) = false := by rw [heven]; decide
        have hs_odd_t : ((e + 1) % 2 == 1) = true := by
          have : (e + 1) % 2 = 1 := by omega
          rw [this]; decide
        rw [he_odd_f, hs_odd_t]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hdiv : (e + 1) / 2 = e / 2 := by omega
        rw [hdiv]
        have hmul : q60Mul SMOOTH_DECAY_Q60_SCALE (q60Base j) = q60Base j := by
          unfold q60Mul
          rw [Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < SMOOTH_DECAY_Q60_SCALE)]
        rw [hmul]
        exact q60PowLoop_mono_acc k (q60Base j) (q60Trail j) _ (e / 2)
          (q60Base_le_trail_17 j hj18)
      · have he_odd : e % 2 = 1 := by omega
        have he_odd_t : (e % 2 == 1) = true := by rw [he_odd]; decide
        have hs_odd_f : ((e + 1) % 2 == 1) = false := by
          have : (e + 1) % 2 = 0 := by omega
          rw [this]; decide
        rw [he_odd_t, hs_odd_f]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hdiv : (e + 1) / 2 = e / 2 + 1 := by omega
        rw [hdiv]
        change q60PowLoop k SMOOTH_DECAY_Q60_SCALE (q60Base (j + 1)) (e / 2 + 1) ≤
          q60PowLoop k (q60Trail (j + 1)) (q60Base (j + 1)) (e / 2)
        have hlt_half : e / 2 + 1 < 2 ^ k := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        exact ih (j + 1) (e / 2) (by omega) hlt_half

theorem smoothDecayFactorQ60_le_scale (e : Nat) :
    smoothDecayFactorQ60 e ≤ SMOOTH_DECAY_Q60_SCALE := by
  unfold smoothDecayFactorQ60
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.zero_le _
    · exact q60PowLoop_le_acc 18 SMOOTH_DECAY_Q60_SCALE SMOOTH_DECAY_Q60_STEP e (by decide)

theorem smoothDecayFactorQ60_antitone_step (e : Nat) :
    smoothDecayFactorQ60 (e + 1) ≤ smoothDecayFactorQ60 e := by
  unfold smoothDecayFactorQ60
  by_cases h0 : e = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    have h1 : (1 == 0) = false := by decide
    have h2 : ¬(1 ≥ SMOOTH_TAIL_REACHED_EPOCH) := by decide
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte, h2]
    exact q60PowLoop_le_acc 18 SMOOTH_DECAY_Q60_SCALE SMOOTH_DECAY_Q60_STEP 1 (by decide)
  · have he_ne : (e == 0) = false := beq_false_of_ne h0
    have hs_ne : (e + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero e)
    rw [he_ne, hs_ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases htail : e + 1 ≥ SMOOTH_TAIL_REACHED_EPOCH
    · simp only [htail, ↓reduceIte]
      exact Nat.zero_le _
    · have hetail : ¬(e ≥ SMOOTH_TAIL_REACHED_EPOCH) := by omega
      simp only [htail, hetail, ↓reduceIte]
      have hlt : e + 1 < 2 ^ 18 := by
        unfold SMOOTH_TAIL_REACHED_EPOCH at htail
        omega
      exact q60PowLoop_succ_le 18 0 e (by omega) hlt

theorem smoothEpochReward_antitone_step (e : Nat) :
    smoothEpochReward (e + 1) ≤ smoothEpochReward e := by
  have hfac := smoothDecayFactorQ60_antitone_step e
  have hmul : (INITIAL_EPOCH_REWARD * smoothDecayFactorQ60 (e + 1)) / SMOOTH_DECAY_Q60_SCALE ≤
      (INITIAL_EPOCH_REWARD * smoothDecayFactorQ60 e) / SMOOTH_DECAY_Q60_SCALE :=
    Nat.div_le_div_right (Nat.mul_le_mul_left INITIAL_EPOCH_REWARD hfac)
  unfold smoothEpochReward
  by_cases h0 : e = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    have hs : (1 == 0) = false := by decide
    have ht : ¬(1 ≥ SMOOTH_TAIL_REACHED_EPOCH) := by decide
    rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte, ht]
    have hfac1 : smoothDecayFactorQ60 1 ≤ SMOOTH_DECAY_Q60_SCALE := smoothDecayFactorQ60_le_scale 1
    have hdec : (INITIAL_EPOCH_REWARD * smoothDecayFactorQ60 1) / SMOOTH_DECAY_Q60_SCALE ≤
        INITIAL_EPOCH_REWARD := by
      have := Nat.div_le_div_right (c := SMOOTH_DECAY_Q60_SCALE)
        (Nat.mul_le_mul_left INITIAL_EPOCH_REWARD hfac1)
      rwa [Nat.mul_div_cancel INITIAL_EPOCH_REWARD (by decide : 0 < SMOOTH_DECAY_Q60_SCALE)] at this
    split
    · decide
    · exact hdec
  · have he_ne : (e == 0) = false := beq_false_of_ne h0
    have hs_ne : (e + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero e)
    rw [he_ne, hs_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : e + 1 ≥ SMOOTH_TAIL_REACHED_EPOCH
    · simp only [ht1, ↓reduceIte]
      by_cases ht0 : e ≥ SMOOTH_TAIL_REACHED_EPOCH
      · simp only [ht0, ↓reduceIte]; exact Nat.le_refl _
      · simp only [ht0, ↓reduceIte]
        split <;> omega
    · have ht0 : ¬(e ≥ SMOOTH_TAIL_REACHED_EPOCH) := by omega
      simp only [ht1, ht0, ↓reduceIte]
      split <;> split <;> omega

/-- Complete monotonicity and floor/ceiling theorem for VRNM smooth decay emission. -/
theorem smooth_decay_monotone_and_floored :
    (∀ e1 e2, e1 ≤ e2 → smoothEpochReward e2 ≤ smoothEpochReward e1) ∧
    (∀ e, TAIL_EMISSION_FLOOR ≤ smoothEpochReward e ∧ smoothEpochReward e ≤ INITIAL_EPOCH_REWARD) ∧
    (∀ e, e ≥ SMOOTH_TAIL_REACHED_EPOCH → smoothEpochReward e = TAIL_EMISSION_FLOOR) := by
  have hmono : ∀ e1 e2, e1 ≤ e2 → smoothEpochReward e2 ≤ smoothEpochReward e1 := by
    intro e1 e2 hle
    induction hle with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans (smoothEpochReward_antitone_step _) ih
  refine ⟨hmono, ?_, ?_⟩
  · intro e
    refine ⟨?_, ?_⟩
    · unfold smoothEpochReward
      split
      · decide
      · split
        · exact Nat.le_refl _
        · dsimp only; split <;> omega
    · have h0 := hmono 0 e (Nat.zero_le e)
      have hr0 : smoothEpochReward 0 = INITIAL_EPOCH_REWARD := rfl
      rwa [hr0] at h0
  · intro e he
    unfold smoothEpochReward
    have hne : (e == 0) = false := beq_false_of_ne (by unfold SMOOTH_TAIL_REACHED_EPOCH at he; omega)
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, he]

-- ============================================================================
-- 2. Exact Permanent 20% Fee Burn Conservation
-- ============================================================================

/-- Split transaction fee into `(burned, validatorShare)` using 20%/80% (`2000 / 10000` bps). -/
def splitFeeBurn (feeAmount : Nat) : Nat × Nat :=
  let burned := (feeAmount * FEE_BURN_BPS) / BPS_DENOMINATOR
  (burned, feeAmount - burned)

theorem fee_burn_exact_conservation (feeAmount : Nat) :
    let (burned, validatorShare) := splitFeeBurn feeAmount
    burned + validatorShare = feeAmount ∧
    burned ≤ feeAmount ∧
    5 * burned ≤ feeAmount ∧
    feeAmount < 5 * (burned + 1) := by
  unfold splitFeeBurn FEE_BURN_BPS BPS_DENOMINATOR
  dsimp only
  omega

-- ============================================================================
-- 3. SupplyLedger, Unbounded DrainingPoolsMerkleMap & Ironwood Turnstile
-- ============================================================================

structure SupplyLedger where
  totalMinted : Nat
  circulatingSupply : Nat
  totalBurned : Nat
  totalBonded : Nat
  liquidSupply : Nat
  lastMintedEpoch : Option Nat
  deriving Repr, DecidableEq

def SupplyLedger.genesis : SupplyLedger :=
  { totalMinted := 0
    circulatingSupply := 0
    totalBurned := 0
    totalBonded := 0
    liquidSupply := 0
    lastMintedEpoch := none }

def SupplyLedger.Valid (s : SupplyLedger) : Prop :=
  s.circulatingSupply + s.totalBurned = s.totalMinted ∧
  s.liquidSupply + s.totalBonded = s.circulatingSupply

def SupplyLedger.ValidAtEpoch (s : SupplyLedger) (epoch : Nat) : Prop :=
  s.Valid ∧ s.totalMinted ≤ maxCumulativeSupplyAtEpoch epoch

/-- Active deposit-accepting shielded pool turnstile (Blueprint v3 Section 6.1). -/
structure ShieldedPoolTurnstile where
  poolId : Nat
  locked : Nat
  lockedAtEpochStart : Nat
  withdrawnThisEpoch : Nat
  totalDeposited : Nat
  totalWithdrawn : Nat
  supplyCap : Nat
  spdzEpoch : Nat
  drainOnly : Bool
  deriving Repr, DecidableEq

/-- Entry in unbounded kernel `DrainingPoolsMerkleMap` (`drain_only = true` permanently). -/
structure DrainingPoolEntry where
  poolId : Nat
  locked : Nat
  totalDeposited : Nat
  totalWithdrawn : Nat
  supplyCap : Nat
  deriving Repr, DecidableEq

def ShieldedPoolTurnstile.epochWithdrawLimit (p : ShieldedPoolTurnstile) : Nat :=
  Nat.max MIN_EPOCH_WITHDRAW_FLOOR (p.lockedAtEpochStart / EPOCH_WITHDRAW_VELOCITY_DIVISOR)

def ShieldedPoolTurnstile.Valid (p : ShieldedPoolTurnstile) : Prop :=
  p.totalWithdrawn + p.locked = p.totalDeposited ∧
  p.locked ≤ p.supplyCap ∧
  p.drainOnly = false

def DrainingPoolEntry.Valid (d : DrainingPoolEntry) : Prop :=
  d.totalWithdrawn + d.locked = d.totalDeposited ∧
  d.locked ≤ d.supplyCap

def sumActiveLocked : List ShieldedPoolTurnstile → Nat
  | [] => 0
  | p :: ps => p.locked + sumActiveLocked ps

def sumDrainingLocked : List DrainingPoolEntry → Nat
  | [] => 0
  | d :: ds => d.locked + sumDrainingLocked ds

/-- Complete cross-lane ledger state (Express + Active Pools + Unbounded Draining Map). -/
structure LedgerState where
  supply : SupplyLedger
  expressBalancesSum : Nat
  activePools : List ShieldedPoolTurnstile
  drainingPools : List DrainingPoolEntry
  nextPoolId : Nat
  epoch : Nat
  deriving Repr, DecidableEq

def LedgerState.genesis : LedgerState :=
  { supply := SupplyLedger.genesis
    expressBalancesSum := 0
    activePools := []
    drainingPools := []
    nextPoolId := 1
    epoch := 0 }

/-- Global conservation + Ironwood turnstile invariants. -/
def ValidInvariant (st : LedgerState) : Prop :=
  st.supply.ValidAtEpoch st.epoch ∧
  st.activePools.length ≤ MAX_ACTIVE_POOLS ∧
  st.expressBalancesSum + sumActiveLocked st.activePools + sumDrainingLocked st.drainingPools =
    st.supply.liquidSupply ∧
  (∀ p ∈ st.activePools, p.Valid) ∧
  (∀ d ∈ st.drainingPools, d.Valid)

theorem genesis_valid : ValidInvariant LedgerState.genesis := by
  refine ⟨⟨⟨rfl, rfl⟩, ?_⟩, ?_, rfl, ?_, ?_⟩
  · unfold LedgerState.genesis SupplyLedger.genesis maxCumulativeSupplyAtEpoch
    simp
  · decide
  · intro p hp; cases hp
  · intro d hd; cases hd

/-- Helper: replace element at index `idx` in a list. -/
def updateAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: updateAt xs i v

/-- Helper: remove element at index `idx` from a list. -/
def removeAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, i + 1 => x :: removeAt xs i

private theorem updateAt_length {α : Type} : ∀ (xs : List α) (i : Nat) (v : α),
    (updateAt xs i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => by simp [updateAt, updateAt_length xs i v]

private theorem removeAt_length_le {α : Type} : ∀ (xs : List α) (i : Nat),
    (removeAt xs i).length ≤ xs.length
  | [], _ => Nat.le_refl 0
  | _ :: _, 0 => Nat.le_succ _
  | _ :: xs, i + 1 => Nat.succ_le_succ (removeAt_length_le xs i)

private theorem mem_updateAt {α : Type} : ∀ (xs : List α) (i : Nat) (v x : α),
    x ∈ updateAt xs i v → x = v ∨ x ∈ xs
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, _, h => by
    simp only [updateAt, List.mem_cons] at h
    rcases h with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ htl)
  | y :: xs, i + 1, v, x, h => by
    simp only [updateAt, List.mem_cons] at h
    rcases h with rfl | htl
    · exact Or.inr (List.mem_cons_self ..)
    · rcases mem_updateAt xs i v x htl with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem mem_removeAt {α : Type} : ∀ (xs : List α) (i : Nat) (x : α),
    x ∈ removeAt xs i → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => List.mem_cons_of_mem _ h
  | y :: xs, i + 1, x, h => by
    simp only [removeAt, List.mem_cons] at h
    rcases h with rfl | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_removeAt xs i x htl)

private theorem getElem?_mem {α : Type} : ∀ (xs : List α) (i : Nat) (v : α),
    xs[i]? = some v → v ∈ xs
  | [], _, _, h => by simp at h
  | x :: _, 0, v, h => by simp at h; subst h; exact List.mem_cons_self ..
  | _ :: xs, i + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.mem_cons_of_mem _ (getElem?_mem xs i v h)

private theorem sumActiveLocked_updateAt :
    ∀ (ps : List ShieldedPoolTurnstile) (i : Nat) (old neu : ShieldedPoolTurnstile),
      ps[i]? = some old →
      sumActiveLocked (updateAt ps i neu) + old.locked = sumActiveLocked ps + neu.locked
  | [], _, _, _, h => by simp at h
  | p :: ps, 0, old, neu, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [updateAt, sumActiveLocked]
    omega
  | p :: ps, i + 1, old, neu, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := sumActiveLocked_updateAt ps i old neu h
    simp only [updateAt, sumActiveLocked]
    omega

private theorem sumActiveLocked_removeAt :
    ∀ (ps : List ShieldedPoolTurnstile) (i : Nat) (old : ShieldedPoolTurnstile),
      ps[i]? = some old →
      sumActiveLocked (removeAt ps i) + old.locked = sumActiveLocked ps
  | [], _, _, h => by simp at h
  | p :: ps, 0, old, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [removeAt, sumActiveLocked]
    omega
  | p :: ps, i + 1, old, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := sumActiveLocked_removeAt ps i old h
    simp only [removeAt, sumActiveLocked]
    omega

private theorem sumDrainingLocked_updateAt :
    ∀ (ds : List DrainingPoolEntry) (i : Nat) (old neu : DrainingPoolEntry),
      ds[i]? = some old →
      sumDrainingLocked (updateAt ds i neu) + old.locked = sumDrainingLocked ds + neu.locked
  | [], _, _, _, h => by simp at h
  | d :: ds, 0, old, neu, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [updateAt, sumDrainingLocked]
    omega
  | d :: ds, i + 1, old, neu, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := sumDrainingLocked_updateAt ds i old neu h
    simp only [updateAt, sumDrainingLocked]
    omega

/-- All legal kernel ledger transitions. -/
inductive LedgerAction where
  | mintEpoch (epoch : Nat) (claimedSubsidy : Nat)
  | expressTransfer (feeAmount : Nat)
  | bondExpress (amount : Nat)
  | unbondExpress (amount : Nat)
  | slashBond (amount : Nat)
  | openActivePool (supplyCap : Nat)
  | shieldDeposit (poolIdx : Nat) (amount : Nat) (feeAmount : Nat)
  | shieldWithdrawActive (poolIdx : Nat) (amount : Nat) (feeAmount : Nat)
  | rotateSpdzEpochOnF1Abort (poolIdx : Nat)
  | migrateToDrainOnly (poolIdx : Nat)
  | drainWithdraw (drainIdx : Nat) (amount : Nat) (feeAmount : Nat)
  | advanceEpoch
  deriving Repr, DecidableEq

/-- Execute a single checked-math kernel ledger transition. -/
def stepLedger (st : LedgerState) (act : LedgerAction) : Option LedgerState :=
  match act with
  | .mintEpoch ep claimed =>
    let monotonicOk : Bool := st.supply.lastMintedEpoch.elim true (fun last => decide (last < ep))
    if !monotonicOk ∨ ep ≠ st.epoch then none
    else if claimed > smoothEpochReward ep then none
    else if st.supply.totalMinted + claimed > maxCumulativeSupplyAtEpoch ep then none
    else
      some { st with
        supply := { st.supply with
          totalMinted := st.supply.totalMinted + claimed
          circulatingSupply := st.supply.circulatingSupply + claimed
          liquidSupply := st.supply.liquidSupply + claimed
          lastMintedEpoch := some ep }
        expressBalancesSum := st.expressBalancesSum + claimed }
  | .expressTransfer feeAmount =>
    let burned := (splitFeeBurn feeAmount).1
    if burned > st.expressBalancesSum ∨ burned > st.supply.liquidSupply ∨
       burned > st.supply.circulatingSupply then none
    else
      some { st with
        supply := { st.supply with
          liquidSupply := st.supply.liquidSupply - burned
          circulatingSupply := st.supply.circulatingSupply - burned
          totalBurned := st.supply.totalBurned + burned }
        expressBalancesSum := st.expressBalancesSum - burned }
  | .bondExpress amount =>
    if amount = 0 ∨ amount > st.expressBalancesSum ∨ amount > st.supply.liquidSupply then none
    else
      some { st with
        supply := { st.supply with
          liquidSupply := st.supply.liquidSupply - amount
          totalBonded := st.supply.totalBonded + amount }
        expressBalancesSum := st.expressBalancesSum - amount }
  | .unbondExpress amount =>
    if amount = 0 ∨ amount > st.supply.totalBonded then none
    else
      some { st with
        supply := { st.supply with
          totalBonded := st.supply.totalBonded - amount
          liquidSupply := st.supply.liquidSupply + amount }
        expressBalancesSum := st.expressBalancesSum + amount }
  | .slashBond amount =>
    if amount = 0 ∨ amount > st.supply.totalBonded ∨ amount > st.supply.circulatingSupply then none
    else
      some { st with
        supply := { st.supply with
          totalBonded := st.supply.totalBonded - amount
          circulatingSupply := st.supply.circulatingSupply - amount
          totalBurned := st.supply.totalBurned + amount } }
  | .openActivePool cap =>
    if st.activePools.length ≥ MAX_ACTIVE_POOLS then none
    else
      let p : ShieldedPoolTurnstile :=
        { poolId := st.nextPoolId
          locked := 0
          lockedAtEpochStart := 0
          withdrawnThisEpoch := 0
          totalDeposited := 0
          totalWithdrawn := 0
          supplyCap := cap
          spdzEpoch := 0
          drainOnly := false }
      some { st with
        activePools := p :: st.activePools
        nextPoolId := st.nextPoolId + 1 }
  | .shieldDeposit poolIdx amount feeAmount =>
    match st.activePools[poolIdx]? with
    | none => none
    | some p =>
      let burned := (splitFeeBurn feeAmount).1
      if amount = 0 ∨ p.drainOnly = true then none
      else if p.locked + amount > p.supplyCap then none
      else if amount + burned > st.expressBalancesSum ∨ burned > st.supply.liquidSupply ∨
              burned > st.supply.circulatingSupply then none
      else
        let p' : ShieldedPoolTurnstile :=
          { p with
            locked := p.locked + amount
            totalDeposited := p.totalDeposited + amount }
        some { st with
          supply := { st.supply with
            liquidSupply := st.supply.liquidSupply - burned
            circulatingSupply := st.supply.circulatingSupply - burned
            totalBurned := st.supply.totalBurned + burned }
          expressBalancesSum := st.expressBalancesSum - (amount + burned)
          activePools := updateAt st.activePools poolIdx p' }
  | .shieldWithdrawActive poolIdx amount feeAmount =>
    match st.activePools[poolIdx]? with
    | none => none
    | some p =>
      let burned := (splitFeeBurn feeAmount).1
      let debit := amount + burned
      if amount = 0 ∨ p.drainOnly = true then none
      else if debit > p.locked then none
      else if p.withdrawnThisEpoch + debit > p.epochWithdrawLimit then none
      else if burned > st.supply.liquidSupply ∨ burned > st.supply.circulatingSupply then none
      else
        let p' : ShieldedPoolTurnstile :=
          { p with
            locked := p.locked - debit
            withdrawnThisEpoch := p.withdrawnThisEpoch + debit
            totalWithdrawn := p.totalWithdrawn + debit }
        some { st with
          supply := { st.supply with
            liquidSupply := st.supply.liquidSupply - burned
            circulatingSupply := st.supply.circulatingSupply - burned
            totalBurned := st.supply.totalBurned + burned }
          expressBalancesSum := st.expressBalancesSum + amount
          activePools := updateAt st.activePools poolIdx p' }
  | .rotateSpdzEpochOnF1Abort poolIdx =>
    match st.activePools[poolIdx]? with
    | none => none
    | some p =>
      let p' := { p with spdzEpoch := p.spdzEpoch + 1 }
      some { st with activePools := updateAt st.activePools poolIdx p' }
  | .migrateToDrainOnly poolIdx =>
    match st.activePools[poolIdx]? with
    | none => none
    | some p =>
      let d : DrainingPoolEntry :=
        { poolId := p.poolId
          locked := p.locked
          totalDeposited := p.totalDeposited
          totalWithdrawn := p.totalWithdrawn
          supplyCap := p.supplyCap }
      some { st with
        activePools := removeAt st.activePools poolIdx
        drainingPools := d :: st.drainingPools }
  | .drainWithdraw drainIdx amount feeAmount =>
    match st.drainingPools[drainIdx]? with
    | none => none
    | some d =>
      let burned := (splitFeeBurn feeAmount).1
      let debit := amount + burned
      if amount = 0 ∨ debit > d.locked then none
      else if burned > st.supply.liquidSupply ∨ burned > st.supply.circulatingSupply then none
      else
        let d' : DrainingPoolEntry :=
          { d with
            locked := d.locked - debit
            totalWithdrawn := d.totalWithdrawn + debit }
        some { st with
          supply := { st.supply with
            liquidSupply := st.supply.liquidSupply - burned
            circulatingSupply := st.supply.circulatingSupply - burned
            totalBurned := st.supply.totalBurned + burned }
          expressBalancesSum := st.expressBalancesSum + amount
          drainingPools := updateAt st.drainingPools drainIdx d' }
  | .advanceEpoch =>
    let resetPools := st.activePools.map (fun p =>
      { p with lockedAtEpochStart := p.locked, withdrawnThisEpoch := 0 })
    some { st with
      activePools := resetPools
      epoch := st.epoch + 1 }

private theorem sumActiveLocked_map_reset (ps : List ShieldedPoolTurnstile) :
    sumActiveLocked (ps.map (fun p => { p with lockedAtEpochStart := p.locked, withdrawnThisEpoch := 0 })) =
    sumActiveLocked ps := by
  induction ps with
  | nil => rfl
  | cons p tl ih => simp [sumActiveLocked, ih]

/-- Single-step global supply & Ironwood turnstile invariant preservation theorem. -/
theorem stepLedger_preserves_invariant (st st' : LedgerState) (act : LedgerAction)
    (hinv : ValidInvariant st) (hstep : stepLedger st act = some st') :
    ValidInvariant st' := by
  rcases hinv with ⟨⟨⟨hcirc, hliq⟩, hcap⟩, hlen, hsum, hact, hdrain⟩
  cases act with
  | mintEpoch ep claimed =>
    simp only [stepLedger] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · injection hstep with hEq; subst hEq
          rename_i hcond1 _ hcap'
          have hep_eq : ep = st.epoch :=
            Classical.byContradiction (fun hne => hcond1 (Or.inr hne))
          subst hep_eq
          refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩, hlen, by dsimp only; omega, hact, hdrain⟩
  | expressTransfer feeAmount =>
    simp only [stepLedger] at hstep
    split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      rename_i hguard
      refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, hcap⟩, hlen, by dsimp only; omega, hact, hdrain⟩
  | bondExpress amount =>
    simp only [stepLedger] at hstep
    split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      rename_i hguard
      refine ⟨⟨⟨hcirc, by dsimp only; omega⟩, hcap⟩, hlen, by dsimp only; omega, hact, hdrain⟩
  | unbondExpress amount =>
    simp only [stepLedger] at hstep
    split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      rename_i hguard
      refine ⟨⟨⟨hcirc, by dsimp only; omega⟩, hcap⟩, hlen, by dsimp only; omega, hact, hdrain⟩
  | slashBond amount =>
    simp only [stepLedger] at hstep
    split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      rename_i hguard
      refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, hcap⟩, hlen, hsum, hact, hdrain⟩
  | openActivePool cap =>
    simp only [stepLedger] at hstep
    split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      rename_i hlt
      refine ⟨⟨⟨hcirc, hliq⟩, hcap⟩, ?_, ?_, ?_, hdrain⟩
      · simp only [List.length_cons]; omega
      · simp only [sumActiveLocked]; omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨rfl, Nat.zero_le _, rfl⟩
        · exact hact p htl
  | shieldDeposit poolIdx amount feeAmount =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some p =>
      rw [hget] at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · injection hstep with hEq; subst hEq
            rename_i hg1 hg2 hg3
            have hp_valid := hact p (getElem?_mem st.activePools poolIdx p hget)
            rcases hp_valid with ⟨hp_bal, hp_cap, hp_drain⟩
            have hupd := sumActiveLocked_updateAt st.activePools poolIdx p
              { p with locked := p.locked + amount, totalDeposited := p.totalDeposited + amount } hget
            refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, hcap⟩, ?_, by dsimp only at *; omega, ?_, hdrain⟩
            · rw [updateAt_length]; exact hlen
            · intro q hq
              rcases mem_updateAt _ _ _ _ hq with rfl | hold
              · exact ⟨by dsimp only; omega, by dsimp only; omega, hp_drain⟩
              · exact hact q hold
  | shieldWithdrawActive poolIdx amount feeAmount =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some p =>
      rw [hget] at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · injection hstep with hEq; subst hEq
              rename_i _ hdeb _ hg4
              have hp_valid := hact p (getElem?_mem st.activePools poolIdx p hget)
              rcases hp_valid with ⟨hp_bal, hp_cap, hp_drain⟩
              let debit := amount + (splitFeeBurn feeAmount).1
              let p' : ShieldedPoolTurnstile :=
                { p with
                  locked := p.locked - debit
                  withdrawnThisEpoch := p.withdrawnThisEpoch + debit
                  totalWithdrawn := p.totalWithdrawn + debit }
              have hupd := sumActiveLocked_updateAt st.activePools poolIdx p p' hget
              refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, hcap⟩, ?_, by dsimp only [p', debit] at *; omega, ?_, hdrain⟩
              · rw [updateAt_length]; exact hlen
              · intro q hq
                rcases mem_updateAt _ _ _ _ hq with rfl | hold
                · exact ⟨by dsimp only [p', debit]; omega, by dsimp only [p', debit]; omega, hp_drain⟩
                · exact hact q hold
  | rotateSpdzEpochOnF1Abort poolIdx =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some p =>
      rw [hget] at hstep
      injection hstep with hEq; subst hEq
      have hp_valid := hact p (getElem?_mem st.activePools poolIdx p hget)
      have hupd := sumActiveLocked_updateAt st.activePools poolIdx p { p with spdzEpoch := p.spdzEpoch + 1 } hget
      refine ⟨⟨⟨hcirc, hliq⟩, hcap⟩, ?_, by dsimp only at *; omega, ?_, hdrain⟩
      · rw [updateAt_length]; exact hlen
      · intro q hq
        rcases mem_updateAt _ _ _ _ hq with rfl | hold
        · exact hp_valid
        · exact hact q hold
  | migrateToDrainOnly poolIdx =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some p =>
      rw [hget] at hstep
      injection hstep with hEq; subst hEq
      have hp_valid := hact p (getElem?_mem st.activePools poolIdx p hget)
      have hrem := sumActiveLocked_removeAt st.activePools poolIdx p hget
      refine ⟨⟨⟨hcirc, hliq⟩, hcap⟩, Nat.le_trans (removeAt_length_le _ _) hlen, ?_, ?_, ?_⟩
      · simp only [sumDrainingLocked]; omega
      · intro q hq; exact hact q (mem_removeAt _ _ _ hq)
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | htl
        · exact ⟨hp_valid.1, hp_valid.2.1⟩
        · exact hdrain d htl
  | drainWithdraw drainIdx amount feeAmount =>
    simp only [stepLedger] at hstep
    cases hget : st.drainingPools[drainIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some d =>
      rw [hget] at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · injection hstep with hEq; subst hEq
          rename_i hg1 hg2
          have hd_valid := hdrain d (getElem?_mem st.drainingPools drainIdx d hget)
          rcases hd_valid with ⟨hd_bal, hd_cap⟩
          let debit := amount + (splitFeeBurn feeAmount).1
          let d' : DrainingPoolEntry :=
            { d with
              locked := d.locked - debit
              totalWithdrawn := d.totalWithdrawn + debit }
          have hupd := sumDrainingLocked_updateAt st.drainingPools drainIdx d d' hget
          refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, hcap⟩, hlen, by dsimp only [d', debit] at *; omega, hact, ?_⟩
          intro q hq
          rcases mem_updateAt _ _ _ _ hq with rfl | hold
          · exact ⟨by dsimp only [d', debit]; omega, by dsimp only [d', debit]; omega⟩
          · exact hdrain q hold
  | advanceEpoch =>
    simp only [stepLedger] at hstep
    injection hstep with hEq; subst hEq
    refine ⟨⟨⟨hcirc, hliq⟩, Nat.le_trans hcap (max_cumulative_supply_monotone (Nat.le_succ _))⟩,
      ?_, ?_, ?_, hdrain⟩
    · simp only [List.length_map]; exact hlen
    · rw [sumActiveLocked_map_reset]; exact hsum
    · intro p hp
      rcases List.mem_map.mp hp with ⟨orig, horig, rfl⟩
      exact hact orig horig

/-- Execute a finite trace of ledger transitions. -/
def runTrace : LedgerState → List LedgerAction → Option LedgerState
  | st, [] => some st
  | st, a :: rest =>
    match stepLedger st a with
    | none => none
    | some st' => runTrace st' rest

/-- Multi-step global supply conservation theorem across arbitrary traces. -/
theorem global_supply_conservation (st st' : LedgerState) (trace : List LedgerAction)
    (hinv : ValidInvariant st) (hrun : runTrace st trace = some st') :
    ValidInvariant st' ∧
    st'.supply.circulatingSupply + st'.supply.totalBurned = st'.supply.totalMinted ∧
    st'.expressBalancesSum + sumActiveLocked st'.activePools + sumDrainingLocked st'.drainingPools +
      st'.supply.totalBonded = st'.supply.circulatingSupply := by
  induction trace generalizing st with
  | nil =>
    simp only [runTrace, Option.some.injEq] at hrun
    subst hrun
    have ⟨⟨⟨hcirc, hliq⟩, _⟩, _, hsum, _, _⟩ := hinv
    exact ⟨hinv, hcirc, by omega⟩
  | cons a rest ih =>
    unfold runTrace at hrun
    cases hstep : stepLedger st a with
    | none => rw [hstep] at hrun; cases hrun
    | some mid =>
      rw [hstep] at hrun
      exact ih mid (stepLedger_preserves_invariant st mid a hinv hstep) hrun

/-- Helper predicate: action does NOT mint epoch subsidies (pure shielded/draining/transfer/bond ops). -/
def isNonMintAction : LedgerAction → Prop
  | .mintEpoch _ _ => False
  | _ => True

private theorem non_mint_step_zero_inflation (st st' : LedgerState) (act : LedgerAction)
    (hnm : isNonMintAction act) (hstep : stepLedger st act = some st') :
    st'.supply.totalMinted = st.supply.totalMinted ∧
    st'.supply.circulatingSupply ≤ st.supply.circulatingSupply := by
  cases act with
  | mintEpoch _ _ => exact False.elim hnm
  | expressTransfer _ =>
    simp only [stepLedger] at hstep
    split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.sub_le _ _⟩
  | bondExpress _ =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.le_refl _⟩
  | unbondExpress _ =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.le_refl _⟩
  | slashBond _ =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.sub_le _ _⟩
  | openActivePool _ =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.le_refl _⟩
  | shieldDeposit poolIdx _ _ =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some _ =>
      rw [hget] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.sub_le _ _⟩
  | shieldWithdrawActive poolIdx _ _ =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some _ =>
      rw [hget] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.sub_le _ _⟩
  | rotateSpdzEpochOnF1Abort poolIdx =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some _ =>
      rw [hget] at hstep; injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.le_refl _⟩
  | migrateToDrainOnly poolIdx =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some _ =>
      rw [hget] at hstep; injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.le_refl _⟩
  | drainWithdraw drainIdx _ _ =>
    simp only [stepLedger] at hstep
    cases hget : st.drainingPools[drainIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some _ =>
      rw [hget] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.sub_le _ _⟩
  | advanceEpoch =>
    simp only [stepLedger] at hstep; injection hstep with hEq; subst hEq; exact ⟨rfl, Nat.le_refl _⟩

/-- Helper: every existing `DrainingPoolEntry` never increases `locked` or `totalDeposited`
    under ANY single kernel transition (zero deposits / zero internal mints while `drain_only`). -/
private theorem draining_pool_monotone_step (st st' : LedgerState) (act : LedgerAction)
    (d : DrainingPoolEntry) (hmem : d ∈ st.drainingPools)
    (hstep : stepLedger st act = some st') :
    ∃ d' ∈ st'.drainingPools,
      d'.poolId = d.poolId ∧
      d'.totalDeposited = d.totalDeposited ∧
      d'.locked ≤ d.locked ∧
      d.totalWithdrawn ≤ d'.totalWithdrawn := by
  cases act with
  | mintEpoch _ _ =>
    simp only [stepLedger] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · injection hstep with hEq; subst hEq
          exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | expressTransfer _ =>
    simp only [stepLedger] at hstep
    split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | bondExpress _ =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | unbondExpress _ =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | slashBond _ =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | openActivePool _ =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hEq; subst hEq
      exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | shieldDeposit poolIdx _ _ =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some _ =>
      rw [hget] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · injection hstep with hEq; subst hEq
            exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | shieldWithdrawActive poolIdx _ _ =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some _ =>
      rw [hget] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · injection hstep with hEq; subst hEq
              exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | rotateSpdzEpochOnF1Abort poolIdx =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some _ =>
      rw [hget] at hstep; injection hstep with hEq; subst hEq
      exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | migrateToDrainOnly poolIdx =>
    simp only [stepLedger] at hstep
    cases hget : st.activePools[poolIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some _ =>
      rw [hget] at hstep; injection hstep with hEq; subst hEq
      exact ⟨d, List.mem_cons_of_mem _ hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | drainWithdraw drainIdx amount feeAmount =>
    simp only [stepLedger] at hstep
    cases hget : st.drainingPools[drainIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some target =>
      rw [hget] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · injection hstep with hEq; subst hEq
          have htrack : ∀ (ds : List DrainingPoolEntry) (i : Nat) (tgt neu : DrainingPoolEntry),
              ds[i]? = some tgt → d ∈ ds →
              (neu.poolId = tgt.poolId ∧ neu.totalDeposited = tgt.totalDeposited ∧
               neu.locked ≤ tgt.locked ∧ tgt.totalWithdrawn ≤ neu.totalWithdrawn) →
              ∃ d' ∈ updateAt ds i neu,
                d'.poolId = d.poolId ∧ d'.totalDeposited = d.totalDeposited ∧
                d'.locked ≤ d.locked ∧ d.totalWithdrawn ≤ d'.totalWithdrawn := by
            intro ds
            induction ds with
            | nil => intro _ _ _ h; simp at h
            | cons x xs ih =>
              intro i tgt neu hgi hm hrel
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi
                subst hgi
                rcases List.mem_cons.mp hm with rfl | htl
                · exact ⟨neu, List.mem_cons_self .., hrel⟩
                · exact ⟨d, List.mem_cons_of_mem _ htl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
              | succ j =>
                simp only [List.getElem?_cons_succ] at hgi
                rcases List.mem_cons.mp hm with rfl | htl
                · exact ⟨d, List.mem_cons_self .., rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
                · rcases ih j tgt neu hgi htl hrel with ⟨d', hd', hr⟩
                  exact ⟨d', List.mem_cons_of_mem _ hd', hr⟩
          exact htrack st.drainingPools drainIdx target _ hget hmem
            ⟨rfl, rfl, Nat.sub_le _ _, Nat.le_add_right _ _⟩
  | advanceEpoch =>
    simp only [stepLedger] at hstep; injection hstep with hEq; subst hEq
    exact ⟨d, hmem, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- Ironwood Theorem: across ANY finite trace of transitions (and for any `drain_only` pool),
    1. Zero deposits or internal mints ever enter any `drain_only` pool (`totalDeposited` constant,
       `locked` monotonically non-increasing).
    2. Every `drain_only` pool strictly obeys `totalWithdrawn <= totalDeposited` and
       `locked <= supplyCap` (`MED-01`, aligned with Rust `turnstile.rs`).
    3. Any non-mint trace (arbitrary shielded deposits/withdrawals/drains/migrations/transfers)
       causes ZERO net global inflation (`totalMinted` unchanged, `circulatingSupply` non-increasing). -/
theorem drain_only_zero_escape_inflation
    (st st' : LedgerState) (trace : List LedgerAction)
    (hinv : ValidInvariant st)
    (hnm : ∀ a ∈ trace, isNonMintAction a)
    (hrun : runTrace st trace = some st') :
    ValidInvariant st' ∧
    st'.supply.totalMinted = st.supply.totalMinted ∧
    st'.supply.circulatingSupply ≤ st.supply.circulatingSupply ∧
    (∀ d ∈ st'.drainingPools, d.totalWithdrawn ≤ d.totalDeposited ∧ d.locked ≤ d.supplyCap) ∧
    (∀ d ∈ st.drainingPools, ∃ d' ∈ st'.drainingPools,
      d'.poolId = d.poolId ∧ d'.totalDeposited = d.totalDeposited ∧
      d'.locked ≤ d.locked ∧ d.totalWithdrawn ≤ d'.totalWithdrawn) := by
  induction trace generalizing st with
  | nil =>
    simp only [runTrace, Option.some.injEq] at hrun
    subst hrun
    refine ⟨hinv, rfl, Nat.le_refl _, ?_, ?_⟩
    · intro d hd
      rcases hinv.2.2.2.2 d hd with ⟨hbal, hcap⟩
      exact ⟨by omega, hcap⟩
    · intro d hd
      exact ⟨d, hd, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | cons a rest ih =>
    unfold runTrace at hrun
    cases hstep : stepLedger st a with
    | none => rw [hstep] at hrun; cases hrun
    | some mid =>
      rw [hstep] at hrun
      have hinv_mid := stepLedger_preserves_invariant st mid a hinv hstep
      have hnm_a := hnm a (List.mem_cons_self ..)
      have hnm_rest : ∀ x ∈ rest, isNonMintAction x := fun x hx => hnm x (List.mem_cons_of_mem _ hx)
      have hinf1 := non_mint_step_zero_inflation st mid a hnm_a hstep
      rcases ih mid hinv_mid hnm_rest hrun with ⟨hinv', hmint', hcirc', hbounds', htrack'⟩
      refine ⟨hinv', hmint'.trans hinf1.1, Nat.le_trans hcirc' hinf1.2, hbounds', ?_⟩
      intro d hd
      rcases draining_pool_monotone_step st mid a d hd hstep with ⟨dm, hdm, hid, hdep, hlock, hwd⟩
      rcases htrack' dm hdm with ⟨d', hd', hid', hdep', hlock', hwd'⟩
      exact ⟨d', hd', hid'.trans hid, hdep'.trans hdep, Nat.le_trans hlock' hlock, Nat.le_trans hwd hwd'⟩

-- ============================================================================
-- 4. Zero-Privacy-Loss Epoch-Boundary SPDZ Conservation Audit (Blueprint v3 §6.1)
-- ============================================================================

/-- Exact algebraic soundness of the epoch-boundary SPDZ sum audit:
    opening `[Δ_solvency] = [Σ bal_i] - pool.locked (mod PRIME_P)` yields `0`
    if and only if `sumBalances == poolLocked` (for canonical balances `< PRIME_P`).
    Thus any internal counterfeiting (`sumBalances ≠ poolLocked`) produces a nonzero
    opening triggering immediate `migrateToDrainOnly` before honest funds exit. -/
theorem spdz_sum_audit_soundness (sumBalances poolLocked : Nat)
    (hs : sumBalances < P) (hl : poolLocked < P) :
    subModRaw sumBalances poolLocked = 0 ↔ sumBalances = poolLocked := by
  have hs128 : sumBalances < POW128 := by unfold P PRIME_P POW128 at *; omega
  have hl128 : poolLocked < POW128 := by unfold P PRIME_P POW128 at *; omega
  have hsub := sub_mod_exact sumBalances poolLocked hs128 hl128
  rw [hsub.1, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hl]
  constructor
  · intro h0
    have hlt : sumBalances + P - poolLocked < 2 * P := by omega
    by_cases hle : poolLocked ≤ sumBalances
    · have : (sumBalances + P - poolLocked) % P = sumBalances - poolLocked := by
        have heq : sumBalances + P - poolLocked = P + (sumBalances - poolLocked) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (sumBalances + P - poolLocked) % P = sumBalances + P - poolLocked :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · intro heq
    subst heq
    have : sumBalances + P - sumBalances = P := by omega
    rw [this, Nat.mod_self]

/-- Theorem (`next_pool_id_nonzero_preserved`, `MED-03`):
    Starting from `LedgerState.genesis` (`nextPoolId = 1`, matching Rust `TurnstileRegistry::new`),
    `nextPoolId >= 1` is preserved by EVERY `stepLedger` transition, ensuring pool ID `0` is
    never assigned. -/
theorem next_pool_id_nonzero_preserved (st st' : LedgerState) (act : LedgerAction)
    (hge : st.nextPoolId ≥ 1) (hstep : stepLedger st act = some st') :
    st'.nextPoolId ≥ 1 := by
  cases act with
  | mintEpoch ep claimed =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · injection hstep with hE; subst hE; exact hge
  | expressTransfer fee =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hE; subst hE; exact hge
  | bondExpress amt =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hE; subst hE; exact hge
  | unbondExpress amt =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hE; subst hE; exact hge
  | slashBond amt =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hE; subst hE; exact hge
  | openActivePool cap =>
    simp only [stepLedger] at hstep; split at hstep
    · cases hstep
    · injection hstep with hE; subst hE; dsimp only; omega
  | shieldDeposit idx amt fee =>
    simp only [stepLedger] at hstep
    cases hg : st.activePools[idx]? with
    | none => rw [hg] at hstep; cases hstep
    | some p =>
      rw [hg] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · injection hstep with hE; subst hE; exact hge
  | shieldWithdrawActive idx amt fee =>
    simp only [stepLedger] at hstep
    cases hg : st.activePools[idx]? with
    | none => rw [hg] at hstep; cases hstep
    | some p =>
      rw [hg] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · injection hstep with hE; subst hE; exact hge
  | rotateSpdzEpochOnF1Abort idx =>
    simp only [stepLedger] at hstep
    cases hg : st.activePools[idx]? with
    | none => rw [hg] at hstep; cases hstep
    | some p => rw [hg] at hstep; injection hstep with hE; subst hE; exact hge
  | migrateToDrainOnly idx =>
    simp only [stepLedger] at hstep
    cases hg : st.activePools[idx]? with
    | none => rw [hg] at hstep; cases hstep
    | some p => rw [hg] at hstep; injection hstep with hE; subst hE; exact hge
  | drainWithdraw idx amt fee =>
    simp only [stepLedger] at hstep
    cases hg : st.drainingPools[idx]? with
    | none => rw [hg] at hstep; cases hstep
    | some d =>
      rw [hg] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · injection hstep with hE; subst hE; exact hge
  | advanceEpoch =>
    simp only [stepLedger] at hstep; injection hstep with hE; subst hE; exact hge

-- ============================================================================
-- 8. Authenticated Per-Account Bonded Custody Ledger (`HIGH-02`)
-- ============================================================================

/-- Association-list lookup returning `0` when absent (models `BTreeMap<AccountId, u64>`). -/
def assocGet : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k, v) :: rest, acct => if k == acct then v else assocGet rest acct

/-- Total sum across all entries of an association list. -/
def assocSum : List (Nat × Nat) → Nat
  | [] => 0
  | (_, v) :: rest => v + assocSum rest

/-- Functional update preserving key uniqueness (`BTreeMap::insert` model). -/
def assocSet : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], acct, val => [(acct, val)]
  | (k, v) :: rest, acct, val =>
    if k == acct then (k, val) :: rest else (k, v) :: assocSet rest acct val

/-- Strict key uniqueness invariant over an association list. -/
def uniqueKeys : List (Nat × Nat) → Prop
  | [] => True
  | (k, _) :: rest => (∀ p ∈ rest, p.1 ≠ k) ∧ uniqueKeys rest

/-- Executable boolean check for strict key uniqueness over an association list. -/
def uniqueKeysBool : List (Nat × Nat) → Bool
  | [] => true
  | (k, _) :: rest => rest.all (fun p => p.1 != k) && uniqueKeysBool rest

theorem uniqueKeys_of_bool (m : List (Nat × Nat)) (hb : uniqueKeysBool m = true) :
    uniqueKeys m := by
  induction m with
  | nil => trivial
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [uniqueKeysBool, Bool.and_eq_true] at hb
    refine ⟨?_, ih hb.2⟩
    intro p hp hpk
    have hall := List.all_eq_true.mp hb.1 p hp
    simp only [bne_iff_ne, ne_eq] at hall
    exact hall hpk

theorem assocGet_le_assocSum (m : List (Nat × Nat)) (acct : Nat) :
    assocGet m acct ≤ assocSum m := by
  induction m with
  | nil => simp [assocGet, assocSum]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [assocGet, assocSum]
    split
    · omega
    · omega

private theorem assocSet_mem_keys (m : List (Nat × Nat)) (acct val : Nat) (p : Nat × Nat)
    (hp : p ∈ assocSet m acct val) : p.1 = acct ∨ ∃ q ∈ m, q.1 = p.1 := by
  induction m with
  | nil =>
    simp only [assocSet, List.mem_singleton] at hp
    subst hp
    exact Or.inl rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [assocSet] at hp
    split at hp
    · rename_i heq
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact Or.inl (beq_iff_eq.mp heq)
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hrest, rfl⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact Or.inr ⟨(k, v), List.mem_cons_self .., rfl⟩
      · rcases ih hrest with heq | ⟨q, hq, hqeq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩

theorem assocSet_preserves_uniqueKeys (m : List (Nat × Nat)) (acct val : Nat)
    (hu : uniqueKeys m) : uniqueKeys (assocSet m acct val) := by
  induction m with
  | nil =>
    simp [assocSet, uniqueKeys]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    rcases hu with ⟨hnotk, hurest⟩
    simp only [assocSet]
    split
    · exact ⟨hnotk, hurest⟩
    · rename_i hne_b
      have hne : k ≠ acct := fun h => hne_b (beq_iff_eq.mpr h)
      refine ⟨?_, ih hurest⟩
      intro p hp
      rcases assocSet_mem_keys rest acct val p hp with hpa | ⟨q, hq, hqp⟩
      · omega
      · have hqk := hnotk q hq
        omega

theorem assocGet_assocSet_ne (m : List (Nat × Nat)) (acct other val : Nat)
    (hne : other ≠ acct) : assocGet (assocSet m acct val) other = assocGet m other := by
  induction m with
  | nil =>
    have hbf : (acct == other) = false := beq_false_of_ne (Ne.symm hne)
    simp [assocSet, assocGet, hbf]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [assocSet]
    split
    · rename_i heq
      have hka : k = acct := beq_iff_eq.mp heq
      have hbf : (k == other) = false := beq_false_of_ne (by omega)
      simp [assocGet, hbf]
    · simp only [assocGet]
      split
      · rfl
      · exact ih

theorem assocSum_assocSet_exact (m : List (Nat × Nat)) (acct val : Nat)
    (hu : uniqueKeys m) :
    assocSum (assocSet m acct val) + assocGet m acct = assocSum m + val := by
  induction m with
  | nil =>
    simp [assocSet, assocSum, assocGet]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    rcases hu with ⟨hnotk, hurest⟩
    simp only [assocSet]
    split
    · rename_i heq
      simp only [assocSum, assocGet, heq, ↓reduceIte]
      omega
    · rename_i hne_b
      have hbf : (k == acct) = false := by
        cases h : (k == acct)
        · rfl
        · exact False.elim (hne_b h)
      simp only [assocSum, assocGet, hbf, Bool.false_eq_true, ↓reduceIte]
      have hih := ih hurest
      omega

/-- Per-account Express + Bonded custody ledger modeling `SealedShardLedger` +
    `KernelEngine::bonded_balances` + `slashed_accounts` (`HIGH-02`). -/
structure CustodyLedger where
  expressBalances : List (Nat × Nat)
  bondedBalances : List (Nat × Nat)
  slashedAccounts : List Nat
  expressSum : Nat
  totalBonded : Nat
  totalBurned : Nat
  deriving Repr, DecidableEq

/-- Exact custody invariant (`HIGH-02`):
    `sum(expressBalances) = expressSum` and `sum(bondedBalances) = totalBonded`. -/
def CustodyInvariant (c : CustodyLedger) : Prop :=
  uniqueKeys c.expressBalances ∧
  uniqueKeys c.bondedBalances ∧
  assocSum c.expressBalances = c.expressSum ∧
  assocSum c.bondedBalances = c.totalBonded

/-- Authenticated staking custody operations mirroring `BondTx`, `UnbondTx`, and `slash_actions`
    (`HIGH-02`). -/
inductive StakingCustodyAction where
  | authBond (signer acct amount : Nat)
  | authUnbond (signer acct amount : Nat)
  | slashValidator (acct amount : Nat)
  deriving Repr, DecidableEq

/-- Execute one checked per-account staking custody operation (`HIGH-02`). -/
def stepCustody (c : CustodyLedger) (act : StakingCustodyAction) : Option CustodyLedger :=
  match act with
  | .authBond signer acct amount =>
    if signer ≠ acct ∨ amount = 0 then none
    else
      let eBal := assocGet c.expressBalances acct
      if amount > eBal then none
      else
        let bBal := assocGet c.bondedBalances acct
        some { c with
          expressBalances := assocSet c.expressBalances acct (eBal - amount)
          bondedBalances := assocSet c.bondedBalances acct (bBal + amount)
          expressSum := c.expressSum - amount
          totalBonded := c.totalBonded + amount }
  | .authUnbond signer acct amount =>
    if signer ≠ acct ∨ amount = 0 ∨ c.slashedAccounts.contains acct then none
    else
      let bBal := assocGet c.bondedBalances acct
      if amount > bBal then none
      else
        let eBal := assocGet c.expressBalances acct
        some { c with
          expressBalances := assocSet c.expressBalances acct (eBal + amount)
          bondedBalances := assocSet c.bondedBalances acct (bBal - amount)
          expressSum := c.expressSum + amount
          totalBonded := c.totalBonded - amount }
  | .slashValidator acct amount =>
    let bBal := assocGet c.bondedBalances acct
    if amount > bBal then none
    else
      some { c with
        bondedBalances := assocSet c.bondedBalances acct (bBal - amount)
        slashedAccounts := acct :: c.slashedAccounts
        totalBonded := c.totalBonded - amount
        totalBurned := c.totalBurned + amount }

/-- Target account touched by a `StakingCustodyAction`. -/
def StakingCustodyAction.targetAcct : StakingCustodyAction → Nat
  | .authBond _ acct _ => acct
  | .authUnbond _ acct _ => acct
  | .slashValidator acct _ => acct

/-- Theorem (`bonded_custody_conservation`, `HIGH-02` formal closure):
    1. Every legal `stepCustody` transition preserves `CustodyInvariant`
       (`sum(bondedBalances) = totalBonded` and `sum(expressBalances) = expressSum`),
    2. Preserves exact total value conservation `expressSum + totalBonded + totalBurned`,
    3. Strictly preserves every OTHER account `other ≠ act.targetAcct`'s Express AND Bonded
       balances (preventing cross-account drainage and slash-exclusion bypass!),
    4. Strictly rejects unauthenticated `authBond` / `authUnbond` whenever `signer ≠ acct`! -/
theorem bonded_custody_conservation :
    (∀ (c c' : CustodyLedger) (act : StakingCustodyAction),
      CustodyInvariant c →
      stepCustody c act = some c' →
      CustodyInvariant c' ∧
      c'.expressSum + c'.totalBonded + c'.totalBurned =
        c.expressSum + c.totalBonded + c.totalBurned ∧
      (∀ other, other ≠ act.targetAcct →
        assocGet c'.expressBalances other = assocGet c.expressBalances other ∧
        assocGet c'.bondedBalances other = assocGet c.bondedBalances other)) ∧
    (∀ (c : CustodyLedger) (signer acct amount : Nat),
      signer ≠ acct →
      stepCustody c (.authBond signer acct amount) = none ∧
      stepCustody c (.authUnbond signer acct amount) = none) := by
  constructor
  · intro c c' act hinv hstep
    rcases hinv with ⟨huE, huB, hsumE, hsumB⟩
    cases act with
    | authBond signer acct amount =>
      simp only [stepCustody] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · rename_i _ hle
          injection hstep with hE; subst hE
          have hgetE_le : assocGet c.expressBalances acct ≤ c.expressSum := by
            rw [← hsumE]; exact assocGet_le_assocSum c.expressBalances acct
          have hsumE' := assocSum_assocSet_exact c.expressBalances acct
            (assocGet c.expressBalances acct - amount) huE
          have hsumB' := assocSum_assocSet_exact c.bondedBalances acct
            (assocGet c.bondedBalances acct + amount) huB
          refine ⟨⟨assocSet_preserves_uniqueKeys _ _ _ huE,
            assocSet_preserves_uniqueKeys _ _ _ huB,
            by dsimp only; omega, by dsimp only; omega⟩,
            by dsimp only; omega, ?_⟩
          intro other hne
          exact ⟨assocGet_assocSet_ne _ _ _ _ hne, assocGet_assocSet_ne _ _ _ _ hne⟩
    | authUnbond signer acct amount =>
      simp only [stepCustody] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · rename_i _ hle
          injection hstep with hE; subst hE
          have hgetB_le : assocGet c.bondedBalances acct ≤ c.totalBonded := by
            rw [← hsumB]; exact assocGet_le_assocSum c.bondedBalances acct
          have hsumE' := assocSum_assocSet_exact c.expressBalances acct
            (assocGet c.expressBalances acct + amount) huE
          have hsumB' := assocSum_assocSet_exact c.bondedBalances acct
            (assocGet c.bondedBalances acct - amount) huB
          refine ⟨⟨assocSet_preserves_uniqueKeys _ _ _ huE,
            assocSet_preserves_uniqueKeys _ _ _ huB,
            by dsimp only; omega, by dsimp only; omega⟩,
            by dsimp only; omega, ?_⟩
          intro other hne
          exact ⟨assocGet_assocSet_ne _ _ _ _ hne, assocGet_assocSet_ne _ _ _ _ hne⟩
    | slashValidator acct amount =>
      simp only [stepCustody] at hstep
      split at hstep
      · cases hstep
      · rename_i hle
        injection hstep with hE; subst hE
        have hgetB_le : assocGet c.bondedBalances acct ≤ c.totalBonded := by
          rw [← hsumB]; exact assocGet_le_assocSum c.bondedBalances acct
        have hsumB' := assocSum_assocSet_exact c.bondedBalances acct
          (assocGet c.bondedBalances acct - amount) huB
        refine ⟨⟨huE, assocSet_preserves_uniqueKeys _ _ _ huB,
          hsumE, by dsimp only; omega⟩,
          by dsimp only; omega, ?_⟩
        intro other hne
        exact ⟨rfl, assocGet_assocSet_ne _ _ _ _ hne⟩
  · intro c signer acct amount hne
    constructor <;> simp [stepCustody, hne]

/-- Theorem (`skipped_epoch_mint_never_bricks`, `KRN-02` formal closure):
    Advancing an epoch via `.advanceEpoch` without having minted the skipped epoch NEVER
    bricks future subsidy minting: for any valid ledger whose `lastMintedEpoch` (if any) is
    `≤ st.epoch`, rotating to `st.epoch + 1` and minting any `claimed ≤ smoothEpochReward (st.epoch + 1)`
    within the cumulative schedule ceiling succeeds and preserves `ValidInvariant`! -/
theorem skipped_epoch_mint_never_bricks (st : LedgerState) (claimed : Nat)
    (hinv : ValidInvariant st)
    (hlast : match st.supply.lastMintedEpoch with | none => True | some last => last ≤ st.epoch)
    (hsched : claimed ≤ smoothEpochReward (st.epoch + 1))
    (hcap : st.supply.totalMinted + claimed ≤ maxCumulativeSupplyAtEpoch (st.epoch + 1)) :
    ∃ st1 st2,
      stepLedger st .advanceEpoch = some st1 ∧
      stepLedger st1 (.mintEpoch (st.epoch + 1) claimed) = some st2 ∧
      st2.supply.lastMintedEpoch = some (st.epoch + 1) ∧
      ValidInvariant st2 := by
  let st1 : LedgerState :=
    { st with
      activePools := st.activePools.map (fun p =>
        { p with lockedAtEpochStart := p.locked, withdrawnThisEpoch := 0 })
      epoch := st.epoch + 1 }
  have h1 : stepLedger st .advanceEpoch = some st1 := rfl
  have hinv1 : ValidInvariant st1 := stepLedger_preserves_invariant st st1 .advanceEpoch hinv h1
  have hmono : st1.supply.lastMintedEpoch.elim true (fun last => decide (last < st.epoch + 1)) = true := by
    cases hl : st.supply.lastMintedEpoch with
    | none => simp
    | some last =>
      rw [hl] at hlast
      simp only [Option.elim_some, decide_eq_true_eq]
      omega
  let st2 : LedgerState :=
    { st1 with
      supply := { st1.supply with
        totalMinted := st1.supply.totalMinted + claimed
        circulatingSupply := st1.supply.circulatingSupply + claimed
        liquidSupply := st1.supply.liquidSupply + claimed
        lastMintedEpoch := some (st.epoch + 1) }
      expressBalancesSum := st1.expressBalancesSum + claimed }
  have h2 : stepLedger st1 (.mintEpoch (st.epoch + 1) claimed) = some st2 := by
    unfold stepLedger
    simp only [hmono, Bool.not_true, Bool.false_eq_true, false_or]
    have hnot1 : ¬(st.epoch + 1 ≠ st1.epoch) := by simp [st1]
    have hnot2 : ¬(claimed > smoothEpochReward (st.epoch + 1)) := by omega
    have hnot3 : ¬(st1.supply.totalMinted + claimed > maxCumulativeSupplyAtEpoch (st.epoch + 1)) := by
      simpa [st1] using (Nat.not_lt.mpr hcap)
    simp [hnot1, hnot2, hnot3, st2]
  exact ⟨st1, st2, h1, h2, rfl, stepLedger_preserves_invariant st1 st2 _ hinv1 h2⟩

end VernamKernel.SupplyTurnstile
