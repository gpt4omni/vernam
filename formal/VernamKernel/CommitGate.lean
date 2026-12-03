import VernamKernel.Constants
import VernamKernel.Field127
import VernamKernel.SupplyTurnstile
import VernamKernel.SpdzMac
import VernamKernel.BftBgw

/-!
# VernamKernel.CommitGate

Machine-checked executable state machine and proof of ALL 10 atomic invariants of
`KernelCommitGate` (Blueprint v3 Section 3.2 & Section 4.1-4.3):
- 0-safe, underflow-free OTS sliding window (`ots_hwm + ots_window_64`, `MAX_OTS_JUMP = 64`,
  `window == 0` empty sentinel) with zero replays across `0`, `64`, `0 -> 63`, `0 -> 64`, `u64::MAX`.
- Canonical `Slash -> Unbond` intra-block order (eliminating slash-vs-unbond races).
- Persistent `SafetyFreezeState` (`qc.digest() == proposed_header_hash` verified BEFORE freeze;
  unbound QCs NEVER freeze; `f = 1` SPDZ aborts NEVER freeze L1; frozen state rejects normal commits).
- Two-phase epoch barrier (`Active(E) -> ResharingDrain(E, E+1) -> Active(E+1)`).
- Objective `TurnstileSolvencyAnomaly` migration into unbounded `DrainingPoolsMerkleMap`.
- Verified boot manifest deserialization soundness.
-/

namespace VernamKernel.CommitGate

open VernamKernel
open VernamKernel.Field127
open VernamKernel.SupplyTurnstile
open VernamKernel.BftBgw

-- ============================================================================
-- 1. 0-Safe, Underflow-Free OTS Sliding Window (Blueprint v3 §4.1, HIGH-R2-06)
-- ============================================================================

def POW64_OTS : Nat := 2 ^ 64

/-- Bit-0=`hwm` OTS sliding window (`window == 0` is the empty sentinel: no leaf ever spent!). -/
structure OtsWindow where
  hwm : Nat
  window : Nat
  deriving Repr, DecidableEq

def OtsWindow.empty : OtsWindow :=
  { hwm := 0, window := 0 }

/-- Check whether bit `bitIdx` is set in a 64-bit word `w`. -/
def bitIsSet (w bitIdx : Nat) : Bool :=
  (w / 2 ^ bitIdx) % 2 == 1

/-- Exact 0-safe, underflow-free OTS leaf consumption matching Blueprint v3 Section 4.1:
    - Rejects `leaf > U64_MAX`.
    - If `window == 0` (fresh account, accepts `leaf = 0`!): require `leaf <= MAX_OTS_JUMP`,
      set `hwm := leaf, window := 1`.
    - Else if `leaf > hwm`: `shift := leaf - hwm`, require `shift <= MAX_OTS_JUMP`,
      `window := if shift >= 64 then 1 else ((window * 2^shift) % 2^64) + 1` (since LSB of shifted word is 0),
      `hwm := leaf`.
    - Else (`leaf <= hwm`): `delta := hwm - leaf`, reject if `delta >= 64` or bit `delta` already set,
      else set bit `delta` (`window + 2^delta`). -/
def OtsWindow.consumeLeaf (w : OtsWindow) (leaf : Nat) : Option OtsWindow :=
  if leaf > U64_MAX then none
  else if w.window = 0 then
    if leaf > MAX_OTS_JUMP then none
    else some { hwm := leaf, window := 1 }
  else if leaf > w.hwm then
    let shift := leaf - w.hwm
    if shift > MAX_OTS_JUMP then none
    else
      let shifted := if shift ≥ 64 then 1 else ((w.window * 2 ^ shift) % POW64_OTS) + 1
      some { hwm := leaf, window := shifted }
  else
    let delta := w.hwm - leaf
    if delta ≥ 64 then none
    else if bitIsSet w.window delta then none
    else some { hwm := w.hwm, window := w.window + 2 ^ delta }

/-- Exact soundness invariant linking `OtsWindow` to the full history `spent : List Nat`
    of every previously consumed leaf index! -/
def OtsWindow.Tracks (w : OtsWindow) (spent : List Nat) : Prop :=
  w.window < POW64_OTS ∧
  w.hwm ≤ U64_MAX ∧
  (w.window = 0 ↔ spent = []) ∧
  (∀ x ∈ spent, x ≤ w.hwm ∧ (w.hwm - x < 64 → bitIsSet w.window (w.hwm - x) = true))

private theorem two_pow_pred (n : Nat) (hn : 0 < n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m => rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]

private theorem bit_of_add_pow (w d k : Nat) (hdk : d < 64) (hunset : bitIsSet w d = false) :
    bitIsSet (w + 2 ^ d) k = if k = d then true else bitIsSet w k := by
  have hbit0 : (w / 2 ^ d) % 2 = 0 := by
    unfold bitIsSet at hunset
    have hne : (w / 2 ^ d) % 2 ≠ 1 := by simpa [beq_iff_eq] using hunset
    omega
  by_cases hkd : k = d
  · subst hkd
    simp only [↓reduceIte, bitIsSet]
    have hdiv : (w + 2 ^ k) / 2 ^ k = w / 2 ^ k + 1 := by
      have hp : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [Nat.add_div_right w hp]
    rw [hdiv]
    have : (w / 2 ^ k + 1) % 2 = 1 := by omega
    simp [this]
  · simp only [hkd, ↓reduceIte, bitIsSet]
    by_cases hlt : k < d
    · have hpow : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : (w + 2 ^ d) / 2 ^ k = w / 2 ^ k + 2 ^ (d - k) := by
        rw [hpow, Nat.mul_comm (2 ^ k), Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      have heven : 2 ^ (d - k) % 2 = 0 := by
        rw [two_pow_pred (d - k) (by omega)]; omega
      rw [hdiv]
      have hmod : (w / 2 ^ k + 2 ^ (d - k)) % 2 = (w / 2 ^ k) % 2 := by omega
      rw [hmod]
    · have hgt : d < k := by omega
      have hpow : 2 ^ k = 2 ^ d * 2 ^ (k - d) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv_step : (w + 2 ^ d) / 2 ^ d = w / 2 ^ d + 1 :=
        Nat.add_div_right w (Nat.two_pow_pos d)
      have h2k : 2 ^ (k - d) = 2 * 2 ^ (k - d - 1) := two_pow_pred (k - d) (by omega)
      have hdiv_same : (w + 2 ^ d) / 2 ^ k = w / 2 ^ k := by
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_step]
        rw [h2k, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hpair : (w / 2 ^ d + 1) / 2 = (w / 2 ^ d) / 2 := by omega
        rw [hpair]
      rw [hdiv_same]

private theorem add_pow_lt_pow64 (w d : Nat) (hw : w < POW64_OTS) (hd : d < 64)
    (hunset : bitIsSet w d = false) :
    w + 2 ^ d < POW64_OTS := by
  have hbit0 : (w / 2 ^ d) % 2 = 0 := by
    unfold bitIsSet at hunset
    have hne : (w / 2 ^ d) % 2 ≠ 1 := by simpa [beq_iff_eq] using hunset
    omega
  have hpow : POW64_OTS = 2 ^ d * 2 ^ (64 - d) := by
    unfold POW64_OTS; rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hq_lt : w / 2 ^ d < 2 ^ (64 - d) := by
    rw [hpow] at hw
    exact Nat.div_lt_of_lt_mul hw
  have h2even : 2 ^ (64 - d) % 2 = 0 := by
    rw [two_pow_pred (64 - d) (by omega)]; omega
  have hq1_lt : w / 2 ^ d + 1 < 2 ^ (64 - d) := by omega
  have hdecomp : w = 2 ^ d * (w / 2 ^ d) + w % 2 ^ d := (Nat.div_add_mod w (2 ^ d)).symm
  have hrem : w % 2 ^ d < 2 ^ d := Nat.mod_lt w (Nat.two_pow_pos d)
  have hmul_le : 2 ^ d * (w / 2 ^ d + 1) + 2 ^ d ≤ 2 ^ d * 2 ^ (64 - d) := by
    have h1 : (w / 2 ^ d + 1) + 1 ≤ 2 ^ (64 - d) := by omega
    calc
      2 ^ d * (w / 2 ^ d + 1) + 2 ^ d = 2 ^ d * ((w / 2 ^ d + 1) + 1) := by
        rw [Nat.mul_add (2 ^ d) (w / 2 ^ d + 1) 1, Nat.mul_one]
      _ ≤ 2 ^ d * 2 ^ (64 - d) := Nat.mul_le_mul_left _ h1
  rw [hpow]
  have hrew : w + 2 ^ d = 2 ^ d * (w / 2 ^ d + 1) + w % 2 ^ d := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  omega

private theorem bit_of_shift_add_one (w shift k : Nat)
    (hsh_pos : 0 < shift) (_hsh_lt : shift < 64) (hk : k < 64) :
    bitIsSet (((w * 2 ^ shift) % POW64_OTS) + 1) k =
      if k = 0 then true
      else if k ≥ shift then bitIsSet w (k - shift)
      else false := by
  have heven_mod : (w * 2 ^ shift) % POW64_OTS % 2 = 0 := by
    have hp64 : POW64_OTS = 2 * 2 ^ 63 := by decide
    have hsh2 : 2 ^ shift = 2 * 2 ^ (shift - 1) := two_pow_pred shift hsh_pos
    have hdvd1 : 2 ∣ w * 2 ^ shift := by
      rw [hsh2, ← Nat.mul_assoc, Nat.mul_comm w 2, Nat.mul_assoc]
      exact Nat.dvd_mul_right 2 _
    have hdvd2 : 2 ∣ POW64_OTS := by rw [hp64]; exact Nat.dvd_mul_right 2 _
    have hdiv := Nat.div_add_mod (w * 2 ^ shift) POW64_OTS
    have hdvd_mod : 2 ∣ (w * 2 ^ shift) % POW64_OTS := by
      have hsub : (w * 2 ^ shift) % POW64_OTS = w * 2 ^ shift - POW64_OTS * ((w * 2 ^ shift) / POW64_OTS) := by omega
      rw [hsub]
      exact Nat.dvd_sub hdvd1 (Nat.dvd_trans hdvd2 (Nat.dvd_mul_right _ _))
    exact Nat.mod_eq_zero_of_dvd hdvd_mod
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, bitIsSet, Nat.pow_zero, Nat.div_one]
    have : (((w * 2 ^ shift) % POW64_OTS) + 1) % 2 = 1 := by omega
    simp [this]
  · simp only [hk0, ↓reduceIte]
    have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_pred k (by omega)
    have hdiv_add1 : (((w * 2 ^ shift) % POW64_OTS) + 1) / 2 ^ k =
        ((w * 2 ^ shift) % POW64_OTS) / 2 ^ k := by
      rw [hpowk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h2 : (((w * 2 ^ shift) % POW64_OTS) + 1) / 2 = ((w * 2 ^ shift) % POW64_OTS) / 2 := by omega
      rw [h2]
    have hmod_bit : (((w * 2 ^ shift) % POW64_OTS) / 2 ^ k) % 2 = ((w * 2 ^ shift) / 2 ^ k) % 2 := by
      have hp64 : POW64_OTS = 2 ^ k * 2 ^ (64 - k) := by
        unfold POW64_OTS; rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hq := (Nat.div_add_mod (w * 2 ^ shift) POW64_OTS).symm
      have hdiv_all : (w * 2 ^ shift) / 2 ^ k =
          2 ^ (64 - k) * ((w * 2 ^ shift) / POW64_OTS) + ((w * 2 ^ shift) % POW64_OTS) / 2 ^ k := by
        calc
          (w * 2 ^ shift) / 2 ^ k
              = (POW64_OTS * ((w * 2 ^ shift) / POW64_OTS) + (w * 2 ^ shift) % POW64_OTS) / 2 ^ k :=
                congrArg (· / 2 ^ k) hq
          _ = (2 ^ k * (2 ^ (64 - k) * ((w * 2 ^ shift) / POW64_OTS)) + (w * 2 ^ shift) % POW64_OTS) / 2 ^ k := by
                have hm := congrArg (· * ((w * 2 ^ shift) / POW64_OTS)) hp64
                rw [Nat.mul_assoc] at hm
                exact congrArg (fun z => (z + (w * 2 ^ shift) % POW64_OTS) / 2 ^ k) hm
          _ = 2 ^ (64 - k) * ((w * 2 ^ shift) / POW64_OTS) + ((w * 2 ^ shift) % POW64_OTS) / 2 ^ k :=
                Nat.mul_add_div (Nat.two_pow_pos k) _ _
      have heven64 : 2 ^ (64 - k) % 2 = 0 := by
        rw [two_pow_pred (64 - k) (by omega)]; omega
      rw [hdiv_all]
      have hm0 : (2 ^ (64 - k) * ((w * 2 ^ shift) / POW64_OTS)) % 2 = 0 := by
        rw [Nat.mul_mod, heven64, Nat.zero_mul, Nat.zero_mod]
      omega
    unfold bitIsSet
    rw [hdiv_add1, hmod_bit]
    by_cases hge : k ≥ shift
    · simp only [hge, ↓reduceIte]
      have hpow : 2 ^ k = 2 ^ shift * 2 ^ (k - shift) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hge]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos shift)]
    · simp only [hge, ↓reduceIte]
      have hpow : 2 ^ shift = 2 ^ k * 2 ^ (shift - k) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : (w * 2 ^ shift) / 2 ^ k = w * 2 ^ (shift - k) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      have heven : 2 ^ (shift - k) % 2 = 0 := by
        rw [two_pow_pred (shift - k) (by omega)]; omega
      rw [hdiv, Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod]
      decide

private theorem shifted_lt_pow64 (w shift : Nat) (hsh_pos : 0 < shift) :
    ((w * 2 ^ shift) % POW64_OTS) + 1 < POW64_OTS := by
  have hlt : (w * 2 ^ shift) % POW64_OTS < POW64_OTS := Nat.mod_lt _ (by decide)
  have heven : (w * 2 ^ shift) % POW64_OTS % 2 = 0 := by
    have hp64 : POW64_OTS = 2 * 2 ^ 63 := by decide
    have hsh2 : 2 ^ shift = 2 * 2 ^ (shift - 1) := two_pow_pred shift hsh_pos
    have hdvd1 : 2 ∣ w * 2 ^ shift := by
      rw [hsh2, ← Nat.mul_assoc, Nat.mul_comm w 2, Nat.mul_assoc]
      exact Nat.dvd_mul_right 2 _
    have hdvd2 : 2 ∣ POW64_OTS := by rw [hp64]; exact Nat.dvd_mul_right 2 _
    have hdiv := Nat.div_add_mod (w * 2 ^ shift) POW64_OTS
    have hdvd_mod : 2 ∣ (w * 2 ^ shift) % POW64_OTS := by
      have hsub : (w * 2 ^ shift) % POW64_OTS = w * 2 ^ shift - POW64_OTS * ((w * 2 ^ shift) / POW64_OTS) := by omega
      rw [hsub]
      exact Nat.dvd_sub hdvd1 (Nat.dvd_trans hdvd2 (Nat.dvd_mul_right _ _))
    exact Nat.mod_eq_zero_of_dvd hdvd_mod
  have hp64_even : POW64_OTS % 2 = 0 := by decide
  omega

/-- Master OTS Sliding Window Soundness Theorem (`ots_sliding_window_sound`, HIGH-R2-06):
    1. `OtsWindow.empty` validly tracks `[]`.
    2. For ANY state `w` tracking spent history `spent`, if `w.consumeLeaf leaf = some w'`,
       then `leaf ∉ spent` (STRICTLY ZERO REPLAYS POSSIBLE!), `w'.Tracks (leaf :: spent)`,
       with zero underflow and zero 64-bit shift overflow across ALL `u64` leaves (`0 .. u64::MAX`).
    3. Verified boundary cases: `leaf = 0`, `leaf = 64`, `0 -> 63` (replay `0` rejected),
       `0 -> 64` (replay `0` rejected), and `u64::MAX`! -/
theorem ots_sliding_window_sound :
    OtsWindow.empty.Tracks [] ∧
    (∀ (w w' : OtsWindow) (spent : List Nat) (leaf : Nat),
      w.Tracks spent →
      w.consumeLeaf leaf = some w' →
      leaf ∉ spent ∧ w'.Tracks (leaf :: spent)) ∧
    -- Concrete boundary proofs (0, 64, 0->63, 0->64, u64::MAX)
    (OtsWindow.empty.consumeLeaf 0 = some { hwm := 0, window := 1 }) ∧
    (OtsWindow.empty.consumeLeaf 64 = some { hwm := 64, window := 1 }) ∧
    ((OtsWindow.empty.consumeLeaf 0 >>= (·.consumeLeaf 63) >>= (·.consumeLeaf 0)) = none) ∧
    ((OtsWindow.empty.consumeLeaf 0 >>= (·.consumeLeaf 64) >>= (·.consumeLeaf 0)) = none) ∧
    (({ hwm := U64_MAX - 1, window := 1 } : OtsWindow).consumeLeaf U64_MAX =
      some { hwm := U64_MAX, window := 3 }) := by
  refine ⟨⟨by decide, by decide, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ h => by cases h⟩, ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  intro w w' spent leaf htr hcons
  rcases htr with ⟨hw_lt, hhwm_le, hzero_iff, hspent⟩
  unfold OtsWindow.consumeLeaf at hcons
  split at hcons
  · cases hcons
  · rename_i hleaf_le
    split at hcons
    · -- Case 1: empty window (`w.window = 0`), accepts leaf in `0..=64` (including `0`!)
      rename_i hw0
      have hsp_nil : spent = [] := hzero_iff.mp hw0
      split at hcons
      · cases hcons
      · injection hcons with hE; subst hE
        subst hsp_nil
        refine ⟨by simp, by dsimp only; exact (by decide : 1 < POW64_OTS), by dsimp only; omega,
          ⟨(fun h => by cases h), (fun h => by cases h)⟩, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact ⟨Nat.le_refl _, fun _ => by simp [bitIsSet]⟩
    · rename_i hw_ne0
      split at hcons
      · -- Case 2: forward jump (`leaf > w.hwm`)
        rename_i hgt
        dsimp only at hcons
        split at hcons
        · cases hcons
        · injection hcons with hE; subst hE
          rename_i hsh_le
          have hnot_in : leaf ∉ spent := by
            intro hmem
            have hle := (hspent leaf hmem).1
            omega
          refine ⟨hnot_in, ?_, by dsimp only; omega, ?_, ?_⟩
          · dsimp only
            split
            · exact (by decide : 1 < POW64_OTS)
            · exact shifted_lt_pow64 w.window (leaf - w.hwm) (by omega)
          · constructor
            · intro hz
              dsimp only at hz
              split at hz
              · cases hz
              · omega
            · intro hc; cases hc
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · refine ⟨Nat.le_refl _, fun _ => ?_⟩
              dsimp only
              simp only [Nat.sub_self]
              split
              · simp [bitIsSet]
              · rename_i hsh64
                rw [bit_of_shift_add_one w.window (x - w.hwm) 0 (by omega) (by omega) (by decide)]
                simp
            · have hx_old := hspent x htl
              refine ⟨by dsimp only; omega, fun hlt64 => ?_⟩
              dsimp only at hlt64 ⊢
              split
              · rename_i hsh64; omega
              · rename_i hsh64
                rw [bit_of_shift_add_one w.window (leaf - w.hwm) (leaf - x) (by omega) (by omega) hlt64]
                have hne0 : ¬(leaf - x = 0) := by omega
                have hge_sh : leaf - x ≥ leaf - w.hwm := by omega
                simp only [hne0, hge_sh, ↓reduceIte]
                have hsub_eq : leaf - x - (leaf - w.hwm) = w.hwm - x := by omega
                rw [hsub_eq]
                exact hx_old.2 (by omega)
      · -- Case 3: in-window back-fill (`leaf <= w.hwm`)
        rename_i hle
        dsimp only at hcons
        split at hcons
        · cases hcons
        · rename_i hdel_lt
          split at hcons
          · cases hcons
          · injection hcons with hE; subst hE
            rename_i hunset_not
            have hunset : bitIsSet w.window (w.hwm - leaf) = false := by
              cases hb : bitIsSet w.window (w.hwm - leaf)
              · rfl
              · exact False.elim (hunset_not hb)
            have hnot_in : leaf ∉ spent := by
              intro hmem
              have hbit := (hspent leaf hmem).2 (by omega)
              rw [hbit] at hunset
              cases hunset
            refine ⟨hnot_in, add_pow_lt_pow64 w.window (w.hwm - leaf) hw_lt (by omega) hunset,
              hhwm_le, ?_, ?_⟩
            · constructor
              · intro hz
                dsimp only at hz
                have hpos : 0 < 2 ^ (w.hwm - leaf) := Nat.two_pow_pos _
                omega
              · intro hc; cases hc
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · refine ⟨by dsimp only; omega, fun _ => ?_⟩
                dsimp only
                rw [bit_of_add_pow w.window (w.hwm - x) (w.hwm - x) (by omega) hunset]
                simp
              · have hx_old := hspent x htl
                refine ⟨hx_old.1, fun hlt64 => ?_⟩
                dsimp only at hlt64 ⊢
                rw [bit_of_add_pow w.window (w.hwm - leaf) (w.hwm - x) (by omega) hunset]
                split
                · rfl
                · exact hx_old.2 hlt64

-- ============================================================================
-- 2. KernelCommitGate State Machine & All 10 Atomic Invariants (Blueprint v3 §4.2)
-- ============================================================================

inductive SafetyFreezeState where
  | active
  | frozen (qcDigest : Nat)
  deriving Repr, DecidableEq

inductive EpochPhase where
  | active (epoch : Nat)
  | resharingDrain (fromEpoch toEpoch : Nat)
  deriving Repr, DecidableEq

structure ReplayContext where
  chainId : Nat
  shardId : Nat
  epoch : Nat
  poolId : Nat
  domainTag : Nat
  deriving Repr, DecidableEq

structure VerifiedQuorumCert where
  digest : Nat
  voteCount : Nat
  ctx : ReplayContext
  deriving Repr, DecidableEq

structure KernelStateHeader where
  chainId : Nat
  shardId : Nat
  height : Nat
  epoch : Nat
  view : Nat
  activeCommitteeRoot : Nat
  epochPhase : EpochPhase
  freezeState : SafetyFreezeState
  ledger : LedgerState
  bondedBalances : List (Nat × Nat)
  mstRootSum : Nat
  lockState : LockState
  bftParams : BftParams
  otsWindow : OtsWindow
  otsSpentHistory : List Nat
  lastCommitNonce : Nat
  popUsedReceipts : List Nat
  slashedValidators : List Nat
  unbondedValidators : List Nat
  spentShieldNullifiers : List Nat
  ckptDirtyPending : Bool
  deriving Repr, DecidableEq

/-- Canonical genesis kernel header for `(chainId, shardId, bftParams, activeCommitteeRoot)`. -/
def KernelStateHeader.genesis (chainId shardId : Nat) (p : BftParams)
    (activeCommitteeRoot : Nat := 0) : KernelStateHeader :=
  { chainId := chainId
    shardId := shardId
    height := 0
    epoch := 0
    view := 0
    activeCommitteeRoot := activeCommitteeRoot
    epochPhase := .active 0
    freezeState := .active
    ledger := LedgerState.genesis
    bondedBalances := []
    mstRootSum := 0
    lockState := LockState.genesis
    bftParams := p
    otsWindow := OtsWindow.empty
    otsSpentHistory := []
    lastCommitNonce := 0
    popUsedReceipts := []
    slashedValidators := []
    unbondedValidators := []
    spentShieldNullifiers := []
    ckptDirtyPending := false }

/-- ALL 10 atomic `KernelCommitGate` invariants + integrated per-account bonded custody
    (`Blueprint v3 Section 4.2`, `HIGH-02`, `FRM-01`). -/
def CommitGateInvariant (st : KernelStateHeader) : Prop :=
  -- 1. Global supply conservation & epoch ceiling + turnstile bounds
  ValidInvariant st.ledger ∧
  -- 2. Incremental MST sum exact equality with Express balances sum
  st.mstRootSum = st.ledger.expressBalancesSum ∧
  -- 3. Logical epoch synchronization (zero wall-clock SystemTime)
  st.ledger.epoch = st.epoch ∧
  -- 4. Valid BFT committee parameters & monotonic LockState
  st.bftParams.isValid = true ∧ st.lockState.Valid ∧
  -- 5. 0-safe OTS sliding window zero-replay tracking invariant
  st.otsWindow.Tracks st.otsSpentHistory ∧
  -- 6. Two-phase epoch barrier consistency
  (match st.epochPhase with
    | .active e => e = st.epoch
    | .resharingDrain e1 e2 => e1 = st.epoch ∧ e2 = st.epoch + 1) ∧
  -- 7. Canonical Slash -> Unbond intra-block safety (no slashed validator unbonds slashed stake)
  (∀ v ∈ st.unbondedValidators, v ∉ st.slashedValidators) ∧
  -- 8. Monotonic logical height bound
  st.lockState.committedHeight ≤ st.height ∧
  -- 9. Exact 64-bit OTS window bound
  st.otsWindow.window < POW64_OTS ∧
  -- 10. Ironwood draining pool solvency conservation
  (∀ d ∈ st.ledger.drainingPools, d.totalWithdrawn + d.locked = d.totalDeposited) ∧
  -- 11. Per-account bonded custody conservation integrated directly into KernelStateHeader (`FRM-01`)
  (uniqueKeys st.bondedBalances ∧ assocSum st.bondedBalances = st.ledger.supply.totalBonded)

/-- Check `VerifiedQuorumCert` ReplayContext + quorum size + payload digest binding. -/
def qcMatchesHeader (st : KernelStateHeader) (qc : VerifiedQuorumCert) (expectedDigest : Nat) : Bool :=
  qc.digest == expectedDigest &&
  qc.ctx.chainId == st.chainId &&
  qc.ctx.shardId == st.shardId &&
  qc.ctx.epoch == st.epoch &&
  qc.voteCount ≥ st.bftParams.threshold &&
  qc.voteCount ≤ st.bftParams.committeeSize

/-- Canonical authenticated wave operations input committed by `computeWaveOpsRoot`, explicitly
    binding `VerifiedAuth::context()` and `withdraw_qc.{context, committee_root, bft_params}`
    (`KRN-01`, `FRM-01`, `AUD-LOW-02`). -/
structure WaveOpsInput where
  authPayloadDigest : Nat
  authSignerAddr : Nat
  authOtsLeaf : Nat
  authContext : ReplayContext
  withdrawQcDigest : Nat
  withdrawQcHeight : Nat
  withdrawQcView : Nat
  withdrawQcContext : ReplayContext
  withdrawQcCommitteeRoot : Nat
  withdrawQcBftParams : BftParams
  deriving Repr, DecidableEq

/-- Canonical injective encoding of a `ReplayContext` into field words. -/
def encodeReplayContext (ctx : ReplayContext) : List Nat :=
  [ctx.chainId, ctx.shardId, ctx.epoch, ctx.poolId, ctx.domainTag]

/-- Canonical injective encoding of `BftParams` (`committeeSize, maxFaults, threshold`). -/
def encodeBftParams (p : BftParams) : List Nat :=
  [p.committeeSize, p.maxFaults, p.threshold]

/-- Canonical injective wave-operations commitment mirroring Rust `compute_wave_ops_root` V4
    (`KRN-01`, `FRM-01`, `AUD-LOW-02`), strictly committing to `authContext`, `withdrawQcContext`,
    `withdrawQcCommitteeRoot`, and `withdrawQcBftParams` alongside payload digest, signer address,
    and OTS leaf. -/
def computeWaveOpsRoot (ops : WaveOpsInput) : List Nat :=
  [ ops.authPayloadDigest, ops.authSignerAddr, ops.authOtsLeaf ] ++
  encodeReplayContext ops.authContext ++
  [ ops.withdrawQcDigest, ops.withdrawQcHeight, ops.withdrawQcView ] ++
  encodeReplayContext ops.withdrawQcContext ++
  [ ops.withdrawQcCommitteeRoot ] ++
  encodeBftParams ops.withdrawQcBftParams

/-- Claimed canonical post-state header fields checked before permitting safety freeze
    (`CRITICAL-01`, `KRN-01`, `AUD-LOW-02`, mirroring `parse_claimed_header_binding` in
    `commit_gate.rs`). -/
structure ClaimedHeaderCheck where
  headerHash : Nat
  chainId : Nat
  shardId : Nat
  height : Nat
  view : Nat
  prevHeaderHash : Nat
  activeCommitteeRoot : Nat
  txRoot : List Nat
  deriving Repr, DecidableEq

/-- Exact outcome of the Ring 2 wave staging freeze gate (`CRITICAL-01`, `KRN-01`). -/
inductive StageFreezeDecision where
  | accepted
  | rejectUnbound
  | rejectStaleHeight
  | rejectStaleView
  | freezeByzantineQuorum (evidenceDigest : Nat)
  deriving Repr, DecidableEq

/-- Pre-freeze canonical header binding predicate mirroring `commit_gate.rs::stage_wave_inner`:
    returns `true` ONLY when `claimed` hashes to `qc.digest` AND commits to `(st.chainId,
    st.shardId, st.height + 1, proposalView, currentHeaderHash, st.activeCommitteeRoot,
    proposalOpsRoot)`. -/
def claimedHeaderCanonicallyBound (st : KernelStateHeader) (currentHeaderHash : Nat)
    (qc : VerifiedQuorumCert) (proposalView : Nat) (proposalOpsRoot : List Nat)
    (claimed : Option ClaimedHeaderCheck) : Bool :=
  match claimed with
  | none => false
  | some ch =>
    (ch.headerHash == qc.digest) &&
    (ch.chainId == st.chainId) &&
    (ch.shardId == st.shardId) &&
    (ch.height == st.height + 1) &&
    (ch.view == proposalView) &&
    (ch.prevHeaderHash == currentHeaderHash) &&
    (ch.activeCommitteeRoot == st.activeCommitteeRoot) &&
    (ch.txRoot == proposalOpsRoot)

/-- Exact Rust decision model for `stage_wave_inner` (`CRITICAL-01`, `KRN-01`, `FRM-01`),
    wired directly into `stepCommitGate`'s `emergencySafetyFreeze` transition:
    1. Context/QC mismatch -> `rejectUnbound` (never freezes).
    2. `proposalHeight ≠ st.height + 1` -> `rejectStaleHeight` (never freezes).
    3. `st.lockState.hasLock = true ∧ proposalView < st.lockState.lockedView` ->
       `rejectStaleView` (never freezes).
    4. Execution succeeds -> `accepted`.
    5. Execution fails -> ONLY freezes when `claimedHeaderCanonicallyBound = true`;
       otherwise returns non-freezing `rejectUnbound`. -/
def evaluateStageWaveFreezeGate (st : KernelStateHeader) (currentHeaderHash : Nat)
    (qc : VerifiedQuorumCert) (proposalHeight proposalView proposedHash : Nat)
    (proposalOpsRoot : List Nat)
    (claimed : Option ClaimedHeaderCheck) (executionValid : Bool) : StageFreezeDecision :=
  if !qcMatchesHeader st qc proposedHash then
    .rejectUnbound
  else if proposalHeight ≠ st.height + 1 then
    .rejectStaleHeight
  else if st.lockState.hasLock = true ∧ proposalView < st.lockState.lockedView then
    .rejectStaleView
  else if executionValid then
    .accepted
  else if claimedHeaderCanonicallyBound st currentHeaderHash qc proposalView proposalOpsRoot claimed then
    .freezeByzantineQuorum qc.digest
  else
    .rejectUnbound

/-- Executable `KernelCommitGate` actions covering all 10 invariants, integrated per-account
    bonded custody (`HIGH-02`, `FRM-01`), wave-gated pool creation (`MED-02`), anti-replay
    shielded deposits/withdrawals (`CRIT-01`), and `evaluateStageWaveFreezeGate`-wired safety
    freezing (`KRN-01`, `FRM-01`). -/
inductive CommitAction where
  | normalExpressCommit (leaf feeAmount : Nat) (qc : VerifiedQuorumCert)
      (proposedHeaderHash commitNonce : Nat)
  | commitCheckpointMst
  | authBondAcct (signer acct amount otsLeaf : Nat) (qc : VerifiedQuorumCert)
      (proposedHeaderHash commitNonce : Nat)
  | authUnbondAcct (signer acct amount otsLeaf : Nat) (qc : VerifiedQuorumCert)
      (proposedHeaderHash commitNonce : Nat)
  | slashBondedAcct (acct amount : Nat)
  | slashThenUnbondBlock (toSlash : List Nat) (toUnbond : List Nat)
      (slashTarget unbondTarget slashAmt unbondAmt : Nat)
  | openShieldedPool (supplyCap : Nat) (qc : VerifiedQuorumCert)
      (proposedHeaderHash commitNonce : Nat)
  | shieldDeposit (poolIdx amount feeAmount otsLeaf : Nat) (qc : VerifiedQuorumCert)
      (proposedHeaderHash commitNonce : Nat)
  | shieldWithdraw (poolIdx amount feeAmount otsLeaf withdrawNullifier : Nat)
      (qc : VerifiedQuorumCert) (proposedHeaderHash commitNonce : Nat)
  | drainWithdraw (drainIdx amount feeAmount otsLeaf withdrawNullifier : Nat)
      (qc : VerifiedQuorumCert) (proposedHeaderHash commitNonce : Nat)
  | triggerTurnstileSolvencyAnomaly (poolIdx : Nat)
  | spdzF1AbortRotate (poolIdx : Nat)
  | emergencySafetyFreeze (currentHeaderHash : Nat) (qc : VerifiedQuorumCert)
      (proposalHeight proposalView proposedHeaderHash : Nat)
      (ops : WaveOpsInput) (claimed : Option ClaimedHeaderCheck)
  | beginEpochResharing
  | finalizeEpochBarrier
  | submitPopReceipt (commitHeight beaconRevealHeight receiptId : Nat)
  deriving Repr, DecidableEq

/-- Canonical intra-block `Slash -> Unbond` filter: removes any slashed validator from
    the unbonding set BEFORE executing unbond payouts (HIGH-08). -/
def filterUnbondAfterSlash (slashed : List Nat) (candidates : List Nat) : List Nat :=
  candidates.filter (fun v => !slashed.contains v)

/-- Debit `amt` from `acct` in `bondedBalances` when `amt > 0` (`FRM-01`). -/
def debitBondIfPos (m : List (Nat × Nat)) (acct amt : Nat) : List (Nat × Nat) :=
  if amt = 0 then m else assocSet m acct (assocGet m acct - amt)

private theorem debitBondIfPos_props (m : List (Nat × Nat)) (acct amt : Nat)
    (hu : uniqueKeys m) (hle : amt ≤ assocGet m acct) :
    uniqueKeys (debitBondIfPos m acct amt) ∧
    assocSum (debitBondIfPos m acct amt) = assocSum m - amt := by
  unfold debitBondIfPos
  split
  · rename_i hz; subst hz; exact ⟨hu, by omega⟩
  · have hget_le := assocGet_le_assocSum m acct
    have hsum := assocSum_assocSet_exact m acct (assocGet m acct - amt) hu
    exact ⟨assocSet_preserves_uniqueKeys _ _ _ hu, by omega⟩

/-- Execute a single atomic `KernelCommitGate` state transition. -/
def stepCommitGate (st : KernelStateHeader) (act : CommitAction) : Option KernelStateHeader :=
  match act with
  | .normalExpressCommit leaf feeAmount qc proposedHash commitNonce =>
    -- Frozen state ALWAYS rejects normal commits!
    if st.freezeState ≠ .active then none
    else if feeAmount < MIN_BASE_FEE_VERN then none
    else if commitNonce ≤ st.lastCommitNonce then none
    else if !qcMatchesHeader st qc proposedHash then none
    else
      match st.otsWindow.consumeLeaf leaf with
      | none => none
      | some w' =>
        match stepLedger st.ledger (.expressTransfer feeAmount) with
        | none => none
        | some ledger' =>
          some { st with
            height := st.height + 1
            ledger := ledger'
            mstRootSum := ledger'.expressBalancesSum
            otsWindow := w'
            otsSpentHistory := leaf :: st.otsSpentHistory
            lastCommitNonce := commitNonce
            ckptDirtyPending := true }
  | .commitCheckpointMst =>
    if st.freezeState ≠ .active then none
    else
      some { st with
        mstRootSum := st.ledger.expressBalancesSum
        ckptDirtyPending := false }
  | .authBondAcct signer acct amount otsLeaf qc proposedHash commitNonce =>
    if st.freezeState ≠ .active then none
    else if signer ≠ acct then none
    else if commitNonce ≤ st.lastCommitNonce then none
    else if !qcMatchesHeader st qc proposedHash then none
    else
      match st.otsWindow.consumeLeaf otsLeaf with
      | none => none
      | some w' =>
        match stepLedger st.ledger (.bondExpress amount) with
        | none => none
        | some ledger' =>
          let curBond := assocGet st.bondedBalances acct
          some { st with
            height := st.height + 1
            ledger := ledger'
            bondedBalances := assocSet st.bondedBalances acct (curBond + amount)
            mstRootSum := ledger'.expressBalancesSum
            otsWindow := w'
            otsSpentHistory := otsLeaf :: st.otsSpentHistory
            lastCommitNonce := commitNonce
            ckptDirtyPending := true }
  | .authUnbondAcct signer acct amount otsLeaf qc proposedHash commitNonce =>
    if st.freezeState ≠ .active then none
    else if signer ≠ acct ∨ st.slashedValidators.contains acct then none
    else if commitNonce ≤ st.lastCommitNonce then none
    else if !qcMatchesHeader st qc proposedHash then none
    else
      let curBond := assocGet st.bondedBalances acct
      if amount > curBond then none
      else
        match st.otsWindow.consumeLeaf otsLeaf with
        | none => none
        | some w' =>
          match stepLedger st.ledger (.unbondExpress amount) with
          | none => none
          | some ledger' =>
            some { st with
              height := st.height + 1
              ledger := ledger'
              bondedBalances := assocSet st.bondedBalances acct (curBond - amount)
              mstRootSum := ledger'.expressBalancesSum
              otsWindow := w'
              otsSpentHistory := otsLeaf :: st.otsSpentHistory
              lastCommitNonce := commitNonce
              ckptDirtyPending := true }
  | .slashBondedAcct acct amount =>
    if st.freezeState ≠ .active then none
    else if st.unbondedValidators.contains acct then none
    else
      let curBond := assocGet st.bondedBalances acct
      if amount > curBond then none
      else
        let afterSlash :=
          if amount = 0 then some st.ledger
          else stepLedger st.ledger (.slashBond amount)
        match afterSlash with
        | none => none
        | some ledger' =>
          some { st with
            ledger := ledger'
            bondedBalances := assocSet st.bondedBalances acct (curBond - amount)
            mstRootSum := ledger'.expressBalancesSum
            slashedValidators := acct :: st.slashedValidators
            ckptDirtyPending := true }
  | .slashThenUnbondBlock toSlash toUnbond slashTarget unbondTarget slashAmt unbondAmt =>
    if st.freezeState ≠ .active then none
    else
      -- Step 1: Slash FIRST (canonical intra-block order!)
      let allSlashed := toSlash ++ st.slashedValidators
      let safeUnbond := filterUnbondAfterSlash allSlashed toUnbond
      -- AUD-MED-01: Forbid economic custody unbonding for ANY validator in `allSlashed`
      -- and couple positive unbond/slash custody strictly to `safeUnbond`/`allSlashed`.
      if unbondAmt > 0 ∧ (allSlashed.contains unbondTarget = true ∨ safeUnbond.contains unbondTarget = false) then none
      else if slashAmt > 0 ∧ allSlashed.contains slashTarget = false then none
      else
        let curSlashBond := assocGet st.bondedBalances slashTarget
        if slashAmt > curSlashBond then none
        else
          let bonded1 := debitBondIfPos st.bondedBalances slashTarget slashAmt
          let afterSlash :=
            if slashAmt = 0 then some st.ledger
            else stepLedger st.ledger (.slashBond slashAmt)
          match afterSlash with
          | none => none
          | some l1 =>
            let curUnbondBond := assocGet bonded1 unbondTarget
            if unbondAmt > curUnbondBond then none
            else
              let bonded2 := debitBondIfPos bonded1 unbondTarget unbondAmt
              let afterUnbond :=
                if unbondAmt = 0 then some l1
                else stepLedger l1 (.unbondExpress unbondAmt)
              match afterUnbond with
              | none => none
              | some l2 =>
                -- Ensure previously unbonded validators are not newly slashed retroactively in-block
                if st.unbondedValidators.any (fun v => toSlash.contains v) then none
                else
                  some { st with
                    ledger := l2
                    bondedBalances := bonded2
                    mstRootSum := l2.expressBalancesSum
                    slashedValidators := allSlashed
                    unbondedValidators := safeUnbond ++ st.unbondedValidators
                    ckptDirtyPending := true }
  | .openShieldedPool supplyCap qc proposedHash commitNonce =>
    if st.freezeState ≠ .active then none
    else if commitNonce ≤ st.lastCommitNonce then none
    else if !qcMatchesHeader st qc proposedHash then none
    else
      match stepLedger st.ledger (.openActivePool supplyCap) with
      | none => none
      | some ledger' =>
        some { st with
          height := st.height + 1
          ledger := ledger'
          mstRootSum := ledger'.expressBalancesSum
          lastCommitNonce := commitNonce }
  | .shieldDeposit poolIdx amount feeAmount otsLeaf qc proposedHash commitNonce =>
    if st.freezeState ≠ .active then none
    else if commitNonce ≤ st.lastCommitNonce then none
    else if !qcMatchesHeader st qc proposedHash then none
    else
      match st.otsWindow.consumeLeaf otsLeaf with
      | none => none
      | some w' =>
        match stepLedger st.ledger (.shieldDeposit poolIdx amount feeAmount) with
        | none => none
        | some ledger' =>
          some { st with
            height := st.height + 1
            ledger := ledger'
            mstRootSum := ledger'.expressBalancesSum
            otsWindow := w'
            otsSpentHistory := otsLeaf :: st.otsSpentHistory
            lastCommitNonce := commitNonce
            ckptDirtyPending := true }
  | .shieldWithdraw poolIdx amount feeAmount otsLeaf withdrawNullifier qc proposedHash commitNonce =>
    if st.freezeState ≠ .active then none
    else if commitNonce ≤ st.lastCommitNonce then none
    else if !qcMatchesHeader st qc proposedHash then none
    else if st.spentShieldNullifiers.contains withdrawNullifier then none
    else
      match st.otsWindow.consumeLeaf otsLeaf with
      | none => none
      | some w' =>
        match stepLedger st.ledger (.shieldWithdrawActive poolIdx amount feeAmount) with
        | none => none
        | some ledger' =>
          some { st with
            height := st.height + 1
            ledger := ledger'
            mstRootSum := ledger'.expressBalancesSum
            otsWindow := w'
            otsSpentHistory := otsLeaf :: st.otsSpentHistory
            lastCommitNonce := commitNonce
            spentShieldNullifiers := withdrawNullifier :: st.spentShieldNullifiers
            ckptDirtyPending := true }
  | .drainWithdraw drainIdx amount feeAmount otsLeaf withdrawNullifier qc proposedHash commitNonce =>
    -- AUD-LOW-02: Route draining-pool withdrawals through CommitGate with full QC, OTS, and
    -- nullifier anti-replay enforcement (matching Rust `TurnstileRegistry::withdraw`).
    if st.freezeState ≠ .active then none
    else if commitNonce ≤ st.lastCommitNonce then none
    else if !qcMatchesHeader st qc proposedHash then none
    else if st.spentShieldNullifiers.contains withdrawNullifier then none
    else
      match st.otsWindow.consumeLeaf otsLeaf with
      | none => none
      | some w' =>
        match stepLedger st.ledger (.drainWithdraw drainIdx amount feeAmount) with
        | none => none
        | some ledger' =>
          some { st with
            height := st.height + 1
            ledger := ledger'
            mstRootSum := ledger'.expressBalancesSum
            otsWindow := w'
            otsSpentHistory := otsLeaf :: st.otsSpentHistory
            lastCommitNonce := commitNonce
            spentShieldNullifiers := withdrawNullifier :: st.spentShieldNullifiers
            ckptDirtyPending := true }
  | .triggerTurnstileSolvencyAnomaly poolIdx =>
    if st.freezeState ≠ .active then none
    else
      match stepLedger st.ledger (.migrateToDrainOnly poolIdx) with
      | none => none
      | some ledger' =>
        some { st with
          ledger := ledger'
          mstRootSum := ledger'.expressBalancesSum }
  | .spdzF1AbortRotate poolIdx =>
    if st.freezeState ≠ .active then none
    else
      -- f = 1 SPDZ abort slashes cheater & rotates spdz_epoch on SAME pool; NEVER freezes L1!
      match stepLedger st.ledger (.rotateSpdzEpochOnF1Abort poolIdx) with
      | none => none
      | some ledger' =>
        some { st with ledger := ledger' }
  | .emergencySafetyFreeze currentHeaderHash qc proposalHeight proposalView proposedHash ops claimed =>
    -- CRITICAL-01 / KRN-01 / FRM-01 / AUD-LOW-02: Once frozen, freeze evidence is immutable.
    -- evaluateStageWaveFreezeGate is wired DIRECTLY into stepCommitGate, checking freezeState == .active,
    -- qcMatchesHeader, proposalHeight, lockState view, AND claimedHeaderCanonicallyBound
    -- against computeWaveOpsRoot(ops) BEFORE freezing!
    if st.freezeState ≠ .active then none
    else
      match evaluateStageWaveFreezeGate st currentHeaderHash qc proposalHeight proposalView
        proposedHash (computeWaveOpsRoot ops) claimed false with
      | .freezeByzantineQuorum ev => some { st with freezeState := .frozen ev }
      | _ => none
  | .beginEpochResharing =>
    if st.freezeState ≠ .active then none
    else
      match st.epochPhase with
      | .active e =>
        some { st with epochPhase := .resharingDrain e (e + 1) }
      | .resharingDrain _ _ => none
  | .finalizeEpochBarrier =>
    if st.freezeState ≠ .active then none
    else
      match st.epochPhase with
      | .resharingDrain _ eNext =>
        match stepLedger st.ledger .advanceEpoch with
        | none => none
        | some ledger' =>
          some { st with
            epoch := eNext
            epochPhase := .active eNext
            ledger := ledger'
            mstRootSum := ledger'.expressBalancesSum }
      | .active _ => none
  | .submitPopReceipt commitHeight beaconRevealHeight receiptId =>
    if st.freezeState ≠ .active then none
    else if commitHeight ≥ beaconRevealHeight then none
    else if st.popUsedReceipts.contains receiptId then none
    else
      some { st with popUsedReceipts := receiptId :: st.popUsedReceipts }

-- Helper lemmas for `stepLedger` epoch & totalBonded preservation
private theorem stepLedger_express_props (l l' : LedgerState) (fee : Nat)
    (h : stepLedger l (.expressTransfer fee) = some l') :
    l'.epoch = l.epoch ∧ l'.supply.totalBonded = l.supply.totalBonded := by
  simp only [stepLedger] at h; split at h
  · cases h
  · injection h with hE; subst hE; exact ⟨rfl, rfl⟩

private theorem stepLedger_bond_props (l l' : LedgerState) (amt : Nat)
    (h : stepLedger l (.bondExpress amt) = some l') :
    l'.epoch = l.epoch ∧ l'.supply.totalBonded = l.supply.totalBonded + amt := by
  simp only [stepLedger] at h; split at h
  · cases h
  · injection h with hE; subst hE; exact ⟨rfl, rfl⟩

private theorem stepLedger_slash_props (l l' : LedgerState) (amt : Nat)
    (h : stepLedger l (.slashBond amt) = some l') :
    l'.epoch = l.epoch ∧ l'.supply.totalBonded = l.supply.totalBonded - amt := by
  simp only [stepLedger] at h; split at h
  · cases h
  · injection h with hE; subst hE; exact ⟨rfl, rfl⟩

private theorem stepLedger_unbond_props (l l' : LedgerState) (amt : Nat)
    (h : stepLedger l (.unbondExpress amt) = some l') :
    l'.epoch = l.epoch ∧ l'.supply.totalBonded = l.supply.totalBonded - amt := by
  simp only [stepLedger] at h; split at h
  · cases h
  · injection h with hE; subst hE; exact ⟨rfl, rfl⟩

private theorem stepLedger_migrate_props (l l' : LedgerState) (idx : Nat)
    (h : stepLedger l (.migrateToDrainOnly idx) = some l') :
    l'.epoch = l.epoch ∧ l'.supply.totalBonded = l.supply.totalBonded := by
  simp only [stepLedger] at h
  cases hg : l.activePools[idx]? with
  | none => rw [hg] at h; cases h
  | some _ => rw [hg] at h; injection h with hE; subst hE; exact ⟨rfl, rfl⟩

private theorem stepLedger_rotate_props (l l' : LedgerState) (idx : Nat)
    (h : stepLedger l (.rotateSpdzEpochOnF1Abort idx) = some l') :
    l'.epoch = l.epoch ∧ l'.expressBalancesSum = l.expressBalancesSum ∧
    l'.supply.totalBonded = l.supply.totalBonded := by
  simp only [stepLedger] at h
  cases hg : l.activePools[idx]? with
  | none => rw [hg] at h; cases h
  | some _ => rw [hg] at h; injection h with hE; subst hE; exact ⟨rfl, rfl, rfl⟩

private theorem stepLedger_openPool_props (l l' : LedgerState) (cap : Nat)
    (h : stepLedger l (.openActivePool cap) = some l') :
    l'.epoch = l.epoch ∧ l'.supply.totalBonded = l.supply.totalBonded := by
  simp only [stepLedger] at h; split at h
  · cases h
  · injection h with hE; subst hE; exact ⟨rfl, rfl⟩

private theorem stepLedger_shieldDep_props (l l' : LedgerState) (idx amt fee : Nat)
    (h : stepLedger l (.shieldDeposit idx amt fee) = some l') :
    l'.epoch = l.epoch ∧ l'.supply.totalBonded = l.supply.totalBonded := by
  simp only [stepLedger] at h
  cases hg : l.activePools[idx]? with
  | none => rw [hg] at h; cases h
  | some p =>
    rw [hg] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with hE; subst hE; exact ⟨rfl, rfl⟩

private theorem stepLedger_shieldWd_props (l l' : LedgerState) (idx amt fee : Nat)
    (h : stepLedger l (.shieldWithdrawActive idx amt fee) = some l') :
    l'.epoch = l.epoch ∧ l'.supply.totalBonded = l.supply.totalBonded := by
  simp only [stepLedger] at h
  cases hg : l.activePools[idx]? with
  | none => rw [hg] at h; cases h
  | some p =>
    rw [hg] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · injection h with hE; subst hE; exact ⟨rfl, rfl⟩

private theorem stepLedger_drainWd_props (l l' : LedgerState) (idx amt fee : Nat)
    (h : stepLedger l (.drainWithdraw idx amt fee) = some l') :
    l'.epoch = l.epoch ∧ l'.supply.totalBonded = l.supply.totalBonded := by
  simp only [stepLedger] at h
  cases hg : l.drainingPools[idx]? with
  | none => rw [hg] at h; cases h
  | some d =>
    rw [hg] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · injection h with hE; subst hE; exact ⟨rfl, rfl⟩

private theorem stepLedger_advance_props (l l' : LedgerState)
    (h : stepLedger l .advanceEpoch = some l') :
    l'.epoch = l.epoch + 1 ∧ l'.supply.totalBonded = l.supply.totalBonded := by
  simp only [stepLedger] at h; injection h with hE; subst hE; exact ⟨rfl, rfl⟩

/-- Master Invariant Preservation Theorem (`commit_gate_preserves_all_invariants` /
    `commit_preserves_all_10_invariants`):
    EVERY legal `KernelCommitGate` transition preserves ALL 10 atomic invariants + integrated
    per-account bonded custody conservation! -/
theorem commit_gate_preserves_all_invariants (st st' : KernelStateHeader) (act : CommitAction)
    (hinv : CommitGateInvariant st) (hstep : stepCommitGate st act = some st') :
    CommitGateInvariant st' := by
  rcases hinv with ⟨hled, hmst, hep, hbft, hlock, hots, hphase, hsu, hht, hwin, hdrain, ⟨huB, hsumB⟩⟩
  cases act with
  | normalExpressCommit leaf feeAmount qc proposedHash commitNonce =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hc : st.otsWindow.consumeLeaf leaf with
            | none => rw [hc] at hstep; cases hstep
            | some w' =>
              rw [hc] at hstep
              cases hl : stepLedger st.ledger (.expressTransfer feeAmount) with
              | none => rw [hl] at hstep; cases hstep
              | some ledger' =>
                rw [hl] at hstep
                injection hstep with hE; subst hE
                have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
                have hots' := (ots_sliding_window_sound.2.1 st.otsWindow w' st.otsSpentHistory leaf hots hc).2
                have hp := stepLedger_express_props st.ledger ledger' feeAmount hl
                refine ⟨hled', rfl, hp.1.trans hep, hbft, hlock, hots', hphase, hsu,
                  by dsimp only; omega, hots'.1, ?_, ⟨huB, hsumB.trans hp.2.symm⟩⟩
                intro d hd; exact (hled'.2.2.2.2 d hd).1
  | commitCheckpointMst =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · injection hstep with hE; subst hE
      exact ⟨hled, rfl, hep, hbft, hlock, hots, hphase, hsu, hht, hwin, hdrain, ⟨huB, hsumB⟩⟩
  | authBondAcct signer acct amount otsLeaf qc proposedHash commitNonce =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hc : st.otsWindow.consumeLeaf otsLeaf with
            | none => rw [hc] at hstep; cases hstep
            | some w' =>
              rw [hc] at hstep
              cases hl : stepLedger st.ledger (.bondExpress amount) with
              | none => rw [hl] at hstep; cases hstep
              | some ledger' =>
                rw [hl] at hstep
                injection hstep with hE; subst hE
                have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
                have hots' := (ots_sliding_window_sound.2.1 st.otsWindow w' st.otsSpentHistory otsLeaf hots hc).2
                have hp := stepLedger_bond_props st.ledger ledger' amount hl
                have hsumB' := assocSum_assocSet_exact st.bondedBalances acct (assocGet st.bondedBalances acct + amount) huB
                refine ⟨hled', rfl, hp.1.trans hep, hbft, hlock, hots', hphase, hsu,
                  by dsimp only; omega, hots'.1, ?_,
                  ⟨assocSet_preserves_uniqueKeys _ _ _ huB, by dsimp only; omega⟩⟩
                intro d hd; exact (hled'.2.2.2.2 d hd).1
  | authUnbondAcct signer acct amount otsLeaf qc proposedHash commitNonce =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · rename_i _ _ _ _ hle
              cases hc : st.otsWindow.consumeLeaf otsLeaf with
              | none => rw [hc] at hstep; cases hstep
              | some w' =>
                rw [hc] at hstep
                cases hl : stepLedger st.ledger (.unbondExpress amount) with
                | none => rw [hl] at hstep; cases hstep
                | some ledger' =>
                  rw [hl] at hstep
                  injection hstep with hE; subst hE
                  have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
                  have hots' := (ots_sliding_window_sound.2.1 st.otsWindow w' st.otsSpentHistory otsLeaf hots hc).2
                  have hp := stepLedger_unbond_props st.ledger ledger' amount hl
                  have hget_le := assocGet_le_assocSum st.bondedBalances acct
                  have hsumB' := assocSum_assocSet_exact st.bondedBalances acct (assocGet st.bondedBalances acct - amount) huB
                  refine ⟨hled', rfl, hp.1.trans hep, hbft, hlock, hots', hphase, hsu,
                    by dsimp only; omega, hots'.1, ?_,
                    ⟨assocSet_preserves_uniqueKeys _ _ _ huB, by dsimp only; omega⟩⟩
                  intro d hd; exact (hled'.2.2.2.2 d hd).1
  | slashBondedAcct acct amount =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · rename_i _ hnot_unb
        split at hstep
        · cases hstep
        · rename_i hle
          cases hl : (if amount = 0 then some st.ledger else stepLedger st.ledger (.slashBond amount)) with
          | none => rw [hl] at hstep; cases hstep
          | some ledger' =>
            rw [hl] at hstep
            injection hstep with hE; subst hE
            have hl_props : ValidInvariant ledger' ∧ ledger'.epoch = st.epoch ∧
                ledger'.supply.totalBonded = st.ledger.supply.totalBonded - amount := by
              split at hl
              · rename_i hz; subst hz; injection hl with hL; subst hL
                exact ⟨hled, hep, by omega⟩
              · have hp := stepLedger_slash_props st.ledger ledger' amount hl
                exact ⟨stepLedger_preserves_invariant st.ledger ledger' _ hled hl,
                  hp.1.trans hep, hp.2⟩
            have hget_le := assocGet_le_assocSum st.bondedBalances acct
            have hsumB' := assocSum_assocSet_exact st.bondedBalances acct (assocGet st.bondedBalances acct - amount) huB
            refine ⟨hl_props.1, rfl, hl_props.2.1, hbft, hlock, hots, hphase, ?_, hht, hwin, ?_,
              ⟨assocSet_preserves_uniqueKeys _ _ _ huB, by dsimp only; omega⟩⟩
            · intro v hv hvs
              dsimp only at hv hvs
              rcases List.mem_cons.mp hvs with rfl | hold
              · exact hnot_unb (List.contains_iff_mem.mpr hv)
              · exact hsu v hv hold
            · intro d hd; exact (hl_props.1.2.2.2.2 d hd).1
  | slashThenUnbondBlock toSlash toUnbond slashTarget unbondTarget slashAmt unbondAmt =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · rename_i _ _ _ hle1
            have hbonded1 := debitBondIfPos_props st.bondedBalances slashTarget slashAmt huB (by omega)
            have hl1 : ∀ l1, (if slashAmt = 0 then some st.ledger else stepLedger st.ledger (.slashBond slashAmt)) = some l1 →
                ValidInvariant l1 ∧ l1.epoch = st.epoch ∧ l1.supply.totalBonded = st.ledger.supply.totalBonded - slashAmt := by
              intro l1 h1
              split at h1
              · rename_i hz; subst hz; injection h1 with hE; subst hE; exact ⟨hled, hep, by omega⟩
              · have hp := stepLedger_slash_props st.ledger l1 slashAmt h1
                exact ⟨stepLedger_preserves_invariant st.ledger l1 _ hled h1, hp.1.trans hep, hp.2⟩
            cases h1 : (if slashAmt = 0 then some st.ledger else stepLedger st.ledger (.slashBond slashAmt)) with
            | none => rw [h1] at hstep; cases hstep
            | some l1 =>
              rw [h1] at hstep; dsimp only at hstep
              rcases hl1 l1 h1 with ⟨hl1_inv, hl1_ep, hl1_tb⟩
              split at hstep
              · cases hstep
              · rename_i hle2
                have hbonded2 := debitBondIfPos_props (debitBondIfPos st.bondedBalances slashTarget slashAmt)
                  unbondTarget unbondAmt hbonded1.1 (by omega)
                cases h2 : (if unbondAmt = 0 then some l1 else stepLedger l1 (.unbondExpress unbondAmt)) with
                | none => rw [h2] at hstep; cases hstep
                | some l2 =>
                  rw [h2] at hstep; dsimp only at hstep
                  have hl2 : ValidInvariant l2 ∧ l2.epoch = st.epoch ∧
                      l2.supply.totalBonded = l1.supply.totalBonded - unbondAmt := by
                    split at h2
                    · rename_i hz; subst hz; injection h2 with hE; subst hE; exact ⟨hl1_inv, hl1_ep, by omega⟩
                    · have hp := stepLedger_unbond_props l1 l2 unbondAmt h2
                      exact ⟨stepLedger_preserves_invariant l1 l2 _ hl1_inv h2, hp.1.trans hl1_ep, hp.2⟩
                  split at hstep
                  · cases hstep
                  · rename_i hno_retro
                    injection hstep with hE; subst hE
                    refine ⟨hl2.1, rfl, hl2.2.1, hbft, hlock, hots, hphase, ?_, hht, hwin, ?_,
                      ⟨hbonded2.1, by dsimp only; omega⟩⟩
                    · intro v hv hvs
                      dsimp only at hv hvs
                      rcases List.mem_append.mp hv with hv_new | hv_old
                      · simp only [filterUnbondAfterSlash, List.mem_filter, Bool.not_eq_true'] at hv_new
                        have hcont : (toSlash ++ st.slashedValidators).contains v = true :=
                          List.contains_iff_mem.mpr hvs
                        rw [hcont] at hv_new
                        cases hv_new.2
                      · rcases List.mem_append.mp hvs with h_in_new | h_in_old
                        · have hany : st.unbondedValidators.any (fun x => toSlash.contains x) = true :=
                            List.any_eq_true.mpr ⟨v, hv_old, List.contains_iff_mem.mpr h_in_new⟩
                          exact hno_retro hany
                        · exact hsu v hv_old h_in_old
                    · intro d hd; exact (hl2.1.2.2.2.2 d hd).1
  | openShieldedPool supplyCap qc proposedHash commitNonce =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hl : stepLedger st.ledger (.openActivePool supplyCap) with
          | none => rw [hl] at hstep; cases hstep
          | some ledger' =>
            rw [hl] at hstep
            injection hstep with hE; subst hE
            have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
            have hp := stepLedger_openPool_props st.ledger ledger' supplyCap hl
            refine ⟨hled', rfl, hp.1.trans hep, hbft, hlock, hots, hphase, hsu,
              by dsimp only; omega, hwin, ?_, ⟨huB, hsumB.trans hp.2.symm⟩⟩
            intro d hd; exact (hled'.2.2.2.2 d hd).1
  | shieldDeposit poolIdx amount feeAmount otsLeaf qc proposedHash commitNonce =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hc : st.otsWindow.consumeLeaf otsLeaf with
          | none => rw [hc] at hstep; cases hstep
          | some w' =>
            rw [hc] at hstep
            cases hl : stepLedger st.ledger (.shieldDeposit poolIdx amount feeAmount) with
            | none => rw [hl] at hstep; cases hstep
            | some ledger' =>
              rw [hl] at hstep
              injection hstep with hE; subst hE
              have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
              have hots' := (ots_sliding_window_sound.2.1 st.otsWindow w' st.otsSpentHistory otsLeaf hots hc).2
              have hp := stepLedger_shieldDep_props st.ledger ledger' poolIdx amount feeAmount hl
              refine ⟨hled', rfl, hp.1.trans hep, hbft, hlock, hots', hphase, hsu,
                by dsimp only; omega, hots'.1, ?_, ⟨huB, hsumB.trans hp.2.symm⟩⟩
              intro d hd; exact (hled'.2.2.2.2 d hd).1
  | shieldWithdraw poolIdx amount feeAmount otsLeaf withdrawNullifier qc proposedHash commitNonce =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hc : st.otsWindow.consumeLeaf otsLeaf with
            | none => rw [hc] at hstep; cases hstep
            | some w' =>
              rw [hc] at hstep
              cases hl : stepLedger st.ledger (.shieldWithdrawActive poolIdx amount feeAmount) with
              | none => rw [hl] at hstep; cases hstep
              | some ledger' =>
                rw [hl] at hstep
                injection hstep with hE; subst hE
                have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
                have hots' := (ots_sliding_window_sound.2.1 st.otsWindow w' st.otsSpentHistory otsLeaf hots hc).2
                have hp := stepLedger_shieldWd_props st.ledger ledger' poolIdx amount feeAmount hl
                refine ⟨hled', rfl, hp.1.trans hep, hbft, hlock, hots', hphase, hsu,
                  by dsimp only; omega, hots'.1, ?_, ⟨huB, hsumB.trans hp.2.symm⟩⟩
                intro d hd; exact (hled'.2.2.2.2 d hd).1
  | drainWithdraw drainIdx amount feeAmount otsLeaf withdrawNullifier qc proposedHash commitNonce =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hc : st.otsWindow.consumeLeaf otsLeaf with
            | none => rw [hc] at hstep; cases hstep
            | some w' =>
              rw [hc] at hstep
              cases hl : stepLedger st.ledger (.drainWithdraw drainIdx amount feeAmount) with
              | none => rw [hl] at hstep; cases hstep
              | some ledger' =>
                rw [hl] at hstep
                injection hstep with hE; subst hE
                have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
                have hots' := (ots_sliding_window_sound.2.1 st.otsWindow w' st.otsSpentHistory otsLeaf hots hc).2
                have hp := stepLedger_drainWd_props st.ledger ledger' drainIdx amount feeAmount hl
                refine ⟨hled', rfl, hp.1.trans hep, hbft, hlock, hots', hphase, hsu,
                  by dsimp only; omega, hots'.1, ?_, ⟨huB, hsumB.trans hp.2.symm⟩⟩
                intro d hd; exact (hled'.2.2.2.2 d hd).1
  | triggerTurnstileSolvencyAnomaly poolIdx =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · cases hl : stepLedger st.ledger (.migrateToDrainOnly poolIdx) with
      | none => rw [hl] at hstep; cases hstep
      | some ledger' =>
        rw [hl] at hstep
        injection hstep with hE; subst hE
        have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
        have hp := stepLedger_migrate_props st.ledger ledger' poolIdx hl
        refine ⟨hled', rfl, hp.1.trans hep, hbft, hlock, hots, hphase, hsu, hht, hwin, ?_,
          ⟨huB, hsumB.trans hp.2.symm⟩⟩
        intro d hd; exact (hled'.2.2.2.2 d hd).1
  | spdzF1AbortRotate poolIdx =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · cases hl : stepLedger st.ledger (.rotateSpdzEpochOnF1Abort poolIdx) with
      | none => rw [hl] at hstep; cases hstep
      | some ledger' =>
        rw [hl] at hstep
        injection hstep with hE; subst hE
        have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
        have hrot := stepLedger_rotate_props st.ledger ledger' poolIdx hl
        refine ⟨hled', hmst.trans hrot.2.1.symm, hrot.1.trans hep, hbft, hlock, hots, hphase, hsu,
          hht, hwin, ?_, ⟨huB, hsumB.trans hrot.2.2.symm⟩⟩
        intro d hd; exact (hled'.2.2.2.2 d hd).1
  | emergencySafetyFreeze currentHeaderHash qc proposalHeight proposalView proposedHash ops claimed =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · cases hgate : evaluateStageWaveFreezeGate st currentHeaderHash qc proposalHeight proposalView
          proposedHash (computeWaveOpsRoot ops) claimed false with
      | freezeByzantineQuorum ev =>
        rw [hgate] at hstep
        injection hstep with hE; subst hE
        exact ⟨hled, hmst, hep, hbft, hlock, hots, hphase, hsu, hht, hwin, hdrain, ⟨huB, hsumB⟩⟩
      | accepted => rw [hgate] at hstep; cases hstep
      | rejectUnbound => rw [hgate] at hstep; cases hstep
      | rejectStaleHeight => rw [hgate] at hstep; cases hstep
      | rejectStaleView => rw [hgate] at hstep; cases hstep
  | beginEpochResharing =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · cases hph : st.epochPhase with
      | resharingDrain _ _ => rw [hph] at hstep; cases hstep
      | active e =>
        rw [hph] at hstep
        injection hstep with hE; subst hE
        rw [hph] at hphase
        exact ⟨hled, hmst, hep, hbft, hlock, hots, ⟨hphase, by dsimp only; omega⟩, hsu, hht, hwin, hdrain, ⟨huB, hsumB⟩⟩
  | finalizeEpochBarrier =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · cases hph : st.epochPhase with
      | active _ => rw [hph] at hstep; cases hstep
      | resharingDrain e1 eNext =>
        rw [hph] at hstep
        cases hl : stepLedger st.ledger .advanceEpoch with
        | none => rw [hl] at hstep; cases hstep
        | some ledger' =>
          rw [hl] at hstep
          injection hstep with hE; subst hE
          rw [hph] at hphase
          have hled' := stepLedger_preserves_invariant st.ledger ledger' _ hled hl
          have hp := stepLedger_advance_props st.ledger ledger' hl
          refine ⟨hled', rfl, by dsimp only; omega, hbft, hlock, hots, rfl, hsu, hht, hwin, ?_,
            ⟨huB, hsumB.trans hp.2.symm⟩⟩
          intro d hd; exact (hled'.2.2.2.2 d hd).1
  | submitPopReceipt commitHeight beaconRevealHeight receiptId =>
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · injection hstep with hE; subst hE
          exact ⟨hled, hmst, hep, hbft, hlock, hots, hphase, hsu, hht, hwin, hdrain, ⟨huB, hsumB⟩⟩

/-- Alias matching Blueprint v3 Section 3.2 theorem name. -/
theorem commit_preserves_all_10_invariants (st st' : KernelStateHeader) (act : CommitAction)
    (hinv : CommitGateInvariant st) (hstep : stepCommitGate st act = some st') :
    CommitGateInvariant st' :=
  commit_gate_preserves_all_invariants st st' act hinv hstep

-- ============================================================================
-- 3. Persistent Freeze, QC Digest Binding, f=1 Non-Freeze & Slash-Before-Unbond
-- ============================================================================

/-- Theorem (`frozen_state_rejects_normal_commits`):
    When `st.freezeState = .frozen d`, EVERY action (including `drainWithdraw` and
    `emergencySafetyFreeze`) is strictly rejected (`none`), immutably preserving freeze evidence. -/
theorem frozen_state_rejects_normal_commits (st : KernelStateHeader) (d : Nat)
    (hfrozen : st.freezeState = .frozen d) :
    (∀ leaf fee qc hash nonce,
      stepCommitGate st (.normalExpressCommit leaf fee qc hash nonce) = none) ∧
    (stepCommitGate st .commitCheckpointMst = none) ∧
    (stepCommitGate st .beginEpochResharing = none) ∧
    (stepCommitGate st .finalizeEpochBarrier = none) ∧
    (∀ ch bh rid, stepCommitGate st (.submitPopReceipt ch bh rid) = none) ∧
    (∀ cap qc hash nonce, stepCommitGate st (.openShieldedPool cap qc hash nonce) = none) ∧
    (∀ pid, stepCommitGate st (.triggerTurnstileSolvencyAnomaly pid) = none) ∧
    (∀ pid, stepCommitGate st (.spdzF1AbortRotate pid) = none) ∧
    (∀ s a amt l qc hash nonce, stepCommitGate st (.authBondAcct s a amt l qc hash nonce) = none) ∧
    (∀ s a amt l qc hash nonce, stepCommitGate st (.authUnbondAcct s a amt l qc hash nonce) = none) ∧
    (∀ a amt, stepCommitGate st (.slashBondedAcct a amt) = none) ∧
    (∀ idx amt fee l null qc hash nonce,
      stepCommitGate st (.drainWithdraw idx amt fee l null qc hash nonce) = none) ∧
    (∀ curH qc pH pV pHash ops claimed,
      stepCommitGate st (.emergencySafetyFreeze curH qc pH pV pHash ops claimed) = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro leaf fee qc hash nonce; simp [stepCommitGate, hfrozen]
  · simp [stepCommitGate, hfrozen]
  · simp [stepCommitGate, hfrozen]
  · simp [stepCommitGate, hfrozen]
  · intro ch bh rid; simp [stepCommitGate, hfrozen]
  · intro cap qc hash nonce; simp [stepCommitGate, hfrozen]
  · intro pid; simp [stepCommitGate, hfrozen]
  · intro pid; simp [stepCommitGate, hfrozen]
  · intro s a amt l qc hash nonce; simp [stepCommitGate, hfrozen]
  · intro s a amt l qc hash nonce; simp [stepCommitGate, hfrozen]
  · intro a amt; simp [stepCommitGate, hfrozen]
  · intro idx amt fee l null qc hash nonce; simp [stepCommitGate, hfrozen]
  · intro curH qc pH pV pHash ops claimed; simp [stepCommitGate, hfrozen]

/-- Theorem (`frozen_state_rejects_all_actions`, `AUD-LOW-02`):
    Once `st.freezeState = .frozen d`, EVERY `CommitAction` returns `none`, so original freeze
    evidence `d` can NEVER be cleared or overwritten. -/
theorem frozen_state_rejects_all_actions (st : KernelStateHeader) (act : CommitAction) (d : Nat)
    (hfrozen : st.freezeState = .frozen d) :
    stepCommitGate st act = none := by
  cases act <;> simp [stepCommitGate, hfrozen]

/-- Theorem (`freeze_monotonicity`, `AUD-LOW-02` strengthened to exact immutability):
    Once `st.freezeState = .frozen d`, NO `CommitAction` can transition `freezeState` back to
    `.active` OR overwrite `d` with different evidence (`st'.freezeState = .frozen d` strictly!). -/
theorem freeze_monotonicity (st st' : KernelStateHeader) (act : CommitAction) (d : Nat)
    (hfrozen : st.freezeState = .frozen d) (hstep : stepCommitGate st act = some st') :
    st'.freezeState = .frozen d := by
  rw [frozen_state_rejects_all_actions st act d hfrozen] at hstep
  cases hstep

/-- Theorem (`unbound_qc_never_freezes` / `qc_digest_binding_before_freeze`):
    If `qc.digest ≠ proposedHeaderHash`, `emergencySafetyFreeze` ALWAYS returns `none`
    and can NEVER trigger a Safety Freeze (closing CRIT-03 griefing!). -/
theorem unbound_qc_never_freezes (st : KernelStateHeader) (curH : Nat) (qc : VerifiedQuorumCert)
    (pH pV proposedHeaderHash : Nat) (ops : WaveOpsInput) (claimed : Option ClaimedHeaderCheck)
    (hneq : qc.digest ≠ proposedHeaderHash) :
    stepCommitGate st (.emergencySafetyFreeze curH qc pH pV proposedHeaderHash ops claimed) = none := by
  have hfalse : qcMatchesHeader st qc proposedHeaderHash = false := by
    unfold qcMatchesHeader
    have hbf : (qc.digest == proposedHeaderHash) = false := beq_false_of_ne hneq
    simp [hbf]
  simp [stepCommitGate, evaluateStageWaveFreezeGate, hfalse]

theorem qc_digest_binding_before_freeze (st st' : KernelStateHeader) (curH : Nat)
    (qc : VerifiedQuorumCert) (pH pV proposedHeaderHash : Nat)
    (ops : WaveOpsInput) (claimed : Option ClaimedHeaderCheck)
    (hstep : stepCommitGate st (.emergencySafetyFreeze curH qc pH pV proposedHeaderHash ops claimed) = some st') :
    qc.digest = proposedHeaderHash ∧ st'.freezeState = .frozen proposedHeaderHash := by
  simp only [stepCommitGate] at hstep
  split at hstep
  · cases hstep
  · cases hgate : evaluateStageWaveFreezeGate st curH qc pH pV proposedHeaderHash
        (computeWaveOpsRoot ops) claimed false with
    | accepted => rw [hgate] at hstep; cases hstep
    | rejectUnbound => rw [hgate] at hstep; cases hstep
    | rejectStaleHeight => rw [hgate] at hstep; cases hstep
    | rejectStaleView => rw [hgate] at hstep; cases hstep
    | freezeByzantineQuorum ev =>
      rw [hgate] at hstep
      injection hstep with hE; subst hE
      unfold evaluateStageWaveFreezeGate at hgate
      split at hgate
      · cases hgate
      · rename_i hmatch
        have htrue : qcMatchesHeader st qc proposedHeaderHash = true := by
          cases hm : qcMatchesHeader st qc proposedHeaderHash
          · exact False.elim (hmatch (by rw [hm]; rfl))
          · rfl
        unfold qcMatchesHeader at htrue
        simp only [Bool.and_eq_true, beq_iff_eq] at htrue
        have heq : qc.digest = proposedHeaderHash := htrue.1.1.1.1.1
        split at hgate
        · cases hgate
        · split at hgate
          · cases hgate
          · simp only [Bool.false_eq_true, ↓reduceIte] at hgate
            split at hgate
            · injection hgate with hev; subst hev
              exact ⟨heq, by dsimp only; rw [heq]⟩
            · cases hgate

/-- Theorem (`f1_taint_never_freezes_l1`):
    An `f = 1` SPDZ abort rotates `spdzEpoch` on the same pool and NEVER modifies
    `freezeState` (preserving `.active` on Express L1!). -/
theorem f1_taint_never_freezes_l1 (st st' : KernelStateHeader) (poolIdx : Nat)
    (hact : st.freezeState = .active)
    (hstep : stepCommitGate st (.spdzF1AbortRotate poolIdx) = some st') :
    st'.freezeState = .active := by
  simp only [stepCommitGate, hact] at hstep
  cases hl : stepLedger st.ledger (.rotateSpdzEpochOnF1Abort poolIdx) with
  | none => rw [hl] at hstep; cases hstep
  | some _ => rw [hl] at hstep; injection hstep with hE; subst hE; rfl

/-- Theorem (`shield_withdraw_nullifier_no_replay`, `CRIT-01` formal closure):
    Once a `withdrawNullifier` is recorded in `st.spentShieldNullifiers`, ANY subsequent
    `shieldWithdraw` reusing that nullifier is strictly rejected (`none`)! -/
theorem shield_withdraw_nullifier_no_replay (st : KernelStateHeader)
    (poolIdx amount feeAmount otsLeaf withdrawNullifier : Nat)
    (qc : VerifiedQuorumCert) (proposedHeaderHash commitNonce : Nat)
    (hspent : withdrawNullifier ∈ st.spentShieldNullifiers) :
    stepCommitGate st
      (.shieldWithdraw poolIdx amount feeAmount otsLeaf withdrawNullifier qc proposedHeaderHash commitNonce) =
      none := by
  have hcont : st.spentShieldNullifiers.contains withdrawNullifier = true :=
    List.contains_iff_mem.mpr hspent
  simp only [stepCommitGate, hcont, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

/-- Theorem (`drain_withdraw_nullifier_no_replay`, `AUD-LOW-02`):
    Once a `withdrawNullifier` is recorded in `st.spentShieldNullifiers`, ANY subsequent
    `drainWithdraw` reusing that nullifier is strictly rejected (`none`)! -/
theorem drain_withdraw_nullifier_no_replay (st : KernelStateHeader)
    (drainIdx amount feeAmount otsLeaf withdrawNullifier : Nat)
    (qc : VerifiedQuorumCert) (proposedHeaderHash commitNonce : Nat)
    (hspent : withdrawNullifier ∈ st.spentShieldNullifiers) :
    stepCommitGate st
      (.drainWithdraw drainIdx amount feeAmount otsLeaf withdrawNullifier qc proposedHeaderHash commitNonce) =
      none := by
  have hcont : st.spentShieldNullifiers.contains withdrawNullifier = true :=
    List.contains_iff_mem.mpr hspent
  simp only [stepCommitGate, hcont, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

/-- Fixed-depth sparse Merkle Sum Tree root folding function (`CRIT-03`), matching
    `IncrementalMerkleSumTree::root()` in `vernam-kernel/src/shard_ledger.rs`:
    given an internal-node combiner `H(leftHash, leftSum, rightHash, rightSum)`,
    precomputed empty subtree hashes `emptyHash : Nat -> Nat` (with sum `0`),
    a populated lower subtree `(subHash, subSum)` at height `curDepth`, and target
    fixed depth `fixedDepth >= curDepth`, fold `(fixedDepth - curDepth)` empty right
    siblings onto `(subHash, subSum)`. -/
def foldSparseMstRoot (combine : Nat → Nat → Nat → Nat → Nat) (emptyHash : Nat → Nat)
    (subHash subSum curDepth : Nat) : Nat → Nat
  | 0 => subHash
  | rem + 1 =>
    let nextHash := combine subHash subSum (emptyHash curDepth) 0
    foldSparseMstRoot combine emptyHash nextHash subSum (curDepth + 1) rem

/-- Theorem (`capacity_independent_mst_root`, `CRIT-03` formal closure):
    Doubling the physical buffer capacity of `IncrementalMerkleSumTree` from `2^h` to
    `2^(h + 1)` with an empty right half (`(emptyHash h, 0)`) produces the EXACT SAME
    canonical fixed-depth sparse Merkle root! -/
theorem capacity_independent_mst_root
    (combine : Nat → Nat → Nat → Nat → Nat) (emptyHash : Nat → Nat)
    (oldHash oldSum h fixedDepth : Nat) (hlt : h < fixedDepth) :
    let doubledHash := combine oldHash oldSum (emptyHash h) 0
    foldSparseMstRoot combine emptyHash doubledHash oldSum (h + 1) (fixedDepth - (h + 1)) =
      foldSparseMstRoot combine emptyHash oldHash oldSum h (fixedDepth - h) := by
  have hsub : fixedDepth - h = (fixedDepth - (h + 1)) + 1 := by omega
  rw [hsub]
  rfl

/-- Theorem (`slashed_validator_economic_unbond_rejected`, `AUD-MED-01`):
    In `slashThenUnbondBlock`, attempting to economically unbond (`unbondAmt > 0`) ANY validator
    present in `toSlash` OR already in `st.slashedValidators` is UNCONDITIONALLY REJECTED (`none`)! -/
theorem slashed_validator_economic_unbond_rejected (st : KernelStateHeader)
    (toSlash toUnbond : List Nat) (slashTarget unbondTarget slashAmt unbondAmt : Nat)
    (hpos : unbondAmt > 0)
    (hslashed : unbondTarget ∈ toSlash ∨ unbondTarget ∈ st.slashedValidators) :
    stepCommitGate st
      (.slashThenUnbondBlock toSlash toUnbond slashTarget unbondTarget slashAmt unbondAmt) = none := by
  have hmem : unbondTarget ∈ toSlash ++ st.slashedValidators := List.mem_append.mpr hslashed
  have hcont : (toSlash ++ st.slashedValidators).contains unbondTarget = true :=
    List.contains_iff_mem.mpr hmem
  simp only [stepCommitGate]
  split
  · rfl
  · split
    · rfl
    · rename_i hneg
      exact False.elim (hneg ⟨hpos, Or.inl hcont⟩)

/-- Theorem (`slash_before_unbond_sound` / `slash_strictly_precedes_unbond`, `AUD-MED-01`):
    In any `slashThenUnbondBlock` transition:
    1. NO validator in `toSlash` (or previously slashed) can appear in `st'.unbondedValidators`.
    2. Economic custody unbonding (`unbondAmt > 0`) is strictly coupled to `safeUnbond`:
       `unbondTarget ∉ toSlash`, `unbondTarget ∉ st.slashedValidators`, and
       `unbondTarget ∈ st'.unbondedValidators`.
    3. Economic custody slashing (`slashAmt > 0`) is strictly coupled to `st'.slashedValidators`. -/
theorem slash_before_unbond_sound (st st' : KernelStateHeader)
    (toSlash toUnbond : List Nat) (slashTarget unbondTarget slashAmt unbondAmt : Nat)
    (hinv : CommitGateInvariant st)
    (hstep : stepCommitGate st
      (.slashThenUnbondBlock toSlash toUnbond slashTarget unbondTarget slashAmt unbondAmt) = some st') :
    (∀ v ∈ toSlash, v ∉ st'.unbondedValidators) ∧
    (∀ v ∈ st'.unbondedValidators, v ∉ st'.slashedValidators) ∧
    (unbondAmt > 0 →
      unbondTarget ∉ toSlash ∧
      unbondTarget ∉ st.slashedValidators ∧
      unbondTarget ∈ st'.unbondedValidators) ∧
    (slashAmt > 0 → slashTarget ∈ st'.slashedValidators) := by
  have hinv' := commit_gate_preserves_all_invariants st st' _ hinv hstep
  have hsu' := hinv'.2.2.2.2.2.2.2.1
  have hprops :
      (∀ v ∈ toSlash, v ∈ st'.slashedValidators) ∧
      (unbondAmt > 0 →
        unbondTarget ∉ toSlash ∧
        unbondTarget ∉ st.slashedValidators ∧
        unbondTarget ∈ st'.unbondedValidators) ∧
      (slashAmt > 0 → slashTarget ∈ st'.slashedValidators) := by
    simp only [stepCommitGate] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · rename_i _ hnot_bad_unb
        split at hstep
        · cases hstep
        · rename_i hnot_bad_sl
          split at hstep
          · cases hstep
          · cases h1 : (if slashAmt = 0 then some st.ledger else stepLedger st.ledger (.slashBond slashAmt)) with
            | none => rw [h1] at hstep; cases hstep
            | some l1 =>
              rw [h1] at hstep; dsimp only at hstep
              split at hstep
              · cases hstep
              · cases h2 : (if unbondAmt = 0 then some l1 else stepLedger l1 (.unbondExpress unbondAmt)) with
                | none => rw [h2] at hstep; cases hstep
                | some l2 =>
                  rw [h2] at hstep; dsimp only at hstep
                  split at hstep
                  · cases hstep
                  · injection hstep with hE; subst hE
                    refine ⟨fun v hv => List.mem_append_left _ hv, ?_, ?_⟩
                    · intro hpos
                      have hnot_all : (toSlash ++ st.slashedValidators).contains unbondTarget ≠ true := by
                        intro hc; exact hnot_bad_unb ⟨hpos, Or.inl hc⟩
                      have hsafe_not_false :
                          (filterUnbondAfterSlash (toSlash ++ st.slashedValidators) toUnbond).contains unbondTarget ≠ false := by
                        intro hc; exact hnot_bad_unb ⟨hpos, Or.inr hc⟩
                      have hsafe_true :
                          (filterUnbondAfterSlash (toSlash ++ st.slashedValidators) toUnbond).contains unbondTarget = true := by
                        cases hb : (filterUnbondAfterSlash (toSlash ++ st.slashedValidators) toUnbond).contains unbondTarget
                        · exact False.elim (hsafe_not_false hb)
                        · rfl
                      have hnot_mem_all : unbondTarget ∉ toSlash ++ st.slashedValidators := by
                        intro hm; exact hnot_all (List.contains_iff_mem.mpr hm)
                      exact ⟨fun hm => hnot_mem_all (List.mem_append_left _ hm),
                             fun hm => hnot_mem_all (List.mem_append_right _ hm),
                             List.mem_append_left _ (List.contains_iff_mem.mp hsafe_true)⟩
                    · intro hpos
                      have hsl_not_false : (toSlash ++ st.slashedValidators).contains slashTarget ≠ false := by
                        intro hc; exact hnot_bad_sl ⟨hpos, hc⟩
                      have hsl_true : (toSlash ++ st.slashedValidators).contains slashTarget = true := by
                        cases hb : (toSlash ++ st.slashedValidators).contains slashTarget
                        · exact False.elim (hsl_not_false hb)
                        · rfl
                      exact List.contains_iff_mem.mp hsl_true
  exact ⟨fun v hv hunb => hsu' v hunb (hprops.1 v hv), hsu', hprops.2.1, hprops.2.2⟩

theorem slash_strictly_precedes_unbond (st st' : KernelStateHeader)
    (toSlash toUnbond : List Nat) (slashTarget unbondTarget slashAmt unbondAmt : Nat)
    (hinv : CommitGateInvariant st)
    (hstep : stepCommitGate st
      (.slashThenUnbondBlock toSlash toUnbond slashTarget unbondTarget slashAmt unbondAmt) = some st') :
    ∀ v ∈ toSlash, v ∉ st'.unbondedValidators :=
  (slash_before_unbond_sound st st' toSlash toUnbond slashTarget unbondTarget slashAmt unbondAmt hinv hstep).1

/-- Theorem (`epoch_barrier_atomicity`):
    `finalizeEpochBarrier` ONLY succeeds from `.resharingDrain e (e + 1)` and atomically
    advances BOTH `st.epoch` and `st.ledger.epoch` to `e + 1` in `.active (e + 1)`. -/
theorem epoch_barrier_atomicity (st st' : KernelStateHeader)
    (hinv : CommitGateInvariant st)
    (hstep : stepCommitGate st .finalizeEpochBarrier = some st') :
    st.epochPhase = .resharingDrain st.epoch (st.epoch + 1) ∧
    st'.epoch = st.epoch + 1 ∧
    st'.ledger.epoch = st.epoch + 1 ∧
    st'.epochPhase = .active (st.epoch + 1) := by
  have hphase := hinv.2.2.2.2.2.2.1
  have hep := hinv.2.2.1
  simp only [stepCommitGate] at hstep
  split at hstep
  · cases hstep
  · cases hph : st.epochPhase with
    | active _ => rw [hph] at hstep; cases hstep
    | resharingDrain e1 eNext =>
      rw [hph] at hstep hphase
      cases hl : stepLedger st.ledger .advanceEpoch with
      | none => rw [hl] at hstep; cases hstep
      | some ledger' =>
        rw [hl] at hstep
        injection hstep with hE; subst hE
        have hadv := (stepLedger_advance_props st.ledger ledger' hl).1
        rcases hphase with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, by dsimp only; omega, rfl⟩

-- ============================================================================
-- 4. Canonical Durable Boot Serialization & Non-Tautological Boot Soundness
--    (`CRIT-02`, `MED-01`, Blueprint v3 §4.3)
-- ============================================================================

/-- Complete persisted boot state record modeling `MANIFEST.current` + `delta_<s>.bin` +
    `state_<s>.bin` (`TurnstileRegistry` + `pop_replay_nonces` + `slashed_accounts` +
    `spent_shield_nullifiers` + `bonded_balances` + `aux_state_root`, `FRM-01`). -/
structure DurableBootRecord where
  chainId : Nat
  shardId : Nat
  height : Nat
  epoch : Nat
  view : Nat
  activeCommitteeRoot : Nat
  epochPhase : EpochPhase
  freezeState : SafetyFreezeState
  supply : SupplyLedger
  expressBalancesSum : Nat
  shieldedTotalLocked : Nat
  activePools : List ShieldedPoolTurnstile
  drainingPools : List DrainingPoolEntry
  nextPoolId : Nat
  mstRootSum : Nat
  bftParams : BftParams
  otsWindow : OtsWindow
  lastCommitNonce : Nat
  popUsedReceipts : List Nat
  slashedValidators : List Nat
  unbondedValidators : List Nat
  spentShieldNullifiers : List Nat
  bondedBalances : List (Nat × Nat)
  auxStateRoot : List Nat
  deriving Repr, DecidableEq

private def encodeBool (b : Bool) : Nat := if b then 1 else 0

private def decodeBool : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

private def encodeNatList (xs : List Nat) : List Nat :=
  xs.length :: xs

private def takeExact : Nat → List Nat → Option (List Nat × List Nat)
  | 0, rest => some ([], rest)
  | _ + 1, [] => none
  | n + 1, x :: rest =>
    match takeExact n rest with
    | none => none
    | some (ys, tail) => some (x :: ys, tail)

private def decodeNatList : List Nat → Option (List Nat × List Nat)
  | [] => none
  | len :: rest => takeExact len rest

private theorem takeExact_append (xs rest : List Nat) :
    takeExact xs.length (xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.length_cons, List.cons_append, takeExact, ih]

private theorem decodeNatList_encodeNatList (xs rest : List Nat) :
    decodeNatList (encodeNatList xs ++ rest) = some (xs, rest) := by
  simp only [encodeNatList, List.cons_append, decodeNatList]
  exact takeExact_append xs rest

private def encodeNatPairsBody : List (Nat × Nat) → List Nat
  | [] => []
  | (k, v) :: tl => k :: v :: encodeNatPairsBody tl

private def decodeNatPairsBody : Nat → List Nat → Option (List (Nat × Nat) × List Nat)
  | 0, rest => some ([], rest)
  | n + 1, k :: v :: rest =>
    match decodeNatPairsBody n rest with
    | none => none
    | some (ps, tail) => some ((k, v) :: ps, tail)
  | _ + 1, _ => none

private theorem decodeNatPairsBody_encode (ps : List (Nat × Nat)) (rest : List Nat) :
    decodeNatPairsBody ps.length (encodeNatPairsBody ps ++ rest) = some (ps, rest) := by
  induction ps with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, v⟩
    simp only [List.length_cons, encodeNatPairsBody, List.cons_append, decodeNatPairsBody, ih]

private def encodeNatPairs (ps : List (Nat × Nat)) : List Nat :=
  ps.length :: encodeNatPairsBody ps

private def decodeNatPairs : List Nat → Option (List (Nat × Nat) × List Nat)
  | [] => none
  | len :: rest => decodeNatPairsBody len rest

private theorem decodeNatPairs_encode (ps : List (Nat × Nat)) (rest : List Nat) :
    decodeNatPairs (encodeNatPairs ps ++ rest) = some (ps, rest) := by
  simp only [encodeNatPairs, List.cons_append, decodeNatPairs]
  exact decodeNatPairsBody_encode ps rest

private def encodeActivePool (p : ShieldedPoolTurnstile) : List Nat :=
  [ p.poolId, p.locked, p.lockedAtEpochStart, p.withdrawnThisEpoch,
    p.totalDeposited, p.totalWithdrawn, p.supplyCap, p.spdzEpoch, encodeBool p.drainOnly ]

private def decodeActivePool : List Nat → Option (ShieldedPoolTurnstile × List Nat)
  | pid :: lck :: lStart :: wEp :: tDep :: tWd :: cap :: sEp :: dBit :: rest =>
    match decodeBool dBit with
    | none => none
    | some drainOnly =>
      some ({ poolId := pid
              locked := lck
              lockedAtEpochStart := lStart
              withdrawnThisEpoch := wEp
              totalDeposited := tDep
              totalWithdrawn := tWd
              supplyCap := cap
              spdzEpoch := sEp
              drainOnly := drainOnly }, rest)
  | _ => none

private theorem decodeActivePool_encodeActivePool (p : ShieldedPoolTurnstile) (rest : List Nat) :
    decodeActivePool (encodeActivePool p ++ rest) = some (p, rest) := by
  cases p with
  | mk pid lck lStart wEp tDep tWd cap sEp dOnly =>
    cases dOnly <;> rfl

private def encodeActivePoolsBody : List ShieldedPoolTurnstile → List Nat
  | [] => []
  | p :: ps => encodeActivePool p ++ encodeActivePoolsBody ps

private def decodeActivePoolsBody : Nat → List Nat → Option (List ShieldedPoolTurnstile × List Nat)
  | 0, rest => some ([], rest)
  | n + 1, bytes =>
    match decodeActivePool bytes with
    | none => none
    | some (p, rest1) =>
      match decodeActivePoolsBody n rest1 with
      | none => none
      | some (ps, tail) => some (p :: ps, tail)

private theorem decodeActivePoolsBody_encode (ps : List ShieldedPoolTurnstile) (rest : List Nat) :
    decodeActivePoolsBody ps.length (encodeActivePoolsBody ps ++ rest) = some (ps, rest) := by
  induction ps with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.length_cons, encodeActivePoolsBody, List.append_assoc, decodeActivePoolsBody]
    rw [decodeActivePool_encodeActivePool p (encodeActivePoolsBody tl ++ rest)]
    simp only [ih]

private def encodeActivePools (ps : List ShieldedPoolTurnstile) : List Nat :=
  ps.length :: encodeActivePoolsBody ps

private def decodeActivePools : List Nat → Option (List ShieldedPoolTurnstile × List Nat)
  | [] => none
  | len :: rest => decodeActivePoolsBody len rest

private theorem decodeActivePools_encode (ps : List ShieldedPoolTurnstile) (rest : List Nat) :
    decodeActivePools (encodeActivePools ps ++ rest) = some (ps, rest) := by
  simp only [encodeActivePools, List.cons_append, decodeActivePools]
  exact decodeActivePoolsBody_encode ps rest

private def encodeDrainingPool (d : DrainingPoolEntry) : List Nat :=
  [ d.poolId, d.locked, d.totalDeposited, d.totalWithdrawn, d.supplyCap ]

private def decodeDrainingPool : List Nat → Option (DrainingPoolEntry × List Nat)
  | pid :: lck :: tDep :: tWd :: cap :: rest =>
    some ({ poolId := pid
            locked := lck
            totalDeposited := tDep
            totalWithdrawn := tWd
            supplyCap := cap }, rest)
  | _ => none

private def encodeDrainingPoolsBody : List DrainingPoolEntry → List Nat
  | [] => []
  | d :: ds => encodeDrainingPool d ++ encodeDrainingPoolsBody ds

private def decodeDrainingPoolsBody : Nat → List Nat → Option (List DrainingPoolEntry × List Nat)
  | 0, rest => some ([], rest)
  | n + 1, bytes =>
    match decodeDrainingPool bytes with
    | none => none
    | some (d, rest1) =>
      match decodeDrainingPoolsBody n rest1 with
      | none => none
      | some (ds, tail) => some (d :: ds, tail)

private theorem decodeDrainingPoolsBody_encode (ds : List DrainingPoolEntry) (rest : List Nat) :
    decodeDrainingPoolsBody ds.length (encodeDrainingPoolsBody ds ++ rest) = some (ds, rest) := by
  induction ds with
  | nil => rfl
  | cons d tl ih =>
    cases d with
    | mk pid lck tDep tWd cap =>
      simp only [List.length_cons, encodeDrainingPoolsBody, encodeDrainingPool,
        List.cons_append, List.nil_append, decodeDrainingPoolsBody,
        decodeDrainingPool]
      rw [ih]

private def encodeDrainingPools (ds : List DrainingPoolEntry) : List Nat :=
  ds.length :: encodeDrainingPoolsBody ds

private def decodeDrainingPools : List Nat → Option (List DrainingPoolEntry × List Nat)
  | [] => none
  | len :: rest => decodeDrainingPoolsBody len rest

private theorem decodeDrainingPools_encode (ds : List DrainingPoolEntry) (rest : List Nat) :
    decodeDrainingPools (encodeDrainingPools ds ++ rest) = some (ds, rest) := by
  simp only [encodeDrainingPools, List.cons_append, decodeDrainingPools]
  exact decodeDrainingPoolsBody_encode ds rest

private def encodeEpochPhase : EpochPhase → List Nat
  | .active e => [0, e, 0]
  | .resharingDrain e1 e2 => [1, e1, e2]

private def decodeEpochPhase : List Nat → Option (EpochPhase × List Nat)
  | 0 :: e :: 0 :: rest => some (.active e, rest)
  | 1 :: e1 :: e2 :: rest => some (.resharingDrain e1 e2, rest)
  | _ => none

private def encodeFreezeState : SafetyFreezeState → List Nat
  | .active => [0, 0]
  | .frozen d => [1, d]

private def decodeFreezeState : List Nat → Option (SafetyFreezeState × List Nat)
  | 0 :: 0 :: rest => some (.active, rest)
  | 1 :: d :: rest => some (.frozen d, rest)
  | _ => none

private def encodeOptNat : Option Nat → List Nat
  | none => [0, 0]
  | some v => [1, v]

private def decodeOptNat : List Nat → Option (Option Nat × List Nat)
  | 0 :: 0 :: rest => some (none, rest)
  | 1 :: v :: rest => some (some v, rest)
  | _ => none

/-- Canonical auxiliary state root committing to `TurnstileRegistry`, `popUsedReceipts`,
    `slashedValidators`, `spentShieldNullifiers`, and `bondedBalances` (`FRM-01`). -/
def computeBootAuxStateRoot (r : DurableBootRecord) : List Nat :=
  encodeActivePools r.activePools ++
  encodeDrainingPools r.drainingPools ++
  encodeNatList r.popUsedReceipts ++
  encodeNatList r.slashedValidators ++
  encodeNatList r.spentShieldNullifiers ++
  encodeNatPairs r.bondedBalances

/-- Canonical deterministic encoding of a complete [`DurableBootRecord`]. -/
def encodeBootRecord (r : DurableBootRecord) : List Nat :=
  [ r.chainId, r.shardId, r.height, r.epoch, r.view, r.activeCommitteeRoot ] ++
  encodeEpochPhase r.epochPhase ++
  encodeFreezeState r.freezeState ++
  [ r.supply.totalMinted, r.supply.circulatingSupply, r.supply.totalBurned,
    r.supply.totalBonded, r.supply.liquidSupply ] ++
  encodeOptNat r.supply.lastMintedEpoch ++
  [ r.expressBalancesSum, r.shieldedTotalLocked, r.nextPoolId, r.mstRootSum,
    r.bftParams.committeeSize, r.bftParams.maxFaults, r.bftParams.threshold,
    r.otsWindow.hwm, r.otsWindow.window, r.lastCommitNonce ] ++
  encodeActivePools r.activePools ++
  encodeDrainingPools r.drainingPools ++
  encodeNatList r.popUsedReceipts ++
  encodeNatList r.slashedValidators ++
  encodeNatList r.unbondedValidators ++
  encodeNatList r.spentShieldNullifiers ++
  encodeNatPairs r.bondedBalances ++
  encodeNatList r.auxStateRoot

/-- Strict canonical decoder for [`DurableBootRecord`] that rejects truncated,
    malformed, or trailing-byte streams (`rest ≠ []`). -/
def decodeBootRecord (bytes : List Nat) : Option DurableBootRecord :=
  match bytes with
  | chainId :: shardId :: height :: epoch :: view :: activeCommRoot :: r1 =>
    match decodeEpochPhase r1 with
    | none => none
    | some (epPhase, r2) =>
      match decodeFreezeState r2 with
      | none => none
      | some (frz, r3) =>
        match r3 with
        | tMint :: circ :: tBurn :: tBond :: liq :: r4 =>
          match decodeOptNat r4 with
          | none => none
          | some (lastMintEp, r5) =>
            match r5 with
            | exprSum :: shLocked :: nextPid :: mstSum :: nComm :: fMax :: tThr ::
              oHwm :: oWin :: commitNonce :: r6 =>
              match decodeActivePools r6 with
              | none => none
              | some (actPools, r7) =>
                match decodeDrainingPools r7 with
                | none => none
                | some (drPools, r8) =>
                  match decodeNatList r8 with
                  | none => none
                  | some (popRecs, r9) =>
                    match decodeNatList r9 with
                    | none => none
                    | some (slashed, r10) =>
                      match decodeNatList r10 with
                      | none => none
                      | some (unbonded, r11) =>
                        match decodeNatList r11 with
                        | none => none
                        | some (spentNulls, r12) =>
                          match decodeNatPairs r12 with
                          | none => none
                          | some (bondedBals, r13) =>
                            match decodeNatList r13 with
                            | some (auxRoot, []) =>
                              some {
                                chainId := chainId
                                shardId := shardId
                                height := height
                                epoch := epoch
                                view := view
                                activeCommitteeRoot := activeCommRoot
                                epochPhase := epPhase
                                freezeState := frz
                                supply := {
                                  totalMinted := tMint
                                  circulatingSupply := circ
                                  totalBurned := tBurn
                                  totalBonded := tBond
                                  liquidSupply := liq
                                  lastMintedEpoch := lastMintEp
                                }
                                expressBalancesSum := exprSum
                                shieldedTotalLocked := shLocked
                                activePools := actPools
                                drainingPools := drPools
                                nextPoolId := nextPid
                                mstRootSum := mstSum
                                bftParams := {
                                  committeeSize := nComm
                                  maxFaults := fMax
                                  threshold := tThr
                                }
                                otsWindow := { hwm := oHwm, window := oWin }
                                lastCommitNonce := commitNonce
                                popUsedReceipts := popRecs
                                slashedValidators := slashed
                                unbondedValidators := unbonded
                                spentShieldNullifiers := spentNulls
                                bondedBalances := bondedBals
                                auxStateRoot := auxRoot
                              }
                            | _ => none
            | _ => none
        | _ => none
  | _ => none

private theorem decodeBootRecord_encodeBootRecord_tail (r : DurableBootRecord) (extra : List Nat) :
    decodeBootRecord (encodeBootRecord r ++ extra) =
      if extra.isEmpty then some r else none := by
  cases r with
  | mk chainId shardId height epoch view activeCommRoot epPhase frz sup exprSum shLocked actPools drPools
       nextPid mstSum bftP otsW commitNonce popRecs slashed unbonded spentNulls bondedBals auxRoot =>
    cases sup with
    | mk tMint circ tBurn tBond liq lastMintEp =>
      cases bftP with
      | mk nComm fMax tThr =>
        cases otsW with
        | mk oHwm oWin =>
          unfold encodeBootRecord decodeBootRecord
          cases epPhase <;> cases frz <;> cases lastMintEp <;>
            simp only [encodeEpochPhase, encodeFreezeState, encodeOptNat,
              List.append_assoc, List.cons_append, List.nil_append,
              decodeEpochPhase, decodeFreezeState, decodeOptNat] <;>
            (rw [decodeActivePools_encode]; dsimp only;
             rw [decodeDrainingPools_encode]; dsimp only;
             rw [decodeNatList_encodeNatList]; dsimp only;
             rw [decodeNatList_encodeNatList]; dsimp only;
             rw [decodeNatList_encodeNatList]; dsimp only;
             rw [decodeNatList_encodeNatList]; dsimp only;
             rw [decodeNatPairs_encode]; dsimp only;
             rw [decodeNatList_encodeNatList];
             cases extra <;> rfl)

/-- Theorem (`boot_encode_decode_roundtrip`, `MED-01`, `FRM-01`):
    Canonical encoding and strict decoding of [`DurableBootRecord`] is an exact lossless
    roundtrip (preserving header, active/draining pools, PoP replay nonces, slashed validators,
    spent nullifiers, per-account bonded balances, and `auxStateRoot`) AND strictly rejects
    ANY non-empty trailing byte suffix. -/
theorem boot_encode_decode_roundtrip (r : DurableBootRecord) :
    decodeBootRecord (encodeBootRecord r) = some r ∧
    ∀ extra : List Nat, extra ≠ [] → decodeBootRecord (encodeBootRecord r ++ extra) = none := by
  constructor
  · have h := decodeBootRecord_encodeBootRecord_tail r []
    simpa using h
  · intro extra hne
    have h := decodeBootRecord_encodeBootRecord_tail r extra
    cases extra with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simpa using h

/-- Reconstruct the canonical spent-leaf list directly from a persisted `OtsWindow` (`FRM-01`):
    returns `[]` when `w.window = 0`, and otherwise enumerates every `w.hwm - d` with `d < 64`,
    `d ≤ w.hwm`, and `bitIsSet w.window d = true`. -/
def otsWindowCanonicalSpent (w : OtsWindow) : List Nat :=
  if w.window == 0 then []
  else
    ((List.range 64).filter (fun d => decide (d ≤ w.hwm) && bitIsSet w.window d)).map (fun d => w.hwm - d)

private theorem otsWindowCanonicalSpent_tracks (w : OtsWindow)
    (hlt : w.window < POW64_OTS)
    (hhwm : w.hwm ≤ U64_MAX)
    (hbit0 : w.window = 0 ∨ bitIsSet w.window 0 = true) :
    w.Tracks (otsWindowCanonicalSpent w) := by
  refine ⟨hlt, hhwm, ?_, ?_⟩
  · constructor
    · intro hz
      simp [otsWindowCanonicalSpent, hz]
    · intro hempty
      by_cases hz : w.window = 0
      · exact hz
      · have hb0 : bitIsSet w.window 0 = true := by
          rcases hbit0 with h | h
          · exact False.elim (hz h)
          · exact h
        have hne_b : (w.window == 0) = false := beq_false_of_ne hz
        simp only [otsWindowCanonicalSpent, hne_b, Bool.false_eq_true, ↓reduceIte] at hempty
        have h0_mem : 0 ∈ (List.range 64).filter (fun d => decide (d ≤ w.hwm) && bitIsSet w.window d) := by
          rw [List.mem_filter]
          refine ⟨List.mem_range.mpr (by decide), ?_⟩
          simp [hb0]
        have hmap_mem : w.hwm - 0 ∈
            ((List.range 64).filter (fun d => decide (d ≤ w.hwm) && bitIsSet w.window d)).map
              (fun d => w.hwm - d) :=
          List.mem_map.mpr ⟨0, h0_mem, rfl⟩
        rw [hempty] at hmap_mem
        cases hmap_mem
  · intro x hx
    unfold otsWindowCanonicalSpent at hx
    split at hx
    · cases hx
    · rw [List.mem_map] at hx
      rcases hx with ⟨d, hd, rfl⟩
      rw [List.mem_filter] at hd
      rcases hd with ⟨hdr, hpred⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      rcases hpred with ⟨hdle, hbit⟩
      refine ⟨Nat.sub_le _ _, fun _ => ?_⟩
      have hsub : w.hwm - (w.hwm - d) = d := Nat.sub_sub_self hdle
      rw [hsub]
      exact hbit

private def activePoolValidBool (p : ShieldedPoolTurnstile) : Bool :=
  (p.totalWithdrawn + p.locked == p.totalDeposited) &&
  decide (p.locked ≤ p.supplyCap) &&
  (p.drainOnly == false)

private def drainingPoolValidBool (d : DrainingPoolEntry) : Bool :=
  (d.totalWithdrawn + d.locked == d.totalDeposited) &&
  decide (d.locked ≤ d.supplyCap)

private def epochPhaseValidBool (ep : Nat) : EpochPhase → Bool
  | .active e => e == ep
  | .resharingDrain e1 e2 => (e1 == ep) && (e2 == ep + 1)

/-- Executable boot restoration and invariant verifier matching Rust
    `DurableKernel::open_or_genesis` + `KernelEngine::from_verified_boot_state` (`CRIT-02`,
    `MED-01`, `FRM-01`).

    Strictly parses canonical bytes, checks `chainId`, `minSeq`, `BftParams`, global supply
    conservation, epoch ceiling, active & draining `TurnstileRegistry` solvency and locked
    total equality, MST sum equality, OTS window bounds & bit-0 sentinel, epoch phase consistency,
    slash-before-unbond disjointness, per-account `bondedBalances` conservation, and canonical
    `auxStateRoot` binding! Reconstructs `otsSpentHistory` purely from `raw` with ZERO external
    assumptions. -/
def restoreVerifiedBootState (raw : List Nat) (expectedChainId minSeq : Nat) :
    Option KernelStateHeader :=
  match decodeBootRecord raw with
  | none => none
  | some r =>
    let ok :=
      (r.chainId == expectedChainId) &&
      decide (minSeq ≤ r.lastCommitNonce) &&
      r.bftParams.isValid &&
      (r.supply.circulatingSupply + r.supply.totalBurned == r.supply.totalMinted) &&
      (r.supply.liquidSupply + r.supply.totalBonded == r.supply.circulatingSupply) &&
      decide (r.supply.totalMinted ≤ maxCumulativeSupplyAtEpoch r.epoch) &&
      decide (r.activePools.length ≤ MAX_ACTIVE_POOLS) &&
      (sumActiveLocked r.activePools + sumDrainingLocked r.drainingPools == r.shieldedTotalLocked) &&
      (r.expressBalancesSum + r.shieldedTotalLocked == r.supply.liquidSupply) &&
      (r.mstRootSum == r.expressBalancesSum) &&
      r.activePools.all activePoolValidBool &&
      r.drainingPools.all drainingPoolValidBool &&
      epochPhaseValidBool r.epoch r.epochPhase &&
      decide (r.otsWindow.window < POW64_OTS) &&
      decide (r.otsWindow.hwm ≤ U64_MAX) &&
      (((r.otsWindow.window == 0) && (r.otsWindow.hwm == 0)) ||
        ((r.otsWindow.window != 0) && bitIsSet r.otsWindow.window 0)) &&
      (r.supply.lastMintedEpoch.elim true (fun ep => decide (ep ≤ r.epoch))) &&
      r.unbondedValidators.all (fun v => !r.slashedValidators.contains v) &&
      uniqueKeysBool r.bondedBalances &&
      (assocSum r.bondedBalances == r.supply.totalBonded) &&
      (r.auxStateRoot == computeBootAuxStateRoot r)
    if !ok then none
    else
      some {
        chainId := r.chainId
        shardId := r.shardId
        height := r.height
        epoch := r.epoch
        view := r.view
        activeCommitteeRoot := r.activeCommitteeRoot
        epochPhase := r.epochPhase
        freezeState := r.freezeState
        ledger := {
          supply := r.supply
          expressBalancesSum := r.expressBalancesSum
          activePools := r.activePools
          drainingPools := r.drainingPools
          nextPoolId := r.nextPoolId
          epoch := r.epoch
        }
        bondedBalances := r.bondedBalances
        mstRootSum := r.mstRootSum
        lockState := {
          committedHeight := r.height
          committedTag := 0
          hasLock := false
          lockedHeight := 0
          lockedView := 0
          lockedTag := 0
        }
        bftParams := r.bftParams
        otsWindow := r.otsWindow
        otsSpentHistory := otsWindowCanonicalSpent r.otsWindow
        lastCommitNonce := r.lastCommitNonce
        popUsedReceipts := r.popUsedReceipts
        slashedValidators := r.slashedValidators
        unbondedValidators := r.unbondedValidators
        spentShieldNullifiers := r.spentShieldNullifiers
        ckptDirtyPending := false
      }

/-- Non-tautological Boot Deserialization Soundness Theorem (`CRIT-02`, `MED-01`, `FRM-01`, `AUD-LOW-01`):
    With ZERO external OTS-tracking assumptions, whenever
    `restoreVerifiedBootState raw expectedChainId minSeq = some st`, the restored
    `KernelStateHeader` provably satisfies ALL 11 `CommitGateInvariant` properties (including
    derived `st.otsWindow.Tracks st.otsSpentHistory` and per-account `bondedBalances` conservation!),
    exact `expectedChainId`, `minSeq ≤ lastCommitNonce`, and exact `TurnstileRegistry` + Express
    conservation against `supply.liquidSupply`! -/
theorem boot_deserialization_soundness (raw : List Nat) (expectedChainId minSeq : Nat)
    (st : KernelStateHeader)
    (hrest : restoreVerifiedBootState raw expectedChainId minSeq = some st) :
    CommitGateInvariant st ∧
    st.chainId = expectedChainId ∧
    minSeq ≤ st.lastCommitNonce ∧
    sumActiveLocked st.ledger.activePools + sumDrainingLocked st.ledger.drainingPools +
      st.ledger.expressBalancesSum = st.ledger.supply.liquidSupply := by
  unfold restoreVerifiedBootState at hrest
  cases hdec : decodeBootRecord raw with
  | none => rw [hdec] at hrest; cases hrest
  | some r =>
    rw [hdec] at hrest
    dsimp only at hrest
    split at hrest
    · cases hrest
    · rename_i hok_not
      injection hrest with hEq; subst hEq
      have hok :
          ((r.chainId == expectedChainId) &&
            decide (minSeq ≤ r.lastCommitNonce) &&
            r.bftParams.isValid &&
            (r.supply.circulatingSupply + r.supply.totalBurned == r.supply.totalMinted) &&
            (r.supply.liquidSupply + r.supply.totalBonded == r.supply.circulatingSupply) &&
            decide (r.supply.totalMinted ≤ maxCumulativeSupplyAtEpoch r.epoch) &&
            decide (r.activePools.length ≤ MAX_ACTIVE_POOLS) &&
            (sumActiveLocked r.activePools + sumDrainingLocked r.drainingPools == r.shieldedTotalLocked) &&
            (r.expressBalancesSum + r.shieldedTotalLocked == r.supply.liquidSupply) &&
            (r.mstRootSum == r.expressBalancesSum) &&
            r.activePools.all activePoolValidBool &&
            r.drainingPools.all drainingPoolValidBool &&
            epochPhaseValidBool r.epoch r.epochPhase &&
            decide (r.otsWindow.window < POW64_OTS) &&
            decide (r.otsWindow.hwm ≤ U64_MAX) &&
            (((r.otsWindow.window == 0) && (r.otsWindow.hwm == 0)) ||
              ((r.otsWindow.window != 0) && bitIsSet r.otsWindow.window 0)) &&
            (r.supply.lastMintedEpoch.elim true (fun ep => decide (ep ≤ r.epoch))) &&
            r.unbondedValidators.all (fun v => !r.slashedValidators.contains v) &&
            uniqueKeysBool r.bondedBalances &&
            (assocSum r.bondedBalances == r.supply.totalBonded) &&
            (r.auxStateRoot == computeBootAuxStateRoot r)) = true := by
        cases hc :
            ((r.chainId == expectedChainId) &&
              decide (minSeq ≤ r.lastCommitNonce) &&
              r.bftParams.isValid &&
              (r.supply.circulatingSupply + r.supply.totalBurned == r.supply.totalMinted) &&
              (r.supply.liquidSupply + r.supply.totalBonded == r.supply.circulatingSupply) &&
              decide (r.supply.totalMinted ≤ maxCumulativeSupplyAtEpoch r.epoch) &&
              decide (r.activePools.length ≤ MAX_ACTIVE_POOLS) &&
              (sumActiveLocked r.activePools + sumDrainingLocked r.drainingPools == r.shieldedTotalLocked) &&
              (r.expressBalancesSum + r.shieldedTotalLocked == r.supply.liquidSupply) &&
              (r.mstRootSum == r.expressBalancesSum) &&
              r.activePools.all activePoolValidBool &&
              r.drainingPools.all drainingPoolValidBool &&
              epochPhaseValidBool r.epoch r.epochPhase &&
              decide (r.otsWindow.window < POW64_OTS) &&
              decide (r.otsWindow.hwm ≤ U64_MAX) &&
              (((r.otsWindow.window == 0) && (r.otsWindow.hwm == 0)) ||
                ((r.otsWindow.window != 0) && bitIsSet r.otsWindow.window 0)) &&
              (r.supply.lastMintedEpoch.elim true (fun ep => decide (ep ≤ r.epoch))) &&
              r.unbondedValidators.all (fun v => !r.slashedValidators.contains v) &&
              uniqueKeysBool r.bondedBalances &&
              (assocSum r.bondedBalances == r.supply.totalBonded) &&
              (r.auxStateRoot == computeBootAuxStateRoot r))
        · exact False.elim (hok_not (by rw [hc]; rfl))
        · rfl
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      rcases hok with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hchain, hseq⟩, hbft⟩, hcirc⟩, hliq⟩, hcap⟩, hplen⟩, hsh⟩, hcons⟩, hmst⟩,
          hactAll⟩, hdrAll⟩, hphaseB⟩, hwin⟩, hhwm⟩, hbit0Full⟩, _hlastMint⟩, hunbAll⟩, hubB⟩, hsumB⟩, _haux⟩
      have hbit0 : r.otsWindow.window = 0 ∨ bitIsSet r.otsWindow.window 0 = true := by
        rcases hbit0Full with ⟨hz, _⟩ | ⟨_, hb⟩
        · exact Or.inl hz
        · exact Or.inr hb
      have hactValid : ∀ p ∈ r.activePools, p.Valid := by
        intro p hp
        have hb := List.all_eq_true.mp hactAll p hp
        unfold activePoolValidBool at hb
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
        exact ⟨hb.1.1, hb.1.2, hb.2⟩
      have hdrValid : ∀ d ∈ r.drainingPools, d.Valid := by
        intro d hd
        have hb := List.all_eq_true.mp hdrAll d hd
        unfold drainingPoolValidBool at hb
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
        exact ⟨hb.1, hb.2⟩
      have hphaseP :
          match r.epochPhase with
          | .active e => e = r.epoch
          | .resharingDrain e1 e2 => e1 = r.epoch ∧ e2 = r.epoch + 1 := by
        cases hph : r.epochPhase with
        | active e =>
          rw [hph] at hphaseB
          unfold epochPhaseValidBool at hphaseB
          exact beq_iff_eq.mp hphaseB
        | resharingDrain e1 e2 =>
          rw [hph] at hphaseB
          unfold epochPhaseValidBool at hphaseB
          simp only [Bool.and_eq_true, beq_iff_eq] at hphaseB
          exact hphaseB
      have hsu : ∀ v ∈ r.unbondedValidators, v ∉ r.slashedValidators := by
        intro v hv hvs
        have hb := List.all_eq_true.mp hunbAll v hv
        have hcont : r.slashedValidators.contains v = true := List.contains_iff_mem.mpr hvs
        rw [hcont] at hb
        cases hb
      have hledValid : ValidInvariant {
          supply := r.supply
          expressBalancesSum := r.expressBalancesSum
          activePools := r.activePools
          drainingPools := r.drainingPools
          nextPoolId := r.nextPoolId
          epoch := r.epoch } :=
        ⟨⟨⟨hcirc, hliq⟩, hcap⟩, hplen, by dsimp only; omega, hactValid, hdrValid⟩
      have hlockValid : LockState.Valid {
          committedHeight := r.height
          committedTag := 0
          hasLock := false
          lockedHeight := 0
          lockedView := 0
          lockedTag := 0 } := by
        intro hc; cases hc
      have hots := otsWindowCanonicalSpent_tracks r.otsWindow hwin hhwm hbit0
      refine ⟨⟨hledValid, hmst, rfl, hbft, hlockValid, hots, hphaseP, hsu,
        Nat.le_refl _, hwin, fun d hd => (hdrValid d hd).1,
        ⟨uniqueKeys_of_bool r.bondedBalances hubB, hsumB⟩⟩, hchain, hseq, by dsimp only; omega⟩

/-- Theorem (`wiped_turnstile_boot_rejected`, `CRIT-02` formal closure):
    Any boot record whose `TurnstileRegistry` (`activePools`, `drainingPools`) was wiped to
    empty while `shieldedTotalLocked > 0` is PROVABLY REJECTED (`none`) by
    `restoreVerifiedBootState`! -/
theorem wiped_turnstile_boot_rejected (r : DurableBootRecord)
    (expectedChainId minSeq : Nat)
    (hshielded : r.shieldedTotalLocked > 0) :
    restoreVerifiedBootState
      (encodeBootRecord { r with activePools := [], drainingPools := [] })
      expectedChainId minSeq = none := by
  unfold restoreVerifiedBootState
  rw [(boot_encode_decode_roundtrip { r with activePools := [], drainingPools := [] }).1]
  have hneq : (sumActiveLocked [] + sumDrainingLocked [] == r.shieldedTotalLocked) = false := by
    simp only [sumActiveLocked, sumDrainingLocked, Nat.add_zero]
    exact beq_false_of_ne (by omega)
  simp [hneq]

-- ============================================================================
-- 6. Canonical Claimed-Header Binding & f = 0 Anti-Freeze Gate (`CRITICAL-01`, `KRN-01`, `FRM-01`)
-- ============================================================================

/-- Theorem (`unauthenticated_or_stale_proposal_never_freezes`, `CRITICAL-01`, `FRM-01`):
    An unprivileged peer (`f = 0`) can NEVER trip `StageFreezeDecision.freezeByzantineQuorum`:
    (1) Stale or out-of-order height (`proposalHeight ≠ st.height + 1`) NEVER freezes.
    (2) Delayed lower-view Finality QC (`st.lockState.hasLock = true ∧ proposalView < st.lockState.lockedView`)
        NEVER freezes.
    (3) Missing claimed header, unbound digest, substituted proposal (`ch.txRoot ≠ proposalOpsRoot`),
        or mismatched parent hash (`ch.prevHeaderHash ≠ currentHeaderHash`) NEVER freezes. -/
theorem unauthenticated_or_stale_proposal_never_freezes
    (st : KernelStateHeader) (currentHeaderHash : Nat) (qc : VerifiedQuorumCert)
    (proposalHeight proposalView proposedHash : Nat) (proposalOpsRoot : List Nat)
    (claimed : Option ClaimedHeaderCheck) (executionValid : Bool)
    (hbad :
      proposalHeight ≠ st.height + 1 ∨
      (st.lockState.hasLock = true ∧ proposalView < st.lockState.lockedView) ∨
      claimedHeaderCanonicallyBound st currentHeaderHash qc proposalView proposalOpsRoot claimed = false) :
    ∀ ev, evaluateStageWaveFreezeGate st currentHeaderHash qc proposalHeight proposalView
      proposedHash proposalOpsRoot claimed executionValid ≠ .freezeByzantineQuorum ev := by
  intro ev
  unfold evaluateStageWaveFreezeGate
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · rename_i _ hHeightEq
      have hh : proposalHeight = st.height + 1 := Classical.byContradiction hHeightEq
      split
      · intro h; cases h
      · rename_i hNotStaleView
        split
        · intro h; cases h
        · rcases hbad with hne | hview | hunbound
          · exact False.elim (hne hh)
          · exact False.elim (hNotStaleView hview)
          · simp [hunbound]

/-- Theorem (`wave_ops_root_binds_auth_context_and_withdraw_qc`, `KRN-01`, `FRM-01`, `AUD-LOW-02`):
    `computeWaveOpsRoot` is strictly injective over `authContext`, `withdrawQcContext`,
    `withdrawQcCommitteeRoot`, and `withdrawQcBftParams`: swapping ANY of those fields on an
    honest wave proposal strictly alters `computeWaveOpsRoot`! -/
theorem wave_ops_root_binds_auth_context_and_withdraw_qc
    (ops1 ops2 : WaveOpsInput)
    (hdiff :
      ops1.authContext ≠ ops2.authContext ∨
      ops1.withdrawQcContext ≠ ops2.withdrawQcContext ∨
      ops1.withdrawQcCommitteeRoot ≠ ops2.withdrawQcCommitteeRoot ∨
      ops1.withdrawQcBftParams ≠ ops2.withdrawQcBftParams) :
    computeWaveOpsRoot ops1 ≠ computeWaveOpsRoot ops2 := by
  intro heq
  cases ops1 with
  | mk p1 s1 o1 ac1 wd1 wh1 wv1 wc1 wr1 wb1 =>
    cases ops2 with
    | mk p2 s2 o2 ac2 wd2 wh2 wv2 wc2 wr2 wb2 =>
      cases ac1; cases ac2; cases wc1; cases wc2; cases wb1; cases wb2
      simp only [computeWaveOpsRoot, encodeReplayContext, encodeBftParams,
        List.cons_append, List.nil_append, List.cons.injEq, and_true] at heq
      rcases heq with ⟨_, _, _, hc1, hs1, he1, hp1, hd1, _, _, _, hc2, hs2, he2, hp2, hd2, hr, bn, bf, bt⟩
      subst hc1; subst hs1; subst he1; subst hp1; subst hd1
      subst hc2; subst hs2; subst he2; subst hp2; subst hd2; subst hr
      subst bn; subst bf; subst bt
      rcases hdiff with h | h | h | h <;> exact h rfl

/-- Theorem (`step_commit_gate_swapped_context_never_freezes`, `KRN-01`, `FRM-01`, `AUD-LOW-02`):
    Connected DIRECTLY to `stepCommitGate`: if an honest committee signed `ch` committing to
    `ch.txRoot = computeWaveOpsRoot honestOps`, and an unprivileged attacker swaps `authContext`,
    `withdrawQcContext`, `withdrawQcCommitteeRoot`, or `withdrawQcBftParams` to obtain `poisonedOps`,
    then `stepCommitGate st (.emergencySafetyFreeze ... poisonedOps (some ch)) = none` (NEVER freezes L1)! -/
theorem step_commit_gate_swapped_context_never_freezes
    (st : KernelStateHeader) (currentHeaderHash : Nat) (qc : VerifiedQuorumCert)
    (proposalHeight proposalView proposedHash : Nat)
    (honestOps poisonedOps : WaveOpsInput) (ch : ClaimedHeaderCheck)
    (hbound : ch.txRoot = computeWaveOpsRoot honestOps)
    (hswap :
      honestOps.authContext ≠ poisonedOps.authContext ∨
      honestOps.withdrawQcContext ≠ poisonedOps.withdrawQcContext ∨
      honestOps.withdrawQcCommitteeRoot ≠ poisonedOps.withdrawQcCommitteeRoot ∨
      honestOps.withdrawQcBftParams ≠ poisonedOps.withdrawQcBftParams) :
    stepCommitGate st
      (.emergencySafetyFreeze currentHeaderHash qc proposalHeight proposalView proposedHash
        poisonedOps (some ch)) = none := by
  have hne : computeWaveOpsRoot honestOps ≠ computeWaveOpsRoot poisonedOps :=
    wave_ops_root_binds_auth_context_and_withdraw_qc honestOps poisonedOps hswap
  have htx_false : (ch.txRoot == computeWaveOpsRoot poisonedOps) = false :=
    beq_false_of_ne (by rw [hbound]; exact hne)
  have hunbound :
      claimedHeaderCanonicallyBound st currentHeaderHash qc proposalView
        (computeWaveOpsRoot poisonedOps) (some ch) = false := by
    unfold claimedHeaderCanonicallyBound
    simp [htx_false]
  have hnot_freeze :=
    unauthenticated_or_stale_proposal_never_freezes st currentHeaderHash qc proposalHeight
      proposalView proposedHash (computeWaveOpsRoot poisonedOps) (some ch) false
      (Or.inr (Or.inr hunbound))
  simp only [stepCommitGate]
  split
  · rfl
  · cases hgate : evaluateStageWaveFreezeGate st currentHeaderHash qc proposalHeight proposalView
        proposedHash (computeWaveOpsRoot poisonedOps) (some ch) false with
    | freezeByzantineQuorum ev => exact False.elim (hnot_freeze ev hgate)
    | accepted => rfl
    | rejectUnbound => rfl
    | rejectStaleHeight => rfl
    | rejectStaleView => rfl

/-- Theorem (`claimed_header_shard_or_committee_mismatch_never_freezes`, `AUD-LOW-02`):
    If a claimed post-state header mismatches `st.shardId` OR `st.activeCommitteeRoot`,
    `emergencySafetyFreeze` ALWAYS returns `none` and NEVER freezes L1! -/
theorem claimed_header_shard_or_committee_mismatch_never_freezes
    (st : KernelStateHeader) (currentHeaderHash : Nat) (qc : VerifiedQuorumCert)
    (proposalHeight proposalView proposedHash : Nat)
    (ops : WaveOpsInput) (ch : ClaimedHeaderCheck)
    (hmismatch : ch.shardId ≠ st.shardId ∨ ch.activeCommitteeRoot ≠ st.activeCommitteeRoot) :
    stepCommitGate st
      (.emergencySafetyFreeze currentHeaderHash qc proposalHeight proposalView proposedHash
        ops (some ch)) = none := by
  have hunbound :
      claimedHeaderCanonicallyBound st currentHeaderHash qc proposalView
        (computeWaveOpsRoot ops) (some ch) = false := by
    unfold claimedHeaderCanonicallyBound
    rcases hmismatch with hsh | hcomm
    · have hbf : (ch.shardId == st.shardId) = false := beq_false_of_ne hsh
      simp [hbf]
    · have hbf : (ch.activeCommitteeRoot == st.activeCommitteeRoot) = false := beq_false_of_ne hcomm
      simp [hbf]
  have hnot_freeze :=
    unauthenticated_or_stale_proposal_never_freezes st currentHeaderHash qc proposalHeight
      proposalView proposedHash (computeWaveOpsRoot ops) (some ch) false
      (Or.inr (Or.inr hunbound))
  simp only [stepCommitGate]
  split
  · rfl
  · cases hgate : evaluateStageWaveFreezeGate st currentHeaderHash qc proposalHeight proposalView
        proposedHash (computeWaveOpsRoot ops) (some ch) false with
    | freezeByzantineQuorum ev => exact False.elim (hnot_freeze ev hgate)
    | accepted => rfl
    | rejectUnbound => rfl
    | rejectStaleHeight => rfl
    | rejectStaleView => rfl

end VernamKernel.CommitGate
