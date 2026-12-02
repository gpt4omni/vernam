import VernamKernel.Constants
import VernamKernel.Field127

/-!
# VernamKernel.SpdzMac

Machine-checked soundness proofs for Vernam's dishonest-majority `(N - 1)`-of-`N`
SPDZ IT-MAC layer over `F_(2^127 - 1)`:
- Unique honest `alpha_h` solution (`<= 1 / (2^127 - 1)` forgery probability)
- C-01 commit-before-challenge Schwartz-Zippel RLC polynomial root bound (`<= d` roots)
- Closure-scoped `AtomicU8` `EpochTaintLatch` (`IDLE / OPENING_IN_FLIGHT / TAINTED`):
  monotonic absorbing taint latch, irreversible abort, and single-query abort bound
  across arbitrary concurrent interleavings.

Aligned with `vernam-kernel/src/spdz.rs`, `vernam-kernel/src/mpc_checks.rs`,
and Blueprint v3 Section 2.3 & Section 3.2.
-/

namespace VernamKernel.SpdzMac

open VernamKernel
open VernamKernel.Field127

-- ============================================================================
-- 1. SPDZ IT-MAC Residual & Unique Alpha Forgery Bound (<= 2^-127)
-- ============================================================================

/-- Party `i`'s SPDZ MAC residual: `sigma_i = mac_i - alpha_i * opened_val (mod P)`. -/
def macResidual (macShare alphaI openedVal : Nat) : Nat :=
  subModRaw macShare (mulModRaw alphaI openedVal)

/-- Sum of canonical field elements modulo `PRIME_P`. -/
def sumModP : List Nat → Nat
  | [] => 0
  | x :: xs => addModRaw x (sumModP xs)

/-- Constant-time-equivalent verification that MAC residuals sum to `0 (mod P)`. -/
def verifyMacResidualsSumZero (residuals : List Nat) : Bool :=
  !residuals.isEmpty && residuals.all isCanonical && (sumModP residuals == 0)

private theorem cancel_nonzero_mul_mod {dx a1 a2 : Nat}
    (hdx0 : 0 < dx) (hdxp : dx < P) (ha1 : a1 < P) (ha2 : a2 < P)
    (heq : (a1 * dx) % P = (a2 * dx) % P) : a1 = a2 := by
  rcases inv_mod_correct dx hdx0 hdxp with ⟨inv, _, _, _, hinv⟩
  have h1 : (a1 * (dx * inv)) % P = a1 := by
    calc
      (a1 * (dx * inv)) % P = (a1 * ((dx * inv) % P)) % P := by rw [Nat.mul_mod_mod]
      _ = (a1 * 1) % P := by rw [hinv]
      _ = a1 := by rw [Nat.mul_one]; exact Nat.mod_eq_of_lt ha1
  have h2 : (a2 * (dx * inv)) % P = a2 := by
    calc
      (a2 * (dx * inv)) % P = (a2 * ((dx * inv) % P)) % P := by rw [Nat.mul_mod_mod]
      _ = (a2 * 1) % P := by rw [hinv]
      _ = a2 := by rw [Nat.mul_one]; exact Nat.mod_eq_of_lt ha2
  calc
    a1 = (a1 * (dx * inv)) % P := h1.symm
    _ = ((a1 * dx) * inv) % P := by rw [Nat.mul_assoc]
    _ = ((a1 * dx) % P * inv) % P := by rw [Nat.mod_mul_mod]
    _ = ((a2 * dx) % P * inv) % P := by rw [heq]
    _ = ((a2 * dx) * inv) % P := by rw [Nat.mod_mul_mod]
    _ = (a2 * (dx * inv)) % P := by rw [Nat.mul_assoc]
    _ = a2 := h2

/-- Core IT-MAC soundness theorem (`spdz_mac_forgery_bound`):
    For any nonzero opening error `dx` (`0 < dx < P`) and any adversary MAC offset `dm < P`
    and corrupt key share `alphaC < P`, AT MOST ONE honest MAC key share `alphaH < P`
    satisfies `dm = (alphaC + alphaH) * dx (mod P)`.
    Since `alphaH` is uniform over `F_P` (`|F_P| = 2^127 - 1`), active forgery succeeds
    with probability at most `1 / (2^127 - 1)`. -/
theorem it_mac_unique_alpha_solution (dx dm alphaC a1 a2 : Nat)
    (hdx0 : 0 < dx) (hdxp : dx < P)
    (ha1 : a1 < P) (ha2 : a2 < P)
    (hs1 : (((alphaC + a1) % P) * dx) % P = dm)
    (hs2 : (((alphaC + a2) % P) * dx) % P = dm) :
    a1 = a2 := by
  have hlt1 : (alphaC + a1) % P < P := Nat.mod_lt _ (by decide)
  have hlt2 : (alphaC + a2) % P < P := Nat.mod_lt _ (by decide)
  have hsum_eq : (alphaC + a1) % P = (alphaC + a2) % P :=
    cancel_nonzero_mul_mod hdx0 hdxp hlt1 hlt2 (hs1.trans hs2.symm)
  -- Cancel alphaC mod P
  have hsub : ∀ x, x < P → ((alphaC + x) % P + (P - alphaC % P)) % P = x := by
    intro x hx
    have h1 : (alphaC + x) % P = (alphaC % P + x) % P := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hx]
    have hltc : alphaC % P < P := Nat.mod_lt _ (by decide)
    rw [h1, Nat.mod_add_mod]
    have heq : alphaC % P + x + (P - alphaC % P) = P + x := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hx]
  calc
    a1 = ((alphaC + a1) % P + (P - alphaC % P)) % P := (hsub a1 ha1).symm
    _ = ((alphaC + a2) % P + (P - alphaC % P)) % P := by rw [hsum_eq]
    _ = a2 := hsub a2 ha2

/-- Alias matching Blueprint v3 Section 3.2 theorem name. -/
theorem spdz_mac_forgery_bound (dx dm alphaC a1 a2 : Nat)
    (hdx0 : 0 < dx) (hdxp : dx < P) (ha1 : a1 < P) (ha2 : a2 < P)
    (hs1 : (((alphaC + a1) % P) * dx) % P = dm)
    (hs2 : (((alphaC + a2) % P) * dx) % P = dm) :
    a1 = a2 :=
  it_mac_unique_alpha_solution dx dm alphaC a1 a2 hdx0 hdxp ha1 ha2 hs1 hs2

-- ============================================================================
-- 2. C-01 Commit-Before-Challenge RLC Polynomial Root Bound
-- ============================================================================

/-- Polynomial evaluation `∑_{i=0}^{k-1} coeffs[i] * x^i (mod P)` (ascending coefficients,
    matching `vernam-kernel/src/mpc_checks.rs::schwartz_zippel_rlc`). -/
def polyEvalModP : List Nat → Nat → Nat
  | [], _ => 0
  | c :: rest, x => (c + x * polyEvalModP rest x) % P

/-- C-01 commit-before-challenge transcript enforcing that residuals are fixed BEFORE
    sampling the public RLC challenge `gamma`. -/
inductive RlcTranscript where
  | committed (residuals : List Nat)
  | challenged (residuals : List Nat) (gamma : Nat)
  deriving Repr, DecidableEq

def RlcTranscript.issueChallenge (t : RlcTranscript) (gamma : Nat) : Option RlcTranscript :=
  match t with
  | .committed rs =>
    if 0 < gamma ∧ gamma < P then some (.challenged rs gamma) else none
  | .challenged _ _ => none

/-- Horner synthetic division of `p(X)` by `(X - r)` over `F_P`:
    returns `(quotientCoeffs, remainder = p(r))`. -/
def synDivModP : List Nat → Nat → List Nat × Nat
  | [], _ => ([], 0)
  | [c], _ => ([], c % P)
  | c :: rest, r =>
    let (qRest, remRest) := synDivModP rest r
    (remRest :: qRest, (c + r * remRest) % P)

private theorem synDivModP_rem (cs : List Nat) (r : Nat) :
    (synDivModP cs r).2 = polyEvalModP cs r := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => simp [synDivModP, polyEvalModP]
    | cons c2 tl =>
      simp only [synDivModP, polyEvalModP]
      rw [ih]
      rfl

private theorem synDivModP_length (c : Nat) (rest : List Nat) (r : Nat) :
    (synDivModP (c :: rest) r).1.length = rest.length := by
  induction rest generalizing c with
  | nil => rfl
  | cons c2 tl ih =>
    simp only [synDivModP, List.length_cons]
    exact congrArg Nat.succ (ih c2)

/-- Synthetic division identity over `F_P`:
    `polyEvalModP cs x = ((x + P - r) * polyEvalModP q x + polyEvalModP cs r) % P`. -/
private theorem synDivModP_eval (cs : List Nat) (r x : Nat) (hr : r < P) (_hx : x < P) :
    polyEvalModP cs x =
      ((x + P - r) * polyEvalModP (synDivModP cs r).1 x + polyEvalModP cs r) % P := by
  induction cs with
  | nil => simp [synDivModP, polyEvalModP]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp [synDivModP, polyEvalModP]
    | cons c2 tl =>
      have hrem := synDivModP_rem (c2 :: tl) r
      let q := (synDivModP (c2 :: tl) r).1
      let rem := (synDivModP (c2 :: tl) r).2
      have hsub_add : ((x + P - r) * rem + r * rem) % P = (x * rem) % P := by
        have h1 : (x + P - r) * rem + r * rem = (x + P) * rem := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [h1, Nat.add_mul, Nat.add_mul_mod_self_left]
      have hinner : polyEvalModP (c2 :: tl) x =
          ((x + P - r) * polyEvalModP q x + rem) % P := by
        dsimp only [q, rem]; rw [hrem]; exact ih
      have hstep_l : polyEvalModP (c :: c2 :: tl) x = (c + x * polyEvalModP (c2 :: tl) x) % P := rfl
      have hstep_q : (synDivModP (c :: c2 :: tl) r).1 = rem :: q := rfl
      have hstep_r : polyEvalModP (c :: c2 :: tl) r = (c + r * rem) % P := by
        dsimp only [rem]; rw [hrem]; rfl
      rw [hstep_l, hstep_q, hstep_r]
      have hlhs : (c + x * polyEvalModP (c2 :: tl) x) % P =
          (c + x * ((x + P - r) * polyEvalModP q x) + x * rem) % P := by
        rw [hinner, Nat.add_mod, Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod, Nat.add_assoc]
      have hrhs :
          ((x + P - r) * polyEvalModP (rem :: q) x + (c + r * rem) % P) % P =
          (c + x * ((x + P - r) * polyEvalModP q x) + ((x + P - r) * rem + r * rem)) % P := by
        change ((x + P - r) * ((rem + x * polyEvalModP q x) % P) + (c + r * rem) % P) % P = _
        rw [Nat.add_mod, Nat.mul_mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_add]
        have hcomm : (x + P - r) * (x * polyEvalModP q x) = x * ((x + P - r) * polyEvalModP q x) :=
          Nat.mul_left_comm (x + P - r) x (polyEvalModP q x)
        rw [hcomm]
        congr 1; omega
      rw [hlhs, hrhs]
      rw [Nat.add_mod, ← hsub_add, ← Nat.add_mod]

/-- Leading (last) coefficient of a nonempty list. -/
def leadCoeff : List Nat → Nat
  | [] => 0
  | [c] => c
  | _ :: rest => leadCoeff rest

private theorem synDivModP_leadCoeff (c : Nat) (rest : List Nat) (r : Nat)
    (hne : rest ≠ []) :
    leadCoeff (synDivModP (c :: rest) r).1 % P = leadCoeff rest % P := by
  induction rest generalizing c with
  | nil => exact False.elim (hne rfl)
  | cons c2 tl ih =>
    cases tl with
    | nil =>
      simp [synDivModP, leadCoeff]
    | cons c3 tl2 =>
      have hne' : c3 :: tl2 ≠ [] := by intro h; cases h
      have hih := ih c2 hne'
      have hq_cons : ∃ a b, (synDivModP (c2 :: c3 :: tl2) r).1 = a :: b := by
        exact ⟨_, _, rfl⟩
      rcases hq_cons with ⟨a, b, hab⟩
      have hlead_step : leadCoeff (synDivModP (c :: c2 :: c3 :: tl2) r).1 =
          leadCoeff (synDivModP (c2 :: c3 :: tl2) r).1 := by
        change leadCoeff ((synDivModP (c2 :: c3 :: tl2) r).2 :: (synDivModP (c2 :: c3 :: tl2) r).1) = _
        rw [hab]; rfl
      rw [hlead_step]
      exact hih

/-- Helper: list of distinct elements (`Nodup`). -/
def AllDistinct : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ AllDistinct xs

/-- Polynomial root bound over `F_(2^127 - 1)` (`rlc_commit_before_challenge_degree_bound`):
    Any polynomial `cs` of length `d + 1` with nonzero leading coefficient `leadCoeff cs % P ≠ 0`
    has AT MOST `d = cs.length - 1` distinct roots in `F_P`.
    Therefore, if the residuals are committed BEFORE sampling a uniform challenge `gamma ∈ F_P`,
    a nonzero residual vector collapses to `0` for at most `cs.length - 1` out of `P - 1`
    non-zero challenges! -/
theorem rlc_commit_before_challenge_degree_bound :
    ∀ (d : Nat) (cs : List Nat) (roots : List Nat),
      cs.length = d + 1 →
      leadCoeff cs % P ≠ 0 →
      AllDistinct roots →
      (∀ r ∈ roots, r < P ∧ polyEvalModP cs r = 0) →
      roots.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro cs roots hlen hlead _ hroots
    cases cs with
    | nil => simp at hlen
    | cons c tl =>
      cases tl with
      | cons _ _ => simp at hlen
      | nil =>
        cases roots with
        | nil => exact Nat.le_refl 0
        | cons r _ =>
          have hr := hroots r (List.mem_cons_self ..)
          simp only [polyEvalModP, Nat.mul_zero, Nat.add_zero] at hr
          simp only [leadCoeff] at hlead
          exact False.elim (hlead hr.2)
  | succ k ih =>
    intro cs roots hlen hlead hdist hroots
    cases roots with
    | nil => exact Nat.zero_le _
    | cons r rs =>
      rcases hdist with ⟨hr_not_in, hrs_dist⟩
      have hr_prop := hroots r (List.mem_cons_self ..)
      cases cs with
      | nil => simp at hlen
      | cons c rest =>
        have hrest_ne : rest ≠ [] := by
          intro hnil; subst hnil; simp at hlen
        have hq_len : (synDivModP (c :: rest) r).1.length = k + 1 := by
          rw [synDivModP_length]; simp at hlen; exact hlen
        have hq_lead : leadCoeff (synDivModP (c :: rest) r).1 % P ≠ 0 := by
          rw [synDivModP_leadCoeff c rest r hrest_ne]
          have hlead_eq : leadCoeff (c :: rest) = leadCoeff rest := by
            cases rest with | nil => exact False.elim (hrest_ne rfl) | cons _ _ => rfl
          rwa [← hlead_eq]
        have hrs_roots : ∀ x ∈ rs, x < P ∧ polyEvalModP (synDivModP (c :: rest) r).1 x = 0 := by
          intro x hx
          have hx_prop := hroots x (List.mem_cons_of_mem _ hx)
          have hx_ne_r : x ≠ r := fun heq => hr_not_in (heq ▸ hx)
          refine ⟨hx_prop.1, ?_⟩
          have heval := synDivModP_eval (c :: rest) r x hr_prop.1 hx_prop.1
          rw [hx_prop.2, hr_prop.2, Nat.add_zero] at heval
          have hdiff_mod_ne : (x + P - r) % P ≠ 0 := by
            by_cases hle : r ≤ x
            · have heq : x + P - r = P + (x - r) := by omega
              rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              omega
            · rw [Nat.mod_eq_of_lt (by omega)]
              omega
          have hmul0 : (((x + P - r) % P) * (polyEvalModP (synDivModP (c :: rest) r).1 x % P)) % P = 0 := by
            rw [← Nat.mul_mod]; exact heval.symm
          have hlt1 : (x + P - r) % P < P := Nat.mod_lt _ (by decide)
          have hlt2 : polyEvalModP (synDivModP (c :: rest) r).1 x % P < P := Nat.mod_lt _ (by decide)
          rcases (mul_mod_eq_zero_iff _ _ hlt1 hlt2).mp hmul0 with h1 | h2
          · exact False.elim (hdiff_mod_ne h1)
          · -- polyEvalModP returns a value < P
            have hpoly_lt : ∀ l y, polyEvalModP l y < P := by
              intro l y; cases l with
              | nil => exact (by decide : 0 < P)
              | cons _ _ => exact Nat.mod_lt _ (by decide)
            rwa [Nat.mod_eq_of_lt (hpoly_lt _ _)] at h2
        have hrec := ih (synDivModP (c :: rest) r).1 rs hq_len hq_lead hrs_dist hrs_roots
        simp only [List.length_cons]
        omega

/-- Alias matching Blueprint v3 Section 3.2 theorem name. -/
theorem post_opening_challenge_c01 (d : Nat) (cs roots : List Nat)
    (hlen : cs.length = d + 1) (hlead : leadCoeff cs % P ≠ 0)
    (hdist : AllDistinct roots)
    (hroots : ∀ r ∈ roots, r < P ∧ polyEvalModP cs r = 0) :
    roots.length ≤ d :=
  rlc_commit_before_challenge_degree_bound d cs roots hlen hlead hdist hroots

-- ============================================================================
-- 3. Closure-Scoped AtomicU8 EpochTaintLatch State Machine (Blueprint v3 §2.3)
-- ============================================================================

/-- Exact 3-state `AtomicU8` representation (`STATE_IDLE = 0`, `STATE_OPENING_IN_FLIGHT = 1`,
    `STATE_TAINTED = 2`). -/
inductive SpdzEpochState where
  | idle
  | openingInFlight
  | tainted
  deriving Repr, DecidableEq

/-- Per-shard, per-epoch SPDZ taint latch tracking concurrent opening queries. -/
structure SpdzLatch where
  shardId : Nat
  epochId : Nat
  state : SpdzEpochState
  abortQueries : Nat
  deriving Repr, DecidableEq

def SpdzLatch.new (shardId epochId : Nat) : SpdzLatch :=
  { shardId := shardId
    epochId := epochId
    state := .idle
    abortQueries := 0 }

/-- Concurrent interleaving actions on `EpochTaintLatch` (including `DropBomb` unwind / abort). -/
inductive LatchAction where
  | beginOpening
  | finishOpeningOk (receiptShardId : Nat) (receiptEpochId : Nat)
  | abortOrDropBomb
  | ensureUntainted
  deriving Repr, DecidableEq

/-- Single atomic transition of `EpochTaintLatch` matching `vernam-primitives/src/spdz.rs`
    (including `CRIT-04` CAS release `STATE_OPENING_IN_FLIGHT -> STATE_IDLE` which fails
    whenever a concurrent thread transitioned the latch to `STATE_TAINTED`). -/
def stepLatch (l : SpdzLatch) (act : LatchAction) : Option SpdzLatch :=
  match act with
  | .beginOpening =>
    match l.state with
    | .idle => some { l with state := .openingInFlight }
    | .openingInFlight => none  -- Busy (spin-then-yield backoff, never allows overlapping opening!)
    | .tainted => none          -- Permanently rejected
  | .finishOpeningOk rShard rEpoch =>
    match l.state with
    | .openingInFlight =>
      if rShard == l.shardId && rEpoch == l.epochId then
        some { l with state := .idle }
      else
        -- Receipt mismatch keeps DropBomb armed -> transitions permanently to TAINTED!
        some { l with state := .tainted, abortQueries := l.abortQueries + 1 }
    | _ => none
  | .abortOrDropBomb =>
    match l.state with
    | .openingInFlight =>
      some { l with state := .tainted, abortQueries := l.abortQueries + 1 }
    | .idle =>
      some { l with state := .tainted, abortQueries := l.abortQueries + 1 }
    | .tainted => none
  | .ensureUntainted =>
    match l.state with
    | .tainted => none
    | _ => some l

/-- Execute an arbitrary concurrent trace of latch transitions. -/
def runLatchTrace : SpdzLatch → List LatchAction → SpdzLatch
  | l, [] => l
  | l, a :: rest =>
    match stepLatch l a with
    | none => runLatchTrace l rest
    | some l' => runLatchTrace l' rest

/-- Theorem: `TAINTED` is a strictly monotonic absorbing state across arbitrary traces,
    and rejects all future `beginOpening` and `ensureUntainted` operations. -/
theorem taint_latch_irreversible (l : SpdzLatch) (trace : List LatchAction)
    (ht : l.state = .tainted) :
    (runLatchTrace l trace).state = .tainted ∧
    stepLatch (runLatchTrace l trace) .beginOpening = none ∧
    stepLatch (runLatchTrace l trace) .ensureUntainted = none := by
  have hstay : ∀ (s : SpdzLatch) (tr : List LatchAction),
      s.state = .tainted → (runLatchTrace s tr).state = .tainted := by
    intro s tr
    induction tr generalizing s with
    | nil => intro hs; exact hs
    | cons a rest ih =>
      intro hs
      unfold runLatchTrace
      cases a with
      | beginOpening => simp [stepLatch, hs]; exact ih s hs
      | finishOpeningOk _ _ => simp [stepLatch, hs]; exact ih s hs
      | abortOrDropBomb => simp [stepLatch, hs]; exact ih s hs
      | ensureUntainted => simp [stepLatch, hs]; exact ih s hs
  have hfin := hstay l trace ht
  refine ⟨hfin, ?_, ?_⟩
  · simp [stepLatch, hfin]
  · simp [stepLatch, hfin]

/-- Theorem: any MAC abort, panic unwind (`DropBomb`), or receipt mismatch permanently
    taints the epoch latch. -/
theorem abort_taints_epoch_permanently (l l' : SpdzLatch) (trace : List LatchAction)
    (habort : stepLatch l .abortOrDropBomb = some l') :
    l'.state = .tainted ∧ (runLatchTrace l' trace).state = .tainted := by
  have ht : l'.state = .tainted := by
    cases hst : l.state <;> simp [stepLatch, hst] at habort
    · cases habort; rfl
    · cases habort; rfl
  exact ⟨ht, (taint_latch_irreversible l' trace ht).1⟩

/-- Theorem (`concurrent_taint_blocks_finish_opening`, `CRIT-04`):
    If an opening is in flight (`l.state = .openingInFlight`) and a concurrent thread taints
    the latch via `.abortOrDropBomb`, a subsequent `.finishOpeningOk` (even with matching
    `(l.shardId, l.epochId)`) ALWAYS returns `none` and leaves the latch permanently `.tainted`
    (matching Rust's `compare_exchange(STATE_OPENING_IN_FLIGHT, STATE_IDLE)`). -/
theorem concurrent_taint_blocks_finish_opening (l l_tainted : SpdzLatch)
    (hinflight : l.state = .openingInFlight)
    (htaint : stepLatch l .abortOrDropBomb = some l_tainted) :
    l_tainted.state = .tainted ∧
    stepLatch l_tainted (.finishOpeningOk l.shardId l.epochId) = none ∧
    (runLatchTrace l_tainted [.finishOpeningOk l.shardId l.epochId]).state = .tainted := by
  have ht : l_tainted.state = .tainted := by
    simp [stepLatch, hinflight] at htaint
    cases htaint; rfl
  refine ⟨ht, ?_, ?_⟩
  · simp [stepLatch, ht]
  · exact (taint_latch_irreversible l_tainted [.finishOpeningOk l.shardId l.epochId] ht).1

/-- Invariant linking `abortQueries` and `state`. -/
def LatchInvariant (l : SpdzLatch) : Prop :=
  (l.state ≠ .tainted → l.abortQueries = 0) ∧
  (l.state = .tainted → l.abortQueries ≤ 1)

private theorem stepLatch_preserves_invariant (l l' : SpdzLatch) (act : LatchAction)
    (hinv : LatchInvariant l) (hstep : stepLatch l act = some l') :
    LatchInvariant l' := by
  rcases hinv with ⟨h0, h1⟩
  cases act with
  | beginOpening =>
    cases hst : l.state <;> simp [stepLatch, hst] at hstep
    subst hstep
    exact ⟨fun _ => h0 (by simp [hst]), fun hc => by cases hc⟩
  | finishOpeningOk rs re =>
    cases hst : l.state <;> simp [stepLatch, hst] at hstep
    split at hstep
    · injection hstep with hEq; subst hEq
      exact ⟨fun _ => h0 (by simp [hst]), fun hc => by cases hc⟩
    · injection hstep with hEq; subst hEq
      have hz := h0 (by simp [hst])
      exact ⟨fun hc => False.elim (hc rfl), fun _ => by dsimp only; omega⟩
  | abortOrDropBomb =>
    cases hst : l.state <;> simp [stepLatch, hst] at hstep
    · subst hstep
      have hz := h0 (by simp [hst])
      exact ⟨fun hc => False.elim (hc rfl), fun _ => by dsimp only; omega⟩
    · subst hstep
      have hz := h0 (by simp [hst])
      exact ⟨fun hc => False.elim (hc rfl), fun _ => by dsimp only; omega⟩
  | ensureUntainted =>
    cases hst : l.state <;> simp [stepLatch, hst] at hstep
    · subst hstep; exact ⟨h0, h1⟩
    · subst hstep; exact ⟨h0, h1⟩

/-- Theorem (`exclusive_opening_single_query_bound` / `atomic_u8_single_query_abort`):
    Starting from a fresh untainted `EpochTaintLatch`, across ANY arbitrary sequence of
    concurrent thread interleavings, at most ONE MAC-abort query can ever occur, and once
    it occurs the epoch is permanently `TAINTED`. -/
theorem exclusive_opening_single_query_bound (shardId epochId : Nat) (trace : List LatchAction) :
    let final := runLatchTrace (SpdzLatch.new shardId epochId) trace
    final.abortQueries ≤ 1 ∧ (final.abortQueries = 1 → final.state = .tainted) := by
  have hgen : ∀ (l : SpdzLatch) (tr : List LatchAction),
      LatchInvariant l → LatchInvariant (runLatchTrace l tr) := by
    intro l tr
    induction tr generalizing l with
    | nil => intro h; exact h
    | cons a rest ih =>
      intro h
      unfold runLatchTrace
      cases hs : stepLatch l a with
      | none => exact ih l h
      | some mid => exact ih mid (stepLatch_preserves_invariant l mid a h hs)
  have hinit : LatchInvariant (SpdzLatch.new shardId epochId) :=
    ⟨fun _ => rfl, fun hc => by cases hc⟩
  have hfin := hgen (SpdzLatch.new shardId epochId) trace hinit
  rcases hfin with ⟨h0, h1⟩
  dsimp only
  cases hst : (runLatchTrace (SpdzLatch.new shardId epochId) trace).state with
  | idle =>
    have hz := h0 (by rw [hst]; decide)
    exact ⟨by omega, fun hc => by omega⟩
  | openingInFlight =>
    have hz := h0 (by rw [hst]; decide)
    exact ⟨by omega, fun hc => by omega⟩
  | tainted =>
    exact ⟨h1 hst, fun _ => rfl⟩

/-- Alias matching Blueprint v3 Section 3.2 theorem name. -/
theorem atomic_u8_single_query_abort (shardId epochId : Nat) (trace : List LatchAction) :
    (runLatchTrace (SpdzLatch.new shardId epochId) trace).abortQueries ≤ 1 :=
  (exclusive_opening_single_query_bound shardId epochId trace).1

end VernamKernel.SpdzMac
