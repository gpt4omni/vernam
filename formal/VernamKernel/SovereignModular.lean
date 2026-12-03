import VernamKernel.Constants
import VernamKernel.CommitGate

/-!
# VernamKernel.SovereignModular

Machine-checked formalization of Vernam v6.0 Ring-0/Ring-1 modular primitives:
1. `multi_asset_conservation`: multi-asset ledger conservation (`sum_balances + burned == minted`)
   and strict cross-asset isolation across `register`, `mint`, `burn`, and `transfer`.
2. `subnet_turnstile_isolation`: per-`(SubnetId, AssetId)` gross `Delta_out` supply turnstile
   containment (`gross_withdrawn <= gross_deposited`, `escrowed == gross_deposited - gross_withdrawn`),
   monotonic `cum_refunded`, and strict cross-subnet / L1 isolation under arbitrary valid or invalid
   exit/refund/cancel/freeze sequences.
3. `subnet_freeze_isolated_from_l1`: freezing a misbehaving custom subnet leaves
   `L1.l1FreezeState == .active` and every other subnet active and untouched.
4. `maturity_window_blocks_premature_exit`: any exit claim with `now < initiated + T_maturity`
   is unconditionally rejected (`none`).
5. `asset_policy_immutable_after_creation`: once an `AssetId` is registered with
   `AssetPolicyFlags`, no valid or invalid state transition sequence can flip its policy flags
   or `maxSupply`.
6. `crypto_suite_domain_separation`: distinct `(CryptoSuiteId, DomainTag)` pairs produce
   disjoint canonical preimages (full injectivity + anti-downgrade soundness).

Aligned with `vernam-primitives/src/crypto_suite.rs` and
`vernam-primitives/src/multi_asset_turnstile.rs`.
-/

namespace VernamKernel.SovereignModular

open VernamKernel
open VernamKernel.CommitGate

-- ============================================================================
-- 1. Multi-Asset Ledger & Immutable Asset Policy Flags
-- ============================================================================

abbrev AssetId := Nat
abbrev AccountId := Nat
abbrev SubnetId := Nat
abbrev Nullifier := Nat

/-- Immutable creation-time policy flags matching `vernam-primitives/src/multi_asset_turnstile.rs`. -/
structure AssetPolicyFlags where
  fixedCap : Bool
  mintable : Bool
  burnEnabled : Bool
  allowlistOnly : Bool
  pausable : Bool
  deriving Repr, DecidableEq

/-- Bitmask encoding matching Rust `AssetPolicyFlags` (`FIXED_CAP=1 .. PAUSABLE=16`). -/
def AssetPolicyFlags.toBitmask (f : AssetPolicyFlags) : Nat :=
  (if f.fixedCap then 1 else 0) +
  (if f.mintable then 2 else 0) +
  (if f.burnEnabled then 4 else 0) +
  (if f.allowlistOnly then 8 else 0) +
  (if f.pausable then 16 else 0)

/-- Sum of all account balances in an associative balance list. -/
def sumBal : List (AccountId × Nat) → Nat
  | [] => 0
  | (_, v) :: rest => v + sumBal rest

/-- Credit `amt` to `acct` in an associative balance list. -/
def addBal : List (AccountId × Nat) → AccountId → Nat → List (AccountId × Nat)
  | [], acct, amt => [(acct, amt)]
  | (k, v) :: rest, acct, amt =>
    if k = acct then (k, v + amt) :: rest
    else (k, v) :: addBal rest acct amt

/-- Checked debit of `amt` from `acct` in an associative balance list. -/
def subBal : List (AccountId × Nat) → AccountId → Nat → Option (List (AccountId × Nat))
  | [], _, _ => none
  | (k, v) :: rest, acct, amt =>
    if k = acct then
      if amt ≤ v then some ((k, v - amt) :: rest) else none
    else
      match subBal rest acct amt with
      | none => none
      | some rest' => some ((k, v) :: rest')

private theorem sumBal_addBal (m : List (AccountId × Nat)) (acct amt : Nat) :
    sumBal (addBal m acct amt) = sumBal m + amt := by
  induction m with
  | nil =>
    simp [addBal, sumBal]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold addBal
    by_cases hk : k = acct
    · simp only [hk, ↓reduceIte, sumBal]
      omega
    · simp only [hk, ↓reduceIte, sumBal, ih]
      omega

private theorem sumBal_subBal (m m' : List (AccountId × Nat)) (acct amt : Nat)
    (h : subBal m acct amt = some m') :
    sumBal m' + amt = sumBal m := by
  induction m generalizing m' with
  | nil =>
    simp [subBal] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold subBal at h
    by_cases hk : k = acct
    · simp only [hk, ↓reduceIte] at h
      by_cases hle : amt ≤ v
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [sumBal]
        omega
      · simp only [hle, ↓reduceIte, reduceCtorEq] at h
    · simp only [hk, ↓reduceIte] at h
      cases htl : subBal tl acct amt with
      | none =>
        simp [htl] at h
      | some tl' =>
        simp only [htl, Option.some.injEq] at h
        subst h
        have hrec := ih tl' htl
        simp only [sumBal]
        omega

/-- Per-asset state with immutable creation-time `flags` and `maxSupply`. -/
structure AssetState where
  flags : AssetPolicyFlags
  maxSupply : Nat
  balances : List (AccountId × Nat)
  minted : Nat
  burned : Nat
  deriving Repr, DecidableEq

/-- Exact per-asset supply conservation and fixed-cap invariant. -/
def AssetState.Conserved (st : AssetState) : Prop :=
  sumBal st.balances + st.burned = st.minted ∧
  (st.flags.fixedCap = true → st.minted ≤ st.maxSupply)

/-- Multi-asset L1 ledger mapping `AssetId` to optional registered [`AssetState`]. -/
structure MultiAssetLedger where
  assets : AssetId → Option AssetState

/-- Update a single `AssetId` slot in a [`MultiAssetLedger`], leaving all `b ≠ a` unchanged. -/
def MultiAssetLedger.setAsset (L : MultiAssetLedger) (a : AssetId) (st : AssetState) :
    MultiAssetLedger :=
  { assets := fun b => if b = a then some st else L.assets b }

/-- Global ledger conservation invariant across all registered assets. -/
def MultiAssetLedger.Valid (L : MultiAssetLedger) : Prop :=
  ∀ a st, L.assets a = some st → st.Conserved

/-- All valid state transitions on a [`MultiAssetLedger`]. -/
inductive MultiAssetAction where
  | register (a : AssetId) (flags : AssetPolicyFlags) (maxSupply : Nat)
  | mint (a : AssetId) (dst : AccountId) (amt : Nat)
  | burn (a : AssetId) (src : AccountId) (amt : Nat)
  | transfer (a : AssetId) (src dst : AccountId) (amt : Nat)
  deriving Repr, DecidableEq

def MultiAssetAction.targetAsset : MultiAssetAction → AssetId
  | .register a _ _ => a
  | .mint a _ _ => a
  | .burn a _ _ => a
  | .transfer a _ _ _ => a

/-- Single deterministic state transition on [`MultiAssetLedger`]. -/
def stepMultiAsset (L : MultiAssetLedger) (act : MultiAssetAction) : Option MultiAssetLedger :=
  match act with
  | .register a flags maxSupply =>
    match L.assets a with
    | some _ => none
    | none =>
      let st0 : AssetState :=
        { flags := flags, maxSupply := maxSupply, balances := [], minted := 0, burned := 0 }
      some (L.setAsset a st0)
  | .mint a dst amt =>
    if amt = 0 then none
    else
      match L.assets a with
      | none => none
      | some st =>
        if st.flags.mintable = false then none
        else if st.flags.fixedCap = true ∧ st.minted + amt > st.maxSupply then none
        else
          let st' : AssetState :=
            { st with balances := addBal st.balances dst amt, minted := st.minted + amt }
          some (L.setAsset a st')
  | .burn a src amt =>
    if amt = 0 then none
    else
      match L.assets a with
      | none => none
      | some st =>
        if st.flags.burnEnabled = false then none
        else
          match subBal st.balances src amt with
          | none => none
          | some bals' =>
            let st' : AssetState :=
              { st with balances := bals', burned := st.burned + amt }
            some (L.setAsset a st')
  | .transfer a src dst amt =>
    if amt = 0 then none
    else
      match L.assets a with
      | none => none
      | some st =>
        match subBal st.balances src amt with
        | none => none
        | some mid =>
          let st' : AssetState :=
            { st with balances := addBal mid dst amt }
          some (L.setAsset a st')

/-- Apply a potentially invalid multi-asset action (rejected actions leave state unchanged). -/
def applyMultiAssetStep (L : MultiAssetLedger) (act : MultiAssetAction) : MultiAssetLedger :=
  (stepMultiAsset L act).getD L

/-- Execute an arbitrary trace of valid or invalid multi-asset actions. -/
def runMultiAssetTrace (L : MultiAssetLedger) : List MultiAssetAction → MultiAssetLedger
  | [] => L
  | act :: rest => runMultiAssetTrace (applyMultiAssetStep L act) rest

/-- **Theorem 1 (`multi_asset_conservation`):**
    Any valid `register`, `mint`, `burn`, or `transfer` on `AssetId(a)` preserves
    `sumBal balances + burned == minted` (and `fixedCap` supply bounds) across the entire
    ledger and NEVER alters total supply, burned count, policy, or any balance of any
    `AssetId(b != a)`. -/
theorem multi_asset_conservation
    (L L' : MultiAssetLedger) (act : MultiAssetAction)
    (hvalid : L.Valid)
    (hstep : stepMultiAsset L act = some L') :
    L'.Valid ∧ (∀ b, b ≠ act.targetAsset → L'.assets b = L.assets b) := by
  cases act with
  | register a flags maxSupply =>
    unfold stepMultiAsset at hstep
    cases ha : L.assets a with
    | some _ => simp [ha] at hstep
    | none =>
      simp only [ha, Option.some.injEq] at hstep
      subst hstep
      refine ⟨?_, ?_⟩
      · intro b st hb
        unfold MultiAssetLedger.setAsset at hb
        dsimp only at hb
        by_cases hba : b = a
        · simp only [hba, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          exact ⟨by simp [sumBal], fun _ => Nat.zero_le _⟩
        · simp only [hba, ↓reduceIte] at hb
          exact hvalid b st hb
      · intro b hne
        unfold MultiAssetLedger.setAsset MultiAssetAction.targetAsset at *
        simp [hne]
  | mint a dst amt =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · cases ha : L.assets a with
      | none => simp [ha] at hstep
      | some st =>
        rw [ha] at hstep
        dsimp only at hstep
        split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · rename_i hcap
            injection hstep with hEq
            subst hEq
            have hcons := hvalid a st ha
            refine ⟨?_, ?_⟩
            · intro b stb hb
              unfold MultiAssetLedger.setAsset at hb
              dsimp only at hb
              by_cases hba : b = a
              · simp only [hba, ↓reduceIte, Option.some.injEq] at hb
                subst hb
                unfold AssetState.Conserved
                dsimp only
                refine ⟨?_, ?_⟩
                · have hsum := sumBal_addBal st.balances dst amt
                  have h1 := hcons.1
                  omega
                · intro hfc
                  have hnotgt : ¬(st.minted + amt > st.maxSupply) :=
                    fun hgt => hcap ⟨hfc, hgt⟩
                  omega
              · simp only [hba, ↓reduceIte] at hb
                exact hvalid b stb hb
            · intro b hne
              unfold MultiAssetLedger.setAsset MultiAssetAction.targetAsset at *
              simp [hne]
  | burn a src amt =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · cases ha : L.assets a with
      | none => simp [ha] at hstep
      | some st =>
        rw [ha] at hstep
        dsimp only at hstep
        split at hstep
        · cases hstep
        · cases hsub : subBal st.balances src amt with
          | none => simp [hsub] at hstep
          | some bals' =>
            rw [hsub] at hstep
            dsimp only at hstep
            injection hstep with hEq
            subst hEq
            have hcons := hvalid a st ha
            have hsum := sumBal_subBal st.balances bals' src amt hsub
            refine ⟨?_, ?_⟩
            · intro b stb hb
              unfold MultiAssetLedger.setAsset at hb
              dsimp only at hb
              by_cases hba : b = a
              · simp only [hba, ↓reduceIte, Option.some.injEq] at hb
                subst hb
                unfold AssetState.Conserved
                dsimp only
                refine ⟨?_, hcons.2⟩
                have h1 := hcons.1
                omega
              · simp only [hba, ↓reduceIte] at hb
                exact hvalid b stb hb
            · intro b hne
              unfold MultiAssetLedger.setAsset MultiAssetAction.targetAsset at *
              simp [hne]
  | transfer a src dst amt =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · cases ha : L.assets a with
      | none => simp [ha] at hstep
      | some st =>
        rw [ha] at hstep
        dsimp only at hstep
        cases hsub : subBal st.balances src amt with
        | none => simp [hsub] at hstep
        | some mid =>
          rw [hsub] at hstep
          dsimp only at hstep
          injection hstep with hEq
          subst hEq
          have hcons := hvalid a st ha
          have hsum_sub := sumBal_subBal st.balances mid src amt hsub
          have hsum_add := sumBal_addBal mid dst amt
          refine ⟨?_, ?_⟩
          · intro b stb hb
            unfold MultiAssetLedger.setAsset at hb
            dsimp only at hb
            by_cases hba : b = a
            · simp only [hba, ↓reduceIte, Option.some.injEq] at hb
              subst hb
              unfold AssetState.Conserved
              dsimp only
              refine ⟨?_, hcons.2⟩
              have h1 := hcons.1
              omega
            · simp only [hba, ↓reduceIte] at hb
              exact hvalid b stb hb
          · intro b hne
            unfold MultiAssetLedger.setAsset MultiAssetAction.targetAsset at *
            simp [hne]

private theorem stepMultiAsset_preserves_policy
    (L L' : MultiAssetLedger) (act : MultiAssetAction) (a : AssetId) (st : AssetState)
    (hreg : L.assets a = some st)
    (hstep : stepMultiAsset L act = some L') :
    ∃ st', L'.assets a = some st' ∧ st'.flags = st.flags ∧ st'.maxSupply = st.maxSupply := by
  cases act with
  | register a' flags maxSupply =>
    unfold stepMultiAsset at hstep
    cases ha' : L.assets a' with
    | some _ => simp [ha'] at hstep
    | none =>
      simp only [ha', Option.some.injEq] at hstep
      subst hstep
      have hne : a ≠ a' := by
        intro heq
        subst heq
        rw [hreg] at ha'
        cases ha'
      refine ⟨st, ?_, rfl, rfl⟩
      unfold MultiAssetLedger.setAsset
      simp [hne, hreg]
  | mint a' dst amt =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · cases ha' : L.assets a' with
      | none => simp [ha'] at hstep
      | some st0 =>
        rw [ha'] at hstep
        dsimp only at hstep
        split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · injection hstep with hEq
            subst hEq
            by_cases heq : a = a'
            · subst heq
              rw [hreg] at ha'
              injection ha' with hst
              subst hst
              exact ⟨{ st with balances := addBal st.balances dst amt, minted := st.minted + amt },
                by unfold MultiAssetLedger.setAsset; simp, rfl, rfl⟩
            · exact ⟨st, by unfold MultiAssetLedger.setAsset; simp [heq, hreg], rfl, rfl⟩
  | burn a' src amt =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · cases ha' : L.assets a' with
      | none => simp [ha'] at hstep
      | some st0 =>
        rw [ha'] at hstep
        dsimp only at hstep
        split at hstep
        · cases hstep
        · cases hsub : subBal st0.balances src amt with
          | none => simp [hsub] at hstep
          | some bals' =>
            rw [hsub] at hstep
            dsimp only at hstep
            injection hstep with hEq
            subst hEq
            by_cases heq : a = a'
            · subst heq
              rw [hreg] at ha'
              injection ha' with hst
              subst hst
              exact ⟨{ st with balances := bals', burned := st.burned + amt },
                by unfold MultiAssetLedger.setAsset; simp, rfl, rfl⟩
            · exact ⟨st, by unfold MultiAssetLedger.setAsset; simp [heq, hreg], rfl, rfl⟩
  | transfer a' src dst amt =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · cases ha' : L.assets a' with
      | none => simp [ha'] at hstep
      | some st0 =>
        rw [ha'] at hstep
        dsimp only at hstep
        cases hsub : subBal st0.balances src amt with
        | none => simp [hsub] at hstep
        | some mid =>
          rw [hsub] at hstep
          dsimp only at hstep
          injection hstep with hEq
          subst hEq
          by_cases heq : a = a'
          · subst heq
            rw [hreg] at ha'
            injection ha' with hst
            subst hst
            exact ⟨{ st with balances := addBal mid dst amt },
              by unfold MultiAssetLedger.setAsset; simp, rfl, rfl⟩
          · exact ⟨st, by unfold MultiAssetLedger.setAsset; simp [heq, hreg], rfl, rfl⟩

/-- **Theorem 5 (`asset_policy_immutable_after_creation`):**
    Once an `AssetId` is registered with `AssetPolicyFlags` and `maxSupply`, NO sequence
    of valid or invalid state transitions (including re-registration attempts, mints, burns,
    or transfers) can ever flip its policy flags or `maxSupply`. -/
theorem asset_policy_immutable_after_creation
    (L : MultiAssetLedger) (acts : List MultiAssetAction)
    (a : AssetId) (st : AssetState)
    (hreg : L.assets a = some st) :
    ∃ st',
      (runMultiAssetTrace L acts).assets a = some st' ∧
      st'.flags = st.flags ∧
      st'.maxSupply = st.maxSupply := by
  induction acts generalizing L st with
  | nil =>
    exact ⟨st, hreg, rfl, rfl⟩
  | cons act rest ih =>
    unfold runMultiAssetTrace applyMultiAssetStep
    cases hstep : stepMultiAsset L act with
    | none =>
      exact ih L st hreg
    | some L1 =>
      rcases stepMultiAsset_preserves_policy L L1 act a st hreg hstep with ⟨st1, hreg1, hfl1, hms1⟩
      rcases ih L1 st1 hreg1 with ⟨st', hreg', hfl', hms'⟩
      exact ⟨st', hreg', hfl'.trans hfl1, hms'.trans hms1⟩

-- ============================================================================
-- 2. Per-(SubnetId, AssetId) Supply Turnstile, T_maturity & Isolated Freeze
-- ============================================================================

/-- Pending exit claim waiting for its `T_maturity` challenge window. -/
structure PendingExit where
  nullifier : Nullifier
  amount : Nat
  initiatedSecs : Nat
  maturitySecs : Nat
  deriving Repr, DecidableEq

/-- Sum of reserved amounts across all pending exit claims. -/
def sumPending : List PendingExit → Nat
  | [] => 0
  | p :: rest => p.amount + sumPending rest

/-- Check whether `nf` appears in `pendingExits`. -/
def hasPendingNullifier : List PendingExit → Nullifier → Bool
  | [], _ => false
  | p :: rest, nf => (p.nullifier == nf) || hasPendingNullifier rest nf

/-- Remove the first [`PendingExit`] matching `nf`, returning `(entry, remaining)`. -/
def removePending : List PendingExit → Nullifier → Option (PendingExit × List PendingExit)
  | [], _ => none
  | p :: rest, nf =>
    if p.nullifier = nf then some (p, rest)
    else
      match removePending rest nf with
      | none => none
      | some (found, rest') => some (found, p :: rest')

private theorem sumPending_removePending
    (ps rest : List PendingExit) (nf : Nullifier) (p : PendingExit)
    (h : removePending ps nf = some (p, rest)) :
    sumPending rest + p.amount = sumPending ps := by
  induction ps generalizing rest with
  | nil =>
    simp [removePending] at h
  | cons hd tl ih =>
    unfold removePending at h
    by_cases hmatch : hd.nullifier = nf
    · simp only [hmatch, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [sumPending]
      omega
    · simp only [hmatch, ↓reduceIte] at h
      cases hrem : removePending tl nf with
      | none => simp [hrem] at h
      | some pair =>
        rcases pair with ⟨found, tl'⟩
        simp only [hrem, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hrec := ih tl' hrem
        simp only [sumPending]
        omega

/-- Per-`(SubnetId, AssetId)` L1 containment turnstile matching `SubnetAssetTurnstile` in Rust. -/
structure SubnetAssetTurnstile where
  subnetId : SubnetId
  assetId : AssetId
  escrowedBalance : Nat
  grossDeposited : Nat
  grossWithdrawn : Nat
  cumRefunded : Nat
  maturitySecs : Nat
  frozen : Bool
  pendingExits : List PendingExit
  spentNullifiers : List Nullifier
  deriving Repr, DecidableEq

/-- Hard L1 containment invariant on a single `(SubnetId, AssetId)` turnstile. -/
def SubnetAssetTurnstile.Valid (t : SubnetAssetTurnstile) : Prop :=
  t.grossWithdrawn ≤ t.grossDeposited ∧
  t.escrowedBalance = t.grossDeposited - t.grossWithdrawn ∧
  sumPending t.pendingExits ≤ t.escrowedBalance ∧
  t.cumRefunded ≤ t.grossWithdrawn

/-- Lock `amt` into L1 escrow for this `(SubnetId, AssetId)` turnstile. -/
def SubnetAssetTurnstile.deposit (t : SubnetAssetTurnstile) (amt : Nat) :
    Option SubnetAssetTurnstile :=
  if t.frozen = true ∨ amt = 0 then none
  else
    some
      { t with
        grossDeposited := t.grossDeposited + amt
        escrowedBalance := t.escrowedBalance + amt }

/-- Initiate a [`PendingExit`] subject to escrow reservation and nullifier deduplication. -/
def SubnetAssetTurnstile.initiateExit (t : SubnetAssetTurnstile)
    (nf : Nullifier) (amt initiatedSecs : Nat) : Option SubnetAssetTurnstile :=
  if t.frozen = true ∨ amt = 0 then none
  else if t.spentNullifiers.contains nf = true ∨ hasPendingNullifier t.pendingExits nf = true then none
  else if sumPending t.pendingExits + amt > t.escrowedBalance then none
  else
    let p : PendingExit :=
      { nullifier := nf, amount := amt, initiatedSecs := initiatedSecs, maturitySecs := t.maturitySecs }
    some { t with pendingExits := p :: t.pendingExits }

/-- Finalize a queued [`PendingExit`] only if `nowSecs >= p.initiatedSecs + p.maturitySecs`
    and containment (`grossWithdrawn + p.amount <= grossDeposited`) holds. -/
def SubnetAssetTurnstile.finalizeExit (t : SubnetAssetTurnstile)
    (nf : Nullifier) (nowSecs : Nat) : Option SubnetAssetTurnstile :=
  if t.frozen = true then none
  else if t.spentNullifiers.contains nf = true then none
  else
    match removePending t.pendingExits nf with
    | none => none
    | some (p, rest) =>
      if nowSecs < p.initiatedSecs + p.maturitySecs then none
      else if t.grossWithdrawn + p.amount > t.grossDeposited then none
      else if p.amount > t.escrowedBalance then none
      else
        some
          { t with
            escrowedBalance := t.escrowedBalance - p.amount
            grossWithdrawn := t.grossWithdrawn + p.amount
            pendingExits := rest
            spentNullifiers := nf :: t.spentNullifiers }

/-- Execute a monotonic refund from unreserved escrow, counting against `grossWithdrawn`. -/
def SubnetAssetTurnstile.recordRefund (t : SubnetAssetTurnstile)
    (nf : Nullifier) (amt : Nat) : Option SubnetAssetTurnstile :=
  if t.frozen = true ∨ amt = 0 then none
  else if t.spentNullifiers.contains nf = true ∨ hasPendingNullifier t.pendingExits nf = true then none
  else if sumPending t.pendingExits + amt > t.escrowedBalance then none
  else if t.grossWithdrawn + amt > t.grossDeposited then none
  else
    some
      { t with
        escrowedBalance := t.escrowedBalance - amt
        grossWithdrawn := t.grossWithdrawn + amt
        cumRefunded := t.cumRefunded + amt
        spentNullifiers := nf :: t.spentNullifiers }

/-- Cancel a disputed [`PendingExit`] during its challenge window. -/
def SubnetAssetTurnstile.cancelPendingExit (t : SubnetAssetTurnstile)
    (nf : Nullifier) (burnNullifier : Bool) : Option SubnetAssetTurnstile :=
  match removePending t.pendingExits nf with
  | none => none
  | some (_, rest) =>
    if burnNullifier = true ∧ t.spentNullifiers.contains nf = true then none
    else
      some
        { t with
          pendingExits := rest
          spentNullifiers := if burnNullifier then nf :: t.spentNullifiers else t.spentNullifiers }

/-- Isolate and freeze ONLY this turnstile. -/
def SubnetAssetTurnstile.freeze (t : SubnetAssetTurnstile) : SubnetAssetTurnstile :=
  { t with frozen := true }

/-- Complete L1 + modular custom subnets bridge state. -/
structure ModularBridgeState where
  l1FreezeState : SafetyFreezeState
  turnstiles : SubnetId → AssetId → SubnetAssetTurnstile

/-- Global containment invariant across every `(SubnetId, AssetId)` turnstile. -/
def ModularBridgeState.Valid (st : ModularBridgeState) : Prop :=
  ∀ s a, (st.turnstiles s a).Valid

/-- Update a single `(s, a)` turnstile without touching `l1FreezeState` or any other `(s', a')`. -/
def ModularBridgeState.setTurnstile (st : ModularBridgeState)
    (s : SubnetId) (a : AssetId) (t : SubnetAssetTurnstile) : ModularBridgeState :=
  { st with
    turnstiles := fun s' a' => if s' = s ∧ a' = a then t else st.turnstiles s' a' }

/-- Freeze ONLY custom subnet `targetSubnet`, leaving `l1FreezeState` and all `s' ≠ targetSubnet` untouched. -/
def freezeCustomSubnet (st : ModularBridgeState) (targetSubnet : SubnetId) : ModularBridgeState :=
  { st with
    turnstiles := fun s' a' =>
      if s' = targetSubnet then (st.turnstiles s' a').freeze else st.turnstiles s' a' }

/-- All turnstile and subnet-freeze actions in the modular L1/subnet bridge. -/
inductive SubnetTurnstileAction where
  | deposit (s : SubnetId) (a : AssetId) (amt : Nat)
  | initiateExit (s : SubnetId) (a : AssetId) (nf : Nullifier) (amt initiatedSecs : Nat)
  | finalizeExit (s : SubnetId) (a : AssetId) (nf : Nullifier) (nowSecs : Nat)
  | recordRefund (s : SubnetId) (a : AssetId) (nf : Nullifier) (amt : Nat)
  | cancelPendingExit (s : SubnetId) (a : AssetId) (nf : Nullifier) (burnNullifier : Bool)
  | freezeSubnet (s : SubnetId)
  deriving Repr, DecidableEq

/-- Predicate identifying exit, refund, cancel, or freeze attempts targeting `targetSubnet`. -/
def isSubnetExitOrFreezeAction (targetSubnet : SubnetId) : SubnetTurnstileAction → Prop
  | .deposit _ _ _ => False
  | .initiateExit s _ _ _ _ => s = targetSubnet
  | .finalizeExit s _ _ _ => s = targetSubnet
  | .recordRefund s _ _ _ => s = targetSubnet
  | .cancelPendingExit s _ _ _ => s = targetSubnet
  | .freezeSubnet s => s = targetSubnet

/-- Single deterministic bridge step on [`ModularBridgeState`]. -/
def stepModularBridge (st : ModularBridgeState) (act : SubnetTurnstileAction) :
    Option ModularBridgeState :=
  match act with
  | .deposit s a amt =>
    match (st.turnstiles s a).deposit amt with
    | none => none
    | some t' => some (st.setTurnstile s a t')
  | .initiateExit s a nf amt initiatedSecs =>
    match (st.turnstiles s a).initiateExit nf amt initiatedSecs with
    | none => none
    | some t' => some (st.setTurnstile s a t')
  | .finalizeExit s a nf nowSecs =>
    match (st.turnstiles s a).finalizeExit nf nowSecs with
    | none => none
    | some t' => some (st.setTurnstile s a t')
  | .recordRefund s a nf amt =>
    match (st.turnstiles s a).recordRefund nf amt with
    | none => none
    | some t' => some (st.setTurnstile s a t')
  | .cancelPendingExit s a nf burnNullifier =>
    match (st.turnstiles s a).cancelPendingExit nf burnNullifier with
    | none => none
    | some t' => some (st.setTurnstile s a t')
  | .freezeSubnet s =>
    some (freezeCustomSubnet st s)

/-- Apply a valid or invalid action (invalid attempts are rejected and leave state unchanged). -/
def applyModularBridgeStep (st : ModularBridgeState) (act : SubnetTurnstileAction) :
    ModularBridgeState :=
  (stepModularBridge st act).getD st

/-- Execute an arbitrary sequence of valid or invalid bridge actions. -/
def runModularBridgeTrace (st : ModularBridgeState) :
    List SubnetTurnstileAction → ModularBridgeState
  | [] => st
  | act :: rest => runModularBridgeTrace (applyModularBridgeStep st act) rest

private theorem turnstile_initiateExit_preserves_valid
    (t t' : SubnetAssetTurnstile) (nf : Nullifier) (amt initiatedSecs : Nat)
    (hv : t.Valid) (h : t.initiateExit nf amt initiatedSecs = some t') :
    t'.Valid ∧ t'.grossDeposited = t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded := by
  unfold SubnetAssetTurnstile.initiateExit at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · injection h with hEq
        subst hEq
        rcases hv with ⟨hwd, hesc, hpend, href⟩
        unfold SubnetAssetTurnstile.Valid
        dsimp only
        refine ⟨⟨hwd, hesc, ?_, href⟩, rfl, Nat.le_refl _⟩
        simp only [sumPending]
        omega

private theorem turnstile_finalizeExit_preserves_valid
    (t t' : SubnetAssetTurnstile) (nf : Nullifier) (nowSecs : Nat)
    (hv : t.Valid) (h : t.finalizeExit nf nowSecs = some t') :
    t'.Valid ∧ t'.grossDeposited = t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded := by
  unfold SubnetAssetTurnstile.finalizeExit at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hrem : removePending t.pendingExits nf with
      | none => simp [hrem] at h
      | some pair =>
        rcases pair with ⟨p, rest⟩
        rw [hrem] at h
        dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · injection h with hEq
              subst hEq
              have hsum := sumPending_removePending t.pendingExits rest nf p hrem
              rcases hv with ⟨hwd, hesc, hpend, href⟩
              unfold SubnetAssetTurnstile.Valid
              dsimp only
              refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, Nat.le_refl _⟩ <;> omega

private theorem turnstile_recordRefund_preserves_valid
    (t t' : SubnetAssetTurnstile) (nf : Nullifier) (amt : Nat)
    (hv : t.Valid) (h : t.recordRefund nf amt = some t') :
    t'.Valid ∧ t'.grossDeposited = t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded := by
  unfold SubnetAssetTurnstile.recordRefund at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with hEq
          subst hEq
          rcases hv with ⟨hwd, hesc, hpend, href⟩
          unfold SubnetAssetTurnstile.Valid
          dsimp only
          refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, ?_⟩ <;> omega

private theorem turnstile_cancelPendingExit_preserves_valid
    (t t' : SubnetAssetTurnstile) (nf : Nullifier) (burnNullifier : Bool)
    (hv : t.Valid) (h : t.cancelPendingExit nf burnNullifier = some t') :
    t'.Valid ∧ t'.grossDeposited = t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded := by
  unfold SubnetAssetTurnstile.cancelPendingExit at h
  cases hrem : removePending t.pendingExits nf with
  | none => simp [hrem] at h
  | some pair =>
    rcases pair with ⟨p, rest⟩
    rw [hrem] at h
    dsimp only at h
    split at h
    · cases h
    · injection h with hEq
      subst hEq
      have hsum := sumPending_removePending t.pendingExits rest nf p hrem
      rcases hv with ⟨hwd, hesc, hpend, href⟩
      unfold SubnetAssetTurnstile.Valid
      dsimp only
      refine ⟨⟨hwd, hesc, ?_, href⟩, rfl, Nat.le_refl _⟩
      omega

private theorem turnstile_freeze_preserves_valid (t : SubnetAssetTurnstile) (hv : t.Valid) :
    t.freeze.Valid ∧ t.freeze.grossDeposited = t.grossDeposited ∧ t.cumRefunded ≤ t.freeze.cumRefunded := by
  exact ⟨hv, rfl, Nat.le_refl _⟩

private theorem setTurnstile_exit_isolation
    (st : ModularBridgeState) (s : SubnetId) (a : AssetId) (t' : SubnetAssetTurnstile)
    (hvalid : st.Valid)
    (hv' : t'.Valid)
    (hdep' : t'.grossDeposited = (st.turnstiles s a).grossDeposited)
    (href' : (st.turnstiles s a).cumRefunded ≤ t'.cumRefunded) :
    let st' := st.setTurnstile s a t'
    st'.Valid ∧
    (∀ a', (st'.turnstiles s a').grossDeposited = (st.turnstiles s a').grossDeposited) ∧
    (∀ a', (st.turnstiles s a').cumRefunded ≤ (st'.turnstiles s a').cumRefunded) ∧
    (∀ s' a', s' ≠ s → st'.turnstiles s' a' = st.turnstiles s' a') ∧
    st'.l1FreezeState = st.l1FreezeState := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro s' a'
    unfold ModularBridgeState.setTurnstile
    dsimp only
    split
    · exact hv'
    · exact hvalid s' a'
  · intro a'
    unfold ModularBridgeState.setTurnstile
    dsimp only
    by_cases ha : a' = a
    · subst ha; simp [hdep']
    · simp [ha]
  · intro a'
    unfold ModularBridgeState.setTurnstile
    dsimp only
    by_cases ha : a' = a
    · subst ha; simp [href']
    · simp [ha]
  · intro s' a' hne
    unfold ModularBridgeState.setTurnstile
    simp [hne]

private theorem applyModularBridgeStep_exit_isolation
    (st : ModularBridgeState) (targetSubnet : SubnetId) (act : SubnetTurnstileAction)
    (hvalid : st.Valid)
    (hact : isSubnetExitOrFreezeAction targetSubnet act) :
    let st' := applyModularBridgeStep st act
    st'.Valid ∧
    (∀ a, (st'.turnstiles targetSubnet a).grossDeposited = (st.turnstiles targetSubnet a).grossDeposited) ∧
    (∀ a, (st.turnstiles targetSubnet a).cumRefunded ≤ (st'.turnstiles targetSubnet a).cumRefunded) ∧
    (∀ s' a, s' ≠ targetSubnet → st'.turnstiles s' a = st.turnstiles s' a) ∧
    st'.l1FreezeState = st.l1FreezeState := by
  dsimp only
  cases act with
  | deposit s a amt =>
    exact False.elim hact
  | initiateExit s a nf amt initiatedSecs =>
    dsimp only [isSubnetExitOrFreezeAction] at hact
    subst hact
    cases hstep : (st.turnstiles s a).initiateExit nf amt initiatedSecs with
    | none =>
      have happ : applyModularBridgeStep st (.initiateExit s a nf amt initiatedSecs) = st := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      exact ⟨hvalid, fun _ => rfl, fun _ => Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | some t' =>
      have happ : applyModularBridgeStep st (.initiateExit s a nf amt initiatedSecs) = st.setTurnstile s a t' := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      rcases turnstile_initiateExit_preserves_valid _ _ _ _ _ (hvalid s a) hstep with ⟨hv', hdep', href'⟩
      exact setTurnstile_exit_isolation st s a t' hvalid hv' hdep' href'
  | finalizeExit s a nf nowSecs =>
    dsimp only [isSubnetExitOrFreezeAction] at hact
    subst hact
    cases hstep : (st.turnstiles s a).finalizeExit nf nowSecs with
    | none =>
      have happ : applyModularBridgeStep st (.finalizeExit s a nf nowSecs) = st := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      exact ⟨hvalid, fun _ => rfl, fun _ => Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | some t' =>
      have happ : applyModularBridgeStep st (.finalizeExit s a nf nowSecs) = st.setTurnstile s a t' := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      rcases turnstile_finalizeExit_preserves_valid _ _ _ _ (hvalid s a) hstep with ⟨hv', hdep', href'⟩
      exact setTurnstile_exit_isolation st s a t' hvalid hv' hdep' href'
  | recordRefund s a nf amt =>
    dsimp only [isSubnetExitOrFreezeAction] at hact
    subst hact
    cases hstep : (st.turnstiles s a).recordRefund nf amt with
    | none =>
      have happ : applyModularBridgeStep st (.recordRefund s a nf amt) = st := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      exact ⟨hvalid, fun _ => rfl, fun _ => Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | some t' =>
      have happ : applyModularBridgeStep st (.recordRefund s a nf amt) = st.setTurnstile s a t' := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      rcases turnstile_recordRefund_preserves_valid _ _ _ _ (hvalid s a) hstep with ⟨hv', hdep', href'⟩
      exact setTurnstile_exit_isolation st s a t' hvalid hv' hdep' href'
  | cancelPendingExit s a nf burnNullifier =>
    dsimp only [isSubnetExitOrFreezeAction] at hact
    subst hact
    cases hstep : (st.turnstiles s a).cancelPendingExit nf burnNullifier with
    | none =>
      have happ : applyModularBridgeStep st (.cancelPendingExit s a nf burnNullifier) = st := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      exact ⟨hvalid, fun _ => rfl, fun _ => Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | some t' =>
      have happ : applyModularBridgeStep st (.cancelPendingExit s a nf burnNullifier) = st.setTurnstile s a t' := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      rcases turnstile_cancelPendingExit_preserves_valid _ _ _ _ (hvalid s a) hstep with ⟨hv', hdep', href'⟩
      exact setTurnstile_exit_isolation st s a t' hvalid hv' hdep' href'
  | freezeSubnet s =>
    dsimp only [isSubnetExitOrFreezeAction] at hact
    subst hact
    have happ : applyModularBridgeStep st (.freezeSubnet s) = freezeCustomSubnet st s := by
      simp [applyModularBridgeStep, stepModularBridge]
    rw [happ]
    unfold freezeCustomSubnet
    refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · intro s' a'
      dsimp only
      by_cases hs : s' = s
      · simp only [hs, ↓reduceIte]
        exact (turnstile_freeze_preserves_valid _ (hvalid s a')).1
      · simp only [hs, ↓reduceIte]
        exact hvalid s' a'
    · intro a'
      simp [SubnetAssetTurnstile.freeze]
    · intro a'
      simp [SubnetAssetTurnstile.freeze]
    · intro s' a' hne
      simp [hne]

/-- **Theorem 2 (`subnet_turnstile_isolation`):**
    No sequence of valid or invalid exit/refund/cancel/freeze attempts on `subnetId = s`
    can EVER withdraw more than `gross_deposited(s, a)`, break escrow containment,
    decrease `cum_refunded`, mutate any `subnetId != s`, or alter `l1FreezeState`. -/
theorem subnet_turnstile_isolation
    (st : ModularBridgeState) (s : SubnetId) (acts : List SubnetTurnstileAction)
    (hvalid : st.Valid)
    (hacts : ∀ act ∈ acts, isSubnetExitOrFreezeAction s act) :
    let st' := runModularBridgeTrace st acts
    st'.Valid ∧
    (∀ a, (st'.turnstiles s a).grossWithdrawn ≤ (st.turnstiles s a).grossDeposited) ∧
    (∀ a, (st.turnstiles s a).cumRefunded ≤ (st'.turnstiles s a).cumRefunded) ∧
    (∀ s' a, s' ≠ s → st'.turnstiles s' a = st.turnstiles s' a) ∧
    st'.l1FreezeState = st.l1FreezeState := by
  induction acts generalizing st with
  | nil =>
    refine ⟨hvalid, ?_, fun _ => Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    intro a
    exact (hvalid s a).1
  | cons act rest ih =>
    have hact_hd : isSubnetExitOrFreezeAction s act := hacts act (List.Mem.head rest)
    have hact_tl : ∀ x ∈ rest, isSubnetExitOrFreezeAction s x :=
      fun x hx => hacts x (List.Mem.tail act hx)
    have h1 := applyModularBridgeStep_exit_isolation st s act hvalid hact_hd
    dsimp only at h1
    rcases h1 with ⟨hv1, hdep1, href1, hother1, hl1⟩
    have hrec := ih (applyModularBridgeStep st act) hv1 hact_tl
    dsimp only at hrec
    rcases hrec with ⟨hv2, hwd2, href2, hother2, hl2⟩
    refine ⟨hv2, ?_, ?_, ?_, hl2.trans hl1⟩
    · intro a
      have hwd := hwd2 a
      rw [hdep1 a] at hwd
      exact hwd
    · intro a
      exact Nat.le_trans (href1 a) (href2 a)
    · intro s' a hne
      exact (hother2 s' a hne).trans (hother1 s' a hne)

/-- **Theorem 3 (`subnet_freeze_isolated_from_l1`):**
    Freezing a misbehaving custom subnet leaves `L1.l1FreezeState == .active` and every
    other subnet active and completely untouched. -/
theorem subnet_freeze_isolated_from_l1
    (st : ModularBridgeState) (targetSubnet : SubnetId)
    (hl1 : st.l1FreezeState = .active)
    (hothers : ∀ s' a, s' ≠ targetSubnet → (st.turnstiles s' a).frozen = false) :
    let st' := freezeCustomSubnet st targetSubnet
    st'.l1FreezeState = .active ∧
    (∀ a, (st'.turnstiles targetSubnet a).frozen = true) ∧
    (∀ s' a, s' ≠ targetSubnet →
      (st'.turnstiles s' a).frozen = false ∧ st'.turnstiles s' a = st.turnstiles s' a) := by
  unfold freezeCustomSubnet
  dsimp only
  refine ⟨hl1, ?_, ?_⟩
  · intro a
    simp [SubnetAssetTurnstile.freeze]
  · intro s' a hne
    simp [hne, hothers s' a hne]

/-- **Theorem 4 (`maturity_window_blocks_premature_exit`):**
    Any exit claim with `nowSecs < p.initiatedSecs + p.maturitySecs` is unconditionally
    rejected (`none`) both at the per-turnstile layer and at the modular L1 bridge layer. -/
theorem maturity_window_blocks_premature_exit
    (st : ModularBridgeState) (s : SubnetId) (a : AssetId)
    (nf : Nullifier) (p : PendingExit) (rest : List PendingExit) (nowSecs : Nat)
    (hpend : removePending (st.turnstiles s a).pendingExits nf = some (p, rest))
    (hpremature : nowSecs < p.initiatedSecs + p.maturitySecs) :
    (st.turnstiles s a).finalizeExit nf nowSecs = none ∧
    stepModularBridge st (.finalizeExit s a nf nowSecs) = none := by
  have hfin : (st.turnstiles s a).finalizeExit nf nowSecs = none := by
    unfold SubnetAssetTurnstile.finalizeExit
    split
    · rfl
    · split
      · rfl
      · simp [hpend, hpremature]
  refine ⟨hfin, ?_⟩
  unfold stepModularBridge
  simp [hfin]

-- ============================================================================
-- 3. Crypto-Agile Suite Registry & Strictly Disjoint Domain Preimage Framing
-- ============================================================================

/-- Versioned cryptographic suites matching `vernam-primitives/src/crypto_suite.rs`. -/
inductive CryptoSuiteId where
  | wotsSha3_256
  | hybridWotsUss
  deriving Repr, DecidableEq

def CryptoSuiteId.toNat : CryptoSuiteId → Nat
  | .wotsSha3_256 => 1
  | .hybridWotsUss => 2

def CryptoSuiteId.securityRank : CryptoSuiteId → Nat
  | .wotsSha3_256 => 1
  | .hybridWotsUss => 2

/-- Anti-downgrade check matching `CryptoSuiteId::validate_no_downgrade` in Rust. -/
def validateNoDowngrade (minRequired presented : CryptoSuiteId) : Option CryptoSuiteId :=
  if presented.securityRank < minRequired.securityRank then none else some presented

/-- Fixed 16-byte framing magic `b"VRNM-SUITE-V6-01"`. -/
def SUITE_FRAMING_MAGIC : List Nat :=
  [86, 82, 78, 77, 45, 83, 85, 73, 84, 69, 45, 86, 54, 45, 48, 49]

/-- Canonical little-endian 2-byte (`u16`) encoding. -/
def encodeU16LE (n : Nat) : List Nat :=
  [n % 256, (n / 256) % 256]

/-- Canonical little-endian 8-byte (`u64`) encoding. -/
def encodeU64LE (n : Nat) : List Nat :=
  [ n % 256
  , (n / 256) % 256
  , (n / 65536) % 256
  , (n / 16777216) % 256
  , (n / 4294967296) % 256
  , (n / 1099511627776) % 256
  , (n / 281474976710656) % 256
  , (n / 72057594037927936) % 256 ]

/-- Exact canonical sponge preimage hashed by `suite_domain_digest`:
    `magic(16) ++ version_le(2) ++ suite_id_le(2) ++ domain_tag_le(8) ++ payload_len_le(8) ++ payload`. -/
def suiteDomainPreimage (version : Nat) (suite : CryptoSuiteId) (domainTag : Nat)
    (payload : List Nat) : List Nat :=
  SUITE_FRAMING_MAGIC ++
  encodeU16LE version ++
  encodeU16LE suite.toNat ++
  encodeU64LE domainTag ++
  encodeU64LE payload.length ++
  payload

private theorem encodeU16LE_injective (a b : Nat) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    (heq : encodeU16LE a = encodeU16LE b) : a = b := by
  unfold encodeU16LE at heq
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨h0, h1⟩
  omega

private theorem encodeU64LE_injective (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : encodeU64LE a = encodeU64LE b) : a = b := by
  unfold encodeU64LE at heq
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  omega

private theorem cryptoSuiteId_toNat_injective (s1 s2 : CryptoSuiteId)
    (h : s1.toNat = s2.toNat) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp [CryptoSuiteId.toNat] at h ⊢

private theorem suiteDomainPreimage_injective
    (v1 v2 : Nat) (hv1 : v1 < 2 ^ 16) (hv2 : v2 < 2 ^ 16)
    (s1 s2 : CryptoSuiteId)
    (d1 d2 : Nat) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (p1 p2 : List Nat)
    (heq : suiteDomainPreimage v1 s1 d1 p1 = suiteDomainPreimage v2 s2 d2 p2) :
    v1 = v2 ∧ s1 = s2 ∧ d1 = d2 ∧ p1 = p2 := by
  unfold suiteDomainPreimage at heq
  simp only [List.append_assoc] at heq
  have h1 := List.append_cancel_left heq
  have hv_len : (encodeU16LE v1).length = (encodeU16LE v2).length := rfl
  have ⟨hv_eq, h2⟩ := List.append_inj h1 hv_len
  have hs_len : (encodeU16LE s1.toNat).length = (encodeU16LE s2.toNat).length := rfl
  have ⟨hs_eq, h3⟩ := List.append_inj h2 hs_len
  have hd_len : (encodeU64LE d1).length = (encodeU64LE d2).length := rfl
  have ⟨hd_eq, h4⟩ := List.append_inj h3 hd_len
  have hpl_len : (encodeU64LE p1.length).length = (encodeU64LE p2.length).length := rfl
  have ⟨_, hp_eq⟩ := List.append_inj h4 hpl_len
  have hv : v1 = v2 := encodeU16LE_injective v1 v2 hv1 hv2 hv_eq
  have hs_nat : s1.toNat = s2.toNat := by
    apply encodeU16LE_injective s1.toNat s2.toNat
    · cases s1 <;> decide
    · cases s2 <;> decide
    · exact hs_eq
  have hs : s1 = s2 := cryptoSuiteId_toNat_injective s1 s2 hs_nat
  have hd : d1 = d2 := encodeU64LE_injective d1 d2 hd1 hd2 hd_eq
  exact ⟨hv, hs, hd, hp_eq⟩

/-- **Theorem 6 (`crypto_suite_domain_separation`):**
    Distinct `(CryptoSuiteId, DomainTag)` pairs unconditionally produce disjoint canonical
    preimages regardless of protocol version or arbitrary payload bytes; preimage encoding
    is globally injective across `(version, suite, domainTag, payload)`; and anti-downgrade
    validation strictly enforces `minSuite.securityRank <= outSuite.securityRank`. -/
theorem crypto_suite_domain_separation
    (v1 v2 : Nat) (hv1 : v1 < 2 ^ 16) (hv2 : v2 < 2 ^ 16)
    (s1 s2 : CryptoSuiteId)
    (d1 d2 : Nat) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (p1 p2 : List Nat) :
    ((s1, d1) ≠ (s2, d2) →
      suiteDomainPreimage v1 s1 d1 p1 ≠ suiteDomainPreimage v2 s2 d2 p2) ∧
    (suiteDomainPreimage v1 s1 d1 p1 = suiteDomainPreimage v2 s2 d2 p2 →
      v1 = v2 ∧ s1 = s2 ∧ d1 = d2 ∧ p1 = p2) ∧
    (∀ minSuite presented outSuite,
      validateNoDowngrade minSuite presented = some outSuite →
      minSuite.securityRank ≤ outSuite.securityRank ∧ outSuite = presented) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne heq
    rcases suiteDomainPreimage_injective v1 v2 hv1 hv2 s1 s2 d1 d2 hd1 hd2 p1 p2 heq with
      ⟨_, hs, hd, _⟩
    exact hne (by subst hs; subst hd; rfl)
  · exact suiteDomainPreimage_injective v1 v2 hv1 hv2 s1 s2 d1 d2 hd1 hd2 p1 p2
  · intro minSuite presented outSuite hval
    unfold validateNoDowngrade at hval
    by_cases hlt : presented.securityRank < minSuite.securityRank
    · simp [hlt] at hval
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hval
      subst hval
      exact ⟨Nat.le_of_not_lt hlt, rfl⟩

end VernamKernel.SovereignModular
