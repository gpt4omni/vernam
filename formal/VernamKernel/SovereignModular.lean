import VernamKernel.Constants
import VernamKernel.CommitGate

/-!
# VernamKernel.SovereignModular

Machine-checked formalization of Vernam v6.0 / v6.1 Ring-0/Ring-1 modular primitives:
1. `multi_asset_conservation`: multi-asset ledger conservation (`sum_balances + burned == minted`)
   and strict cross-asset isolation across `register` (with `initialSupply`), `setPaused`,
   `setAllowlist`, `mint`, `burn`, and `transfer`.
2. `asset_policy_immutable_after_creation` & `asset_policy_flags_enforced` (`F-04`):
   policy flags and `maxSupply` are immutable after creation; `FIXED_CAP` initial supply,
   `PAUSABLE`, and `ALLOWLIST_ONLY` are actively enforced on every transition.
3. `subnet_turnstile_isolation`: per-`(SubnetId, AssetId)` gross `Delta_out` supply turnstile
   containment (`gross_withdrawn <= gross_deposited`, `escrowed == gross_deposited - gross_withdrawn`),
   bounded nullifier capacity (`spent + pending <= maxNullifiers`), monotonic `cum_refunded`,
   and strict cross-subnet / L1 isolation under arbitrary valid or invalid action traces.
4. `nullifier_watermark_pruning_prevents_lockout` (`F-02`, `LOW-A01`): watermark-based nullifier
   pruning past `retentionSecs` restores bounded-table capacity while rejecting stale
   re-initiations, strict replay-mode mutual exclusion blocks cross-path namespace mixing even
   under `DrainOnly` or table saturation, and `recordRefundSequenced` drains safely via the
   monotonic `OtsWindow` sequence bitmap for non-`hashNullifier` turnstiles.
5. `subnet_freeze_isolated_from_l1` & `frozen_subnet_drain_only_recovery_conserved` (`F-05`):
   freezing a misbehaving custom subnet transitions ONLY that subnet into `TurnstileStatus.drainOnly`,
   leaving `L1.l1FreezeState == .active` and every other subnet untouched, permanently blocking new
   deposits/exits while permitting conserved escape-hatch refunds up to `escrowedBalance`.
6. `maturity_window_blocks_premature_exit`: any exit claim with `now < initiated + T_maturity`
   is unconditionally rejected (`none`).
7. `crypto_suite_domain_separation` & `crypto_suite_cross_mode_domain_separation` (`F-01`):
   explicit 1-byte `ModeTag` (`0x01` bare vs `0x02` context-bound) guarantees unconditional
   cross-mode preimage disjointness and full injectivity for both `suiteDomainPreimage` and
   `suiteContextPreimage`, plus anti-downgrade soundness.

Aligned with `vernam-primitives/src/crypto_suite.rs` and
`vernam-primitives/src/multi_asset_turnstile.rs`.
-/

namespace VernamKernel.SovereignModular

open VernamKernel
open VernamKernel.CommitGate

-- ============================================================================
-- 1. Multi-Asset Ledger & Enforced Immutable Asset Policy Flags (`F-04`)
-- ============================================================================

abbrev AssetId := Nat
abbrev AccountId := Nat
abbrev SubnetId := Nat

/-- Timestamp-bound teleport nullifier matching Rust `TeleportNullifier::derive_timestamped`
    (`SLICE-A-01`). Binds `issuedSecs` directly to the nullifier so watermark eviction can
    NEVER permit cross-prune replay with a forged newer timestamp. -/
structure TeleportNullifier where
  payloadId : Nat
  issuedSecs : Nat
  deriving Repr, DecidableEq

abbrev Nullifier := TeleportNullifier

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

/-- Per-asset state with immutable creation-time `flags` and `maxSupply`, active pause state,
    and per-asset allowlist (`F-04`). -/
structure AssetState where
  flags : AssetPolicyFlags
  maxSupply : Nat
  paused : Bool
  allowlist : List AccountId
  balances : List (AccountId × Nat)
  minted : Nat
  burned : Nat
  deriving Repr, DecidableEq

/-- Exact per-asset supply conservation, cap bound, and policy-flag coherence. -/
def AssetState.Conserved (st : AssetState) : Prop :=
  sumBal st.balances + st.burned = st.minted ∧
  (st.flags.fixedCap = true → st.minted ≤ st.maxSupply) ∧
  (st.paused = true → st.flags.pausable = true) ∧
  (st.allowlist ≠ [] → st.flags.allowlistOnly = true)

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

/-- All valid state transitions on a [`MultiAssetLedger`] (`F-04`). -/
inductive MultiAssetAction where
  | register (a : AssetId) (flags : AssetPolicyFlags) (maxSupply initialSupply : Nat) (genesisHolder : AccountId)
  | setPaused (a : AssetId) (paused : Bool)
  | setAllowlist (a : AssetId) (acct : AccountId) (allowed : Bool)
  | mint (a : AssetId) (dst : AccountId) (amt : Nat)
  | burn (a : AssetId) (src : AccountId) (amt : Nat)
  | transfer (a : AssetId) (src dst : AccountId) (amt : Nat)
  deriving Repr, DecidableEq

def MultiAssetAction.targetAsset : MultiAssetAction → AssetId
  | .register a _ _ _ _ => a
  | .setPaused a _ => a
  | .setAllowlist a _ _ => a
  | .mint a _ _ => a
  | .burn a _ _ => a
  | .transfer a _ _ _ => a

/-- Single deterministic state transition on [`MultiAssetLedger`] enforcing `FIXED_CAP` initial
    supply, `PAUSABLE`, and `ALLOWLIST_ONLY` (`F-04`). -/
def stepMultiAsset (L : MultiAssetLedger) (act : MultiAssetAction) : Option MultiAssetLedger :=
  match act with
  | .register a flags maxSupply initialSupply genesisHolder =>
    match L.assets a with
    | some _ => none
    | none =>
      if flags.fixedCap = true ∧ initialSupply > maxSupply then none
      else
        let initBals := if initialSupply = 0 then [] else [(genesisHolder, initialSupply)]
        let st0 : AssetState :=
          { flags := flags
            maxSupply := maxSupply
            paused := false
            allowlist := []
            balances := initBals
            minted := initialSupply
            burned := 0 }
        some (L.setAsset a st0)
  | .setPaused a paused =>
    match L.assets a with
    | none => none
    | some st =>
      if st.flags.pausable = false then none
      else some (L.setAsset a { st with paused := paused })
  | .setAllowlist a acct allowed =>
    match L.assets a with
    | none => none
    | some st =>
      if st.flags.allowlistOnly = false then none
      else
        let al' :=
          if allowed then
            if st.allowlist.contains acct then st.allowlist else acct :: st.allowlist
          else
            st.allowlist.filter (fun x => x != acct)
        some (L.setAsset a { st with allowlist := al' })
  | .mint a dst amt =>
    if amt = 0 then none
    else
      match L.assets a with
      | none => none
      | some st =>
        if st.paused = true then none
        else if st.flags.mintable = false then none
        else if st.flags.allowlistOnly = true ∧ st.allowlist.contains dst = false then none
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
        if st.paused = true then none
        else if st.flags.burnEnabled = false then none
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
        if st.paused = true then none
        else if st.flags.allowlistOnly = true ∧
            (st.allowlist.contains src = false ∨ st.allowlist.contains dst = false) then none
        else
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
    Any valid `register`, `setPaused`, `setAllowlist`, `mint`, `burn`, or `transfer` on
    `AssetId(a)` preserves `sumBal balances + burned == minted`, `fixedCap`, and policy
    coherence across the entire ledger and NEVER alters any `AssetId(b != a)`. -/
theorem multi_asset_conservation
    (L L' : MultiAssetLedger) (act : MultiAssetAction)
    (hvalid : L.Valid)
    (hstep : stepMultiAsset L act = some L') :
    L'.Valid ∧ (∀ b, b ≠ act.targetAsset → L'.assets b = L.assets b) := by
  cases act with
  | register a flags maxSupply initialSupply genesisHolder =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    cases ha : L.assets a with
    | some _ => simp [ha] at hstep
    | none =>
      rw [ha] at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · rename_i hcap
        injection hstep with hEq
        subst hEq
        refine ⟨?_, ?_⟩
        · intro b st hb
          unfold MultiAssetLedger.setAsset at hb
          dsimp only at hb
          by_cases hba : b = a
          · simp only [hba, ↓reduceIte, Option.some.injEq] at hb
            subst hb
            unfold AssetState.Conserved
            dsimp only
            refine ⟨?_, ?_, ?_, ?_⟩
            · by_cases hzero : initialSupply = 0
              · simp [hzero, sumBal]
              · simp [hzero, sumBal]
            · intro hfc
              have hnotgt : ¬(initialSupply > maxSupply) := fun hgt => hcap ⟨hfc, hgt⟩
              omega
            · intro h; cases h
            · intro h; exact False.elim (h rfl)
          · simp only [hba, ↓reduceIte] at hb
            exact hvalid b st hb
        · intro b hne
          unfold MultiAssetLedger.setAsset MultiAssetAction.targetAsset at *
          simp [hne]
  | setPaused a paused =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    cases ha : L.assets a with
    | none => simp [ha] at hstep
    | some st =>
      rw [ha] at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · rename_i hpausable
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
            refine ⟨hcons.1, hcons.2.1, ?_, hcons.2.2.2⟩
            intro _
            cases hpf : st.flags.pausable with
            | true => rfl
            | false => exact False.elim (hpausable hpf)
          · simp only [hba, ↓reduceIte] at hb
            exact hvalid b stb hb
        · intro b hne
          unfold MultiAssetLedger.setAsset MultiAssetAction.targetAsset at *
          simp [hne]
  | setAllowlist a acct allowed =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    cases ha : L.assets a with
    | none => simp [ha] at hstep
    | some st =>
      rw [ha] at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · rename_i hal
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
            refine ⟨hcons.1, hcons.2.1, hcons.2.2.1, ?_⟩
            intro _
            cases hflag : st.flags.allowlistOnly with
            | true => rfl
            | false => exact False.elim (hal hflag)
          · simp only [hba, ↓reduceIte] at hb
            exact hvalid b stb hb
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
          · split at hstep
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
                    refine ⟨?_, ?_, hcons.2.2.1, hcons.2.2.2⟩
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
        · split at hstep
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
                  refine ⟨?_, hcons.2.1, hcons.2.2.1, hcons.2.2.2⟩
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
        split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hsub : subBal st.balances src amt with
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
                  refine ⟨?_, hcons.2.1, hcons.2.2.1, hcons.2.2.2⟩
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
  | register a' flags maxSupply initialSupply genesisHolder =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    cases ha' : L.assets a' with
    | some _ => simp [ha'] at hstep
    | none =>
      rw [ha'] at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · injection hstep with hEq
        subst hEq
        have hne : a ≠ a' := by
          intro heq
          subst heq
          rw [hreg] at ha'
          cases ha'
        refine ⟨st, ?_, rfl, rfl⟩
        unfold MultiAssetLedger.setAsset
        simp [hne, hreg]
  | setPaused a' paused =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    cases ha' : L.assets a' with
    | none => simp [ha'] at hstep
    | some st0 =>
      rw [ha'] at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · injection hstep with hEq
        subst hEq
        by_cases heq : a = a'
        · subst heq
          rw [hreg] at ha'
          injection ha' with hst
          subst hst
          exact ⟨{ st with paused := paused }, by unfold MultiAssetLedger.setAsset; simp, rfl, rfl⟩
        · exact ⟨st, by unfold MultiAssetLedger.setAsset; simp [heq, hreg], rfl, rfl⟩
  | setAllowlist a' acct allowed =>
    unfold stepMultiAsset at hstep
    dsimp only at hstep
    cases ha' : L.assets a' with
    | none => simp [ha'] at hstep
    | some st0 =>
      rw [ha'] at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · injection hstep with hEq
        subst hEq
        by_cases heq : a = a'
        · subst heq
          rw [hreg] at ha'
          injection ha' with hst
          subst hst
          exact ⟨{ st with allowlist := if allowed then if st.allowlist.contains acct then st.allowlist else acct :: st.allowlist else st.allowlist.filter (fun x => x != acct) },
            by unfold MultiAssetLedger.setAsset; simp, rfl, rfl⟩
        · exact ⟨st, by unfold MultiAssetLedger.setAsset; simp [heq, hreg], rfl, rfl⟩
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
          · split at hstep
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
        · split at hstep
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
        split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hsub : subBal st0.balances src amt with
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
    of valid or invalid state transitions can ever flip its policy flags or `maxSupply`. -/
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

/-- **Theorem 7 (`asset_policy_flags_enforced`, `F-04`):**
    1. A paused asset unconditionally rejects `mint`, `burn`, and `transfer`.
    2. A non-pausable asset unconditionally rejects `setPaused`.
    3. An `allowlistOnly` asset unconditionally rejects `transfer` whenever either `src` or `dst`
       is absent from `allowlist`.
    4. Registering a non-mintable `fixedCap` asset with `0 < initialSupply ≤ maxSupply` creates
       exact circulating supply `initialSupply` and rejects any subsequent `mint`. -/
theorem asset_policy_flags_enforced
    (L : MultiAssetLedger) (a : AssetId) (st : AssetState)
    (hreg : L.assets a = some st) :
    (st.paused = true →
      ∀ src dst amt,
        stepMultiAsset L (.mint a dst amt) = none ∧
        stepMultiAsset L (.burn a src amt) = none ∧
        stepMultiAsset L (.transfer a src dst amt) = none) ∧
    (st.flags.pausable = false →
      ∀ p, stepMultiAsset L (.setPaused a p) = none) ∧
    (st.flags.allowlistOnly = true →
      ∀ src dst amt,
        (st.allowlist.contains src = false ∨ st.allowlist.contains dst = false) →
        stepMultiAsset L (.transfer a src dst amt) = none) ∧
    (∀ (L0 : MultiAssetLedger) (flags : AssetPolicyFlags) (maxSup initSup holder dst amt : Nat),
      L0.assets a = none →
      flags.fixedCap = true →
      flags.mintable = false →
      0 < initSup →
      initSup ≤ maxSup →
      ∃ L1 st1,
        stepMultiAsset L0 (.register a flags maxSup initSup holder) = some L1 ∧
        L1.assets a = some st1 ∧
        sumBal st1.balances = initSup ∧
        stepMultiAsset L1 (.mint a dst amt) = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpaused src dst amt
    refine ⟨?_, ?_, ?_⟩
    · unfold stepMultiAsset
      by_cases h0 : amt = 0
      · simp [h0]
      · simp [h0, hreg, hpaused]
    · unfold stepMultiAsset
      by_cases h0 : amt = 0
      · simp [h0]
      · simp [h0, hreg, hpaused]
    · unfold stepMultiAsset
      by_cases h0 : amt = 0
      · simp [h0]
      · simp [h0, hreg, hpaused]
  · intro hnp p
    unfold stepMultiAsset
    simp [hreg, hnp]
  · intro hal src dst amt hmiss
    unfold stepMultiAsset
    by_cases h0 : amt = 0
    · simp [h0]
    · by_cases hp : st.paused = true
      · simp [h0, hreg, hp]
      · rcases hmiss with hsrc | hdst
        · simp [h0, hreg, hp, hal]
          intro hs _
          simp at hsrc
          exact False.elim (hsrc hs)
        · simp [h0, hreg, hp, hal]
          intro _ hd
          simp at hdst
          exact False.elim (hdst hd)
  · intro L0 flags maxSup initSup holder dst amt hnone hfc hnm hpos hle
    have hnotgt : ¬(initSup > maxSup) := by omega
    have hne0 : initSup ≠ 0 := by omega
    let st1 : AssetState :=
      { flags := flags, maxSupply := maxSup, paused := false, allowlist := [],
        balances := [(holder, initSup)], minted := initSup, burned := 0 }
    let L1 := L0.setAsset a st1
    refine ⟨L1, st1, ?_, ?_, ?_, ?_⟩
    · unfold stepMultiAsset
      simp [hnone, hfc, hnotgt, hne0, L1, st1]
    · simp [L1, MultiAssetLedger.setAsset]
    · simp [st1, sumBal]
    · unfold stepMultiAsset
      by_cases h0 : amt = 0
      · simp [h0]
      · have hlookup : L1.assets a = some st1 := by simp [L1, MultiAssetLedger.setAsset]
        simp [h0, hlookup, st1, hnm]

-- ============================================================================
-- 2. Per-(SubnetId, AssetId) Supply Turnstile, Watermark Pruning & DrainOnly (`F-02`, `F-05`)
-- ============================================================================

/-- Lifecycle status matching Rust `TurnstileStatus` (`F-05`). -/
inductive TurnstileStatus where
  | active
  | drainOnly
  deriving Repr, DecidableEq

/-- Active anti-replay regime locked on a turnstile (`SLICE-A-01`), matching Rust
    `TurnstileReplayMode`. Prevents cross-path double-spending between hash-nullifier
    and monotonic-sequence exit paths. -/
inductive TurnstileReplayMode where
  | unset
  | hashNullifier
  | sequenced
  deriving Repr, DecidableEq

/-- Timestamped spent nullifier record supporting monotonic watermark pruning (`F-02`). -/
structure SpentNullifierEntry where
  nullifier : Nullifier
  recordedSecs : Nat
  deriving Repr, DecidableEq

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

/-- Check whether `nf` appears in `spentNullifiers`. -/
def hasSpentNullifier : List SpentNullifierEntry → Nullifier → Bool
  | [], _ => false
  | e :: rest, nf => (e.nullifier == nf) || hasSpentNullifier rest nf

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

private theorem length_removePending
    (ps rest : List PendingExit) (nf : Nullifier) (p : PendingExit)
    (h : removePending ps nf = some (p, rest)) :
    rest.length + 1 = ps.length := by
  induction ps generalizing rest with
  | nil =>
    simp [removePending] at h
  | cons hd tl ih =>
    unfold removePending at h
    by_cases hmatch : hd.nullifier = nf
    · simp only [hmatch, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [hmatch, ↓reduceIte] at h
      cases hrem : removePending tl nf with
      | none => simp [hrem] at h
      | some pair =>
        rcases pair with ⟨found, tl'⟩
        simp only [hrem, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hrec := ih tl' hrem
        simp [List.length]
        omega

private theorem length_filter_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter]
    cases p hd <;> simp <;> omega

private theorem removePending_mem_and_eq
    (ps rest : List PendingExit) (nf : Nullifier) (p : PendingExit)
    (h : removePending ps nf = some (p, rest)) :
    p ∈ ps ∧ p.nullifier = nf ∧ ∀ q ∈ rest, q ∈ ps := by
  induction ps generalizing rest with
  | nil => simp [removePending] at h
  | cons hd tl ih =>
    unfold removePending at h
    by_cases hmatch : hd.nullifier = nf
    · simp only [hmatch, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self .., hmatch, fun q hq => List.mem_cons_of_mem _ hq⟩
    · simp only [hmatch, ↓reduceIte] at h
      cases hrem : removePending tl nf with
      | none => simp [hrem] at h
      | some pair =>
        rcases pair with ⟨found, tl'⟩
        simp only [hrem, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases ih tl' hrem with ⟨hmem, heq, hsub⟩
        refine ⟨List.mem_cons_of_mem _ hmem, heq, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub q hq')

private theorem hasSpentNullifier_of_mem
    (xs : List SpentNullifierEntry) (e : SpentNullifierEntry) (hmem : e ∈ xs) :
    hasSpentNullifier xs e.nullifier = true := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold hasSpentNullifier
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · simp [ih htl]

/-- Per-`(SubnetId, AssetId)` L1 containment turnstile matching `SubnetAssetTurnstile` in Rust
    with explicit bounded nullifier capacity (`maxNullifiers`), watermark retention pruning
    (`retentionSecs`, `minAcceptedSecs`), unified anti-replay regime (`replayMode`), monotonic
    sliding sequence bitmap (`exitSeqWindow`), and `DrainOnly` freeze recovery (`F-02`, `F-05`,
    `SLICE-A-01`). -/
structure SubnetAssetTurnstile where
  subnetId : SubnetId
  assetId : AssetId
  escrowedBalance : Nat
  grossDeposited : Nat
  grossWithdrawn : Nat
  cumRefunded : Nat
  maturitySecs : Nat
  retentionSecs : Nat
  minAcceptedSecs : Nat
  maxNullifiers : Nat
  status : TurnstileStatus
  replayMode : TurnstileReplayMode := .unset
  pendingExits : List PendingExit
  spentNullifiers : List SpentNullifierEntry
  exitSeqWindow : OtsWindow
  deriving Repr, DecidableEq

/-- Backwards-compatible helper matching Rust `SubnetAssetTurnstile::is_frozen()`. -/
def SubnetAssetTurnstile.frozen (t : SubnetAssetTurnstile) : Bool :=
  t.status == .drainOnly

/-- Hard L1 containment, bounded nullifier capacity, timestamp-bound retention watermark,
    pending timestamp binding, and sequence-window invariants (`F-02`, `F-05`, `SLICE-A-01`). -/
def SubnetAssetTurnstile.Valid (t : SubnetAssetTurnstile) : Prop :=
  t.grossWithdrawn ≤ t.grossDeposited ∧
  t.escrowedBalance = t.grossDeposited - t.grossWithdrawn ∧
  sumPending t.pendingExits ≤ t.escrowedBalance ∧
  t.cumRefunded ≤ t.grossWithdrawn ∧
  t.spentNullifiers.length + t.pendingExits.length ≤ t.maxNullifiers ∧
  (∃ spent, t.exitSeqWindow.Tracks spent) ∧
  (∀ e ∈ t.spentNullifiers,
    t.minAcceptedSecs ≤ e.recordedSecs ∧ e.nullifier.issuedSecs ≤ e.recordedSecs) ∧
  (∀ p ∈ t.pendingExits, p.nullifier.issuedSecs = p.initiatedSecs) ∧
  t.maturitySecs < t.retentionSecs

/-- Monotonically advance `minAcceptedSecs` to `nowSecs - retentionSecs` and prune all expired
    spent nullifiers strictly older than `minAcceptedSecs` (`F-02`, `SLICE-A-01`). -/
def SubnetAssetTurnstile.pruneExpiredNullifiers (t : SubnetAssetTurnstile) (nowSecs : Nat) :
    SubnetAssetTurnstile :=
  let cutoff := nowSecs - t.retentionSecs
  if cutoff ≤ t.minAcceptedSecs then t
  else
    { t with
      minAcceptedSecs := cutoff
      spentNullifiers := t.spentNullifiers.filter (fun e => decide (cutoff ≤ e.recordedSecs)) }

private theorem turnstile_prune_preserves_valid (t : SubnetAssetTurnstile) (nowSecs : Nat)
    (hv : t.Valid) :
    let t' := t.pruneExpiredNullifiers nowSecs
    t'.Valid ∧
    t'.grossDeposited = t.grossDeposited ∧
    t.cumRefunded ≤ t'.cumRefunded ∧
    t.minAcceptedSecs ≤ t'.minAcceptedSecs ∧
    t'.spentNullifiers.length ≤ t.spentNullifiers.length := by
  unfold SubnetAssetTurnstile.pruneExpiredNullifiers
  dsimp only
  split
  · exact ⟨hv, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · rename_i hnotle
    rcases hv with ⟨hwd, hesc, hpend, href, hcap, hwin, hwm, hpbind, hret⟩
    have hflen := length_filter_le (fun e : SpentNullifierEntry => decide (nowSecs - t.retentionSecs ≤ e.recordedSecs)) t.spentNullifiers
    refine ⟨⟨hwd, hesc, hpend, href, ?_, hwin, ?_, hpbind, hret⟩, rfl, Nat.le_refl _, ?_, hflen⟩
    · dsimp only; omega
    · intro e he
      have hf := List.mem_filter.mp he
      exact ⟨of_decide_eq_true hf.2, (hwm e hf.1).2⟩
    · dsimp only; omega

/-- Lock `amt` into L1 escrow for this `(SubnetId, AssetId)` turnstile.
    Rejects when frozen (`DrainOnly`) OR when bounded nullifier slots are saturated (`F-02`). -/
def SubnetAssetTurnstile.deposit (t : SubnetAssetTurnstile) (amt : Nat) :
    Option SubnetAssetTurnstile :=
  if t.status = .drainOnly ∨ amt = 0 then none
  else if t.spentNullifiers.length + t.pendingExits.length ≥ t.maxNullifiers then none
  else
    some
      { t with
        grossDeposited := t.grossDeposited + amt
        escrowedBalance := t.escrowedBalance + amt }

/-- Initiate a [`PendingExit`] subject to timestamp-bound nullifier authentication, replay-mode
    exclusivity, watermark floor, retention pruning, reserved nullifier slot budget, escrow
    reservation, and nullifier deduplication (`F-02`, `SLICE-A-01`). -/
def SubnetAssetTurnstile.initiateExit (t : SubnetAssetTurnstile)
    (nf : Nullifier) (amt initiatedSecs : Nat) : Option SubnetAssetTurnstile :=
  if t.status = .drainOnly ∨ t.replayMode = .sequenced ∨ amt = 0 ∨
      nf.issuedSecs ≠ initiatedSecs ∨ initiatedSecs < t.minAcceptedSecs then none
  else
    let t1 := t.pruneExpiredNullifiers initiatedSecs
    if hasSpentNullifier t1.spentNullifiers nf = true ∨ hasPendingNullifier t1.pendingExits nf = true then none
    else if t1.spentNullifiers.length + t1.pendingExits.length ≥ t1.maxNullifiers then none
    else if sumPending t1.pendingExits + amt > t1.escrowedBalance then none
    else
      let p : PendingExit :=
        { nullifier := nf, amount := amt, initiatedSecs := initiatedSecs, maturitySecs := t1.maturitySecs }
      some { t1 with replayMode := .hashNullifier, pendingExits := p :: t1.pendingExits }

/-- Finalize a queued [`PendingExit`] only if active, compatible replay mode, non-stale `nowSecs`,
    mature (`nowSecs >= initiatedSecs + maturitySecs`), and containment holds (`F-02`, `SLICE-A-01`).
    Never clamps `recordedSecs` down to the 1-second eviction floor `minAcceptedSecs`. -/
def SubnetAssetTurnstile.finalizeExit (t : SubnetAssetTurnstile)
    (nf : Nullifier) (nowSecs : Nat) : Option SubnetAssetTurnstile :=
  if t.status = .drainOnly ∨ t.replayMode = .sequenced ∨ nowSecs < t.minAcceptedSecs then none
  else
    let t1 := t.pruneExpiredNullifiers nowSecs
    if hasSpentNullifier t1.spentNullifiers nf = true then none
    else
      match removePending t1.pendingExits nf with
      | none => none
      | some (p, rest) =>
        if nowSecs < p.initiatedSecs + p.maturitySecs then none
        else if t1.grossWithdrawn + p.amount > t1.grossDeposited then none
        else if p.amount > t1.escrowedBalance then none
        else if t1.spentNullifiers.length + rest.length + 1 > t1.maxNullifiers then none
        else
          let recSecs := if p.initiatedSecs < t1.minAcceptedSecs then nowSecs else p.initiatedSecs
          some
            { t1 with
              escrowedBalance := t1.escrowedBalance - p.amount
              grossWithdrawn := t1.grossWithdrawn + p.amount
              pendingExits := rest
              spentNullifiers := { nullifier := nf, recordedSecs := recSecs } :: t1.spentNullifiers }

/-- Execute a mature sequenced exit authenticated by the monotonic sliding sequence bitmap
    (`exitSeqWindow`). Mutually exclusive with `hashNullifier` mode and strictly enforces
    `initiatedSecs >= minAcceptedSecs` (`SLICE-A-01`). -/
def SubnetAssetTurnstile.finalizeExitSequenced (t : SubnetAssetTurnstile)
    (exitSeq amt initiatedSecs nowSecs : Nat) : Option SubnetAssetTurnstile :=
  if t.status = .drainOnly ∨ t.replayMode = .hashNullifier ∨ amt = 0 ∨
      initiatedSecs < t.minAcceptedSecs ∨ nowSecs < t.minAcceptedSecs ∨
      nowSecs < initiatedSecs + t.maturitySecs then none
  else
    match t.exitSeqWindow.consumeLeaf exitSeq with
    | none => none
    | some win' =>
      if sumPending t.pendingExits + amt > t.escrowedBalance then none
      else if t.grossWithdrawn + amt > t.grossDeposited then none
      else
        some
          { t with
            replayMode := .sequenced
            escrowedBalance := t.escrowedBalance - amt
            grossWithdrawn := t.grossWithdrawn + amt
            exitSeqWindow := win' }

/-- Execute a monotonic L1-verified refund from unreserved escrow with explicit timestamp-bound
    nullifier authentication (`nf.issuedSecs = refundSecs`, `refundSecs >= minAcceptedSecs`).
    Never stores `recordedSecs := t.minAcceptedSecs` blindly (`SLICE-A-01`).
    Permitted in BOTH `.active` AND `.drainOnly` states (`F-05`). -/
def SubnetAssetTurnstile.recordRefund (t : SubnetAssetTurnstile)
    (nf : Nullifier) (amt refundSecs : Nat) : Option SubnetAssetTurnstile :=
  if t.replayMode = .sequenced ∨ amt = 0 ∨ nf.issuedSecs ≠ refundSecs ∨
      refundSecs < t.minAcceptedSecs then none
  else if hasSpentNullifier t.spentNullifiers nf = true ∨ hasPendingNullifier t.pendingExits nf = true then none
  else if t.spentNullifiers.length + t.pendingExits.length ≥ t.maxNullifiers then none
  else if sumPending t.pendingExits + amt > t.escrowedBalance then none
  else if t.grossWithdrawn + amt > t.grossDeposited then none
  else
    some
      { t with
        replayMode := .hashNullifier
        escrowedBalance := t.escrowedBalance - amt
        grossWithdrawn := t.grossWithdrawn + amt
        cumRefunded := t.cumRefunded + amt
        spentNullifiers := { nullifier := nf, recordedSecs := refundSecs } :: t.spentNullifiers }

/-- Execute a monotonic L1-verified escape-hatch refund authenticated via the unbounded
    64-bit sliding sequence bitmap (`exitSeqWindow`). Enforces strict replay-mode mutual
    exclusion (`LOW-A01`): unconditionally rejected in `hashNullifier` mode (including under
    `.drainOnly` or saturated table) and unconditionally latches `replayMode := .sequenced`
    (including from `.unset` in `.drainOnly` mode) (`F-02`, `F-05`, `SLICE-A-01`, `LOW-A01`). -/
def SubnetAssetTurnstile.recordRefundSequenced (t : SubnetAssetTurnstile)
    (exitSeq amt : Nat) : Option SubnetAssetTurnstile :=
  if t.replayMode = .hashNullifier ∨ amt = 0 then none
  else
    match t.exitSeqWindow.consumeLeaf exitSeq with
    | none => none
    | some win' =>
      if sumPending t.pendingExits + amt > t.escrowedBalance then none
      else if t.grossWithdrawn + amt > t.grossDeposited then none
      else
        some
          { t with
            replayMode := .sequenced
            escrowedBalance := t.escrowedBalance - amt
            grossWithdrawn := t.grossWithdrawn + amt
            cumRefunded := t.cumRefunded + amt
            exitSeqWindow := win' }

/-- Cancel a disputed or frozen [`PendingExit`] during its challenge window.
    Permitted in both `.active` and `.drainOnly` states (`F-05`). -/
def SubnetAssetTurnstile.cancelPendingExit (t : SubnetAssetTurnstile)
    (nf : Nullifier) (burnNullifier : Bool) : Option SubnetAssetTurnstile :=
  match removePending t.pendingExits nf with
  | none => none
  | some (p, rest) =>
    if burnNullifier = true ∧ (hasSpentNullifier t.spentNullifiers nf = true ∨ t.spentNullifiers.length + rest.length + 1 > t.maxNullifiers) then none
    else
      let recSecs :=
        if p.initiatedSecs < t.minAcceptedSecs then t.minAcceptedSecs + t.retentionSecs
        else p.initiatedSecs
      some
        { t with
          pendingExits := rest
          spentNullifiers :=
            if burnNullifier then { nullifier := nf, recordedSecs := recSecs } :: t.spentNullifiers
            else t.spentNullifiers }

/-- Isolate and freeze ONLY this turnstile into `TurnstileStatus.drainOnly` (`F-05`). -/
def SubnetAssetTurnstile.freeze (t : SubnetAssetTurnstile) : SubnetAssetTurnstile :=
  { t with status := .drainOnly }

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
  | finalizeExitSequenced (s : SubnetId) (a : AssetId) (exitSeq amt initiatedSecs nowSecs : Nat)
  | recordRefund (s : SubnetId) (a : AssetId) (nf : Nullifier) (amt refundSecs : Nat)
  | recordRefundSequenced (s : SubnetId) (a : AssetId) (exitSeq amt : Nat)
  | cancelPendingExit (s : SubnetId) (a : AssetId) (nf : Nullifier) (burnNullifier : Bool)
  | pruneNullifiers (s : SubnetId) (a : AssetId) (nowSecs : Nat)
  | freezeSubnet (s : SubnetId)
  deriving Repr, DecidableEq

/-- Predicate identifying exit, refund, cancel, prune, or freeze attempts targeting `targetSubnet`. -/
def isSubnetExitOrFreezeAction (targetSubnet : SubnetId) : SubnetTurnstileAction → Prop
  | .deposit _ _ _ => False
  | .initiateExit s _ _ _ _ => s = targetSubnet
  | .finalizeExit s _ _ _ => s = targetSubnet
  | .finalizeExitSequenced s _ _ _ _ _ => s = targetSubnet
  | .recordRefund s _ _ _ _ => s = targetSubnet
  | .recordRefundSequenced s _ _ _ => s = targetSubnet
  | .cancelPendingExit s _ _ _ => s = targetSubnet
  | .pruneNullifiers s _ _ => s = targetSubnet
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
  | .finalizeExitSequenced s a exitSeq amt initiatedSecs nowSecs =>
    match (st.turnstiles s a).finalizeExitSequenced exitSeq amt initiatedSecs nowSecs with
    | none => none
    | some t' => some (st.setTurnstile s a t')
  | .recordRefund s a nf amt refundSecs =>
    match (st.turnstiles s a).recordRefund nf amt refundSecs with
    | none => none
    | some t' => some (st.setTurnstile s a t')
  | .recordRefundSequenced s a exitSeq amt =>
    match (st.turnstiles s a).recordRefundSequenced exitSeq amt with
    | none => none
    | some t' => some (st.setTurnstile s a t')
  | .cancelPendingExit s a nf burnNullifier =>
    match (st.turnstiles s a).cancelPendingExit nf burnNullifier with
    | none => none
    | some t' => some (st.setTurnstile s a t')
  | .pruneNullifiers s a nowSecs =>
    some (st.setTurnstile s a ((st.turnstiles s a).pruneExpiredNullifiers nowSecs))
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
  · rename_i hpre
    have hbind : nf.issuedSecs = initiatedSecs :=
      Decidable.byContradiction fun hne => hpre (Or.inr (Or.inr (Or.inr (Or.inl hne))))
    dsimp only at h
    have hp := turnstile_prune_preserves_valid t initiatedSecs hv
    dsimp only at hp
    rcases hp with ⟨hv1, hdep1, href1, _, _⟩
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hcap hpend_ok
          injection h with hEq
          subst hEq
          rcases hv1 with ⟨hwd, hesc, hpend, href, hcap1, hwin1, hwm1, hpbind1, hret1⟩
          unfold SubnetAssetTurnstile.Valid
          dsimp only
          refine ⟨⟨hwd, hesc, ?_, href, ?_, hwin1, hwm1, ?_, hret1⟩, hdep1, href1⟩
          · simp only [sumPending]
            omega
          · simp only [List.length]
            omega
          · intro p hp_mem
            rcases List.mem_cons.mp hp_mem with rfl | htl
            · exact hbind
            · exact hpbind1 p htl

private theorem turnstile_finalizeExit_preserves_valid
    (t t' : SubnetAssetTurnstile) (nf : Nullifier) (nowSecs : Nat)
    (hv : t.Valid) (h : t.finalizeExit nf nowSecs = some t') :
    t'.Valid ∧ t'.grossDeposited = t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded := by
  unfold SubnetAssetTurnstile.finalizeExit at h
  split at h
  · cases h
  · rename_i hpre
    have hnow_ge_min : t.minAcceptedSecs ≤ nowSecs :=
      Nat.le_of_not_lt fun hlt => hpre (Or.inr (Or.inr hlt))
    dsimp only at h
    have hp := turnstile_prune_preserves_valid t nowSecs hv
    dsimp only at hp
    rcases hp with ⟨hv1, hdep1, href1, _, _⟩
    have ht1_min_le_now : (t.pruneExpiredNullifiers nowSecs).minAcceptedSecs ≤ nowSecs := by
      unfold SubnetAssetTurnstile.pruneExpiredNullifiers
      dsimp only
      split
      · exact hnow_ge_min
      · dsimp only; omega
    split at h
    · cases h
    · cases hrem : removePending (t.pruneExpiredNullifiers nowSecs).pendingExits nf with
      | none => simp [hrem] at h
      | some pair =>
        rcases pair with ⟨p, rest⟩
        rw [hrem] at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hmature
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i hcap_ok
                injection h with hEq
                subst hEq
                have hsum := sumPending_removePending _ rest nf p hrem
                rcases removePending_mem_and_eq _ rest nf p hrem with ⟨hp_mem, hp_nfeq, hrest_sub⟩
                rcases hv1 with ⟨hwd, hesc, hpend, href, hcap1, hwin1, hwm1, hpbind1, hret1⟩
                have hnf_issued : nf.issuedSecs = p.initiatedSecs := by
                  rw [← hp_nfeq]
                  exact hpbind1 p hp_mem
                unfold SubnetAssetTurnstile.Valid
                dsimp only
                refine ⟨⟨?_, ?_, ?_, ?_, ?_, hwin1, ?_, ?_, hret1⟩, hdep1, href1⟩
                · omega
                · omega
                · omega
                · omega
                · simp only [List.length]; omega
                · intro e he
                  rcases List.mem_cons.mp he with rfl | hmem
                  · dsimp only
                    split
                    · exact ⟨ht1_min_le_now, by omega⟩
                    · rename_i hnotlt
                      exact ⟨Nat.le_of_not_lt hnotlt, by omega⟩
                  · exact hwm1 e hmem
                · intro q hq
                  exact hpbind1 q (hrest_sub q hq)

private theorem turnstile_finalizeExitSequenced_preserves_valid
    (t t' : SubnetAssetTurnstile) (exitSeq amt initiatedSecs nowSecs : Nat)
    (hv : t.Valid) (h : t.finalizeExitSequenced exitSeq amt initiatedSecs nowSecs = some t') :
    t'.Valid ∧ t'.grossDeposited = t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded := by
  unfold SubnetAssetTurnstile.finalizeExitSequenced at h
  split at h
  · cases h
  · cases hcons : t.exitSeqWindow.consumeLeaf exitSeq with
    | none => simp [hcons] at h
    | some win' =>
      rw [hcons] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · injection h with hEq
          subst hEq
          rcases hv with ⟨hwd, hesc, hpend, href, hcap, ⟨spent, htracks⟩, hwm, hpbind, hret⟩
          have hwin' : ∃ spent', win'.Tracks spent' :=
            ⟨exitSeq :: spent, (ots_sliding_window_sound.2.1 t.exitSeqWindow win' spent exitSeq htracks hcons).2⟩
          unfold SubnetAssetTurnstile.Valid
          dsimp only
          refine ⟨⟨?_, ?_, ?_, ?_, hcap, hwin', hwm, hpbind, hret⟩, rfl, Nat.le_refl _⟩ <;> omega

private theorem turnstile_recordRefund_preserves_valid
    (t t' : SubnetAssetTurnstile) (nf : Nullifier) (amt refundSecs : Nat)
    (hv : t.Valid) (h : t.recordRefund nf amt refundSecs = some t') :
    t'.Valid ∧ t'.grossDeposited = t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded := by
  unfold SubnetAssetTurnstile.recordRefund at h
  split at h
  · cases h
  · rename_i hpre
    have hbind : nf.issuedSecs = refundSecs :=
      Decidable.byContradiction fun hne => hpre (Or.inr (Or.inr (Or.inl hne)))
    have hge : t.minAcceptedSecs ≤ refundSecs :=
      Nat.le_of_not_lt fun hlt => hpre (Or.inr (Or.inr (Or.inr hlt)))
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
            rcases hv with ⟨hwd, hesc, hpend, href, hcap, hwin, hwm, hpbind, hret⟩
            unfold SubnetAssetTurnstile.Valid
            dsimp only
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, hwin, ?_, hpbind, hret⟩, rfl, ?_⟩
            · omega
            · omega
            · omega
            · omega
            · simp only [List.length]; omega
            · intro e he
              rcases List.mem_cons.mp he with rfl | hmem
              · dsimp only; exact ⟨hge, by omega⟩
              · exact hwm e hmem
            · omega

private theorem turnstile_recordRefundSequenced_preserves_valid
    (t t' : SubnetAssetTurnstile) (exitSeq amt : Nat)
    (hv : t.Valid) (h : t.recordRefundSequenced exitSeq amt = some t') :
    t'.Valid ∧ t'.grossDeposited = t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded := by
  unfold SubnetAssetTurnstile.recordRefundSequenced at h
  split at h
  · cases h
  · cases hcons : t.exitSeqWindow.consumeLeaf exitSeq with
    | none => simp [hcons] at h
    | some win' =>
      rw [hcons] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · injection h with hEq
          subst hEq
          rcases hv with ⟨hwd, hesc, hpend, href, hcap, ⟨spent, htracks⟩, hwm, hpbind, hret⟩
          have hwin' : ∃ spent', win'.Tracks spent' :=
            ⟨exitSeq :: spent, (ots_sliding_window_sound.2.1 t.exitSeqWindow win' spent exitSeq htracks hcons).2⟩
          unfold SubnetAssetTurnstile.Valid
          dsimp only
          refine ⟨⟨?_, ?_, ?_, ?_, hcap, hwin', hwm, hpbind, hret⟩, rfl, ?_⟩ <;> omega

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
    · rename_i hburn_ok
      injection h with hEq
      subst hEq
      have hsum := sumPending_removePending t.pendingExits rest nf p hrem
      have hlen := length_removePending t.pendingExits rest nf p hrem
      rcases removePending_mem_and_eq t.pendingExits rest nf p hrem with ⟨hp_mem, hp_nfeq, hrest_sub⟩
      rcases hv with ⟨hwd, hesc, hpend, href, hcap, hwin, hwm, hpbind, hret⟩
      have hnf_issued : nf.issuedSecs = p.initiatedSecs := by
        rw [← hp_nfeq]
        exact hpbind p hp_mem
      unfold SubnetAssetTurnstile.Valid
      dsimp only
      refine ⟨⟨hwd, hesc, ?_, href, ?_, hwin, ?_, ?_, hret⟩, rfl, Nat.le_refl _⟩
      · omega
      · cases burnNullifier with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
        | true =>
          simp only [↓reduceIte, List.length]
          omega
      · cases burnNullifier with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hwm
        | true =>
          simp only [↓reduceIte]
          intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · dsimp only
            split <;> omega
          · exact hwm e hmem
      · intro q hq
        exact hpbind q (hrest_sub q hq)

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
  | finalizeExitSequenced s a exitSeq amt initiatedSecs nowSecs =>
    dsimp only [isSubnetExitOrFreezeAction] at hact
    subst hact
    cases hstep : (st.turnstiles s a).finalizeExitSequenced exitSeq amt initiatedSecs nowSecs with
    | none =>
      have happ : applyModularBridgeStep st (.finalizeExitSequenced s a exitSeq amt initiatedSecs nowSecs) = st := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      exact ⟨hvalid, fun _ => rfl, fun _ => Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | some t' =>
      have happ : applyModularBridgeStep st (.finalizeExitSequenced s a exitSeq amt initiatedSecs nowSecs) = st.setTurnstile s a t' := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      rcases turnstile_finalizeExitSequenced_preserves_valid _ _ _ _ _ _ (hvalid s a) hstep with ⟨hv', hdep', href'⟩
      exact setTurnstile_exit_isolation st s a t' hvalid hv' hdep' href'
  | recordRefund s a nf amt refundSecs =>
    dsimp only [isSubnetExitOrFreezeAction] at hact
    subst hact
    cases hstep : (st.turnstiles s a).recordRefund nf amt refundSecs with
    | none =>
      have happ : applyModularBridgeStep st (.recordRefund s a nf amt refundSecs) = st := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      exact ⟨hvalid, fun _ => rfl, fun _ => Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | some t' =>
      have happ : applyModularBridgeStep st (.recordRefund s a nf amt refundSecs) = st.setTurnstile s a t' := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      rcases turnstile_recordRefund_preserves_valid _ _ _ _ _ (hvalid s a) hstep with ⟨hv', hdep', href'⟩
      exact setTurnstile_exit_isolation st s a t' hvalid hv' hdep' href'
  | recordRefundSequenced s a exitSeq amt =>
    dsimp only [isSubnetExitOrFreezeAction] at hact
    subst hact
    cases hstep : (st.turnstiles s a).recordRefundSequenced exitSeq amt with
    | none =>
      have happ : applyModularBridgeStep st (.recordRefundSequenced s a exitSeq amt) = st := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      exact ⟨hvalid, fun _ => rfl, fun _ => Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | some t' =>
      have happ : applyModularBridgeStep st (.recordRefundSequenced s a exitSeq amt) = st.setTurnstile s a t' := by
        simp [applyModularBridgeStep, stepModularBridge, hstep]
      rw [happ]
      rcases turnstile_recordRefundSequenced_preserves_valid _ _ _ _ (hvalid s a) hstep with ⟨hv', hdep', href'⟩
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
  | pruneNullifiers s a nowSecs =>
    dsimp only [isSubnetExitOrFreezeAction] at hact
    subst hact
    have happ : applyModularBridgeStep st (.pruneNullifiers s a nowSecs) =
        st.setTurnstile s a ((st.turnstiles s a).pruneExpiredNullifiers nowSecs) := by
      simp [applyModularBridgeStep, stepModularBridge]
    rw [happ]
    have hp := turnstile_prune_preserves_valid (st.turnstiles s a) nowSecs (hvalid s a)
    dsimp only at hp
    rcases hp with ⟨hv', hdep', href', _, _⟩
    exact setTurnstile_exit_isolation st s a _ hvalid hv' hdep' href'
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
    No sequence of valid or invalid exit/refund/cancel/prune/freeze attempts on `subnetId = s`
    can EVER withdraw more than `gross_deposited(s, a)`, break escrow containment or bounded
    nullifier invariants, decrease `cum_refunded`, mutate any `subnetId != s`, or alter `l1FreezeState`. -/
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
    Freezing a misbehaving custom subnet transitions ONLY that subnet to `DrainOnly`, leaving
    `L1.l1FreezeState == .active` and every other subnet active and completely untouched. -/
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
    simp [SubnetAssetTurnstile.freeze, SubnetAssetTurnstile.frozen]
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
  have hprune_pend : ((st.turnstiles s a).pruneExpiredNullifiers nowSecs).pendingExits =
      (st.turnstiles s a).pendingExits := by
    unfold SubnetAssetTurnstile.pruneExpiredNullifiers
    dsimp only
    split <;> rfl
  have hfin : (st.turnstiles s a).finalizeExit nf nowSecs = none := by
    unfold SubnetAssetTurnstile.finalizeExit
    split
    · rfl
    · dsimp only
      split
      · rfl
      · rw [hprune_pend, hpend]
        simp [hpremature]
  refine ⟨hfin, ?_⟩
  unfold stepModularBridge
  simp [hfin]

/-- **Theorem 8 (`nullifier_watermark_pruning_prevents_lockout`, `F-02`, `SLICE-A-01`, `LOW-A01`):**
    1. Once `nowSecs` advances past `retentionSecs` beyond every retained spent nullifier and
       `minAcceptedSecs`, `pruneExpiredNullifiers` evicts 100% of expired dust nullifiers
       (`spentNullifiers = []`), preserves `Valid`, and advances `minAcceptedSecs`.
    2. **Cross-Prune Replay Immunity (`SLICE-A-01`):** For ANY spent nullifier `e ∈ t.spentNullifiers`
       and ANY pruning timestamp `nowSecs` (whether `e` is retained OR evicted into `t'`),
       replaying `e.nullifier` with ANY `amt'` and ANY `ts'` (including a forged fresh
       `ts' >= t'.minAcceptedSecs`) is unconditionally rejected (`none`) on BOTH `initiateExit`
       AND `recordRefund`!
    3. **Strict Replay-Mode Mutual Exclusion (`SLICE-A-01`, `LOW-A01`):** A `hashNullifier`
       turnstile unconditionally rejects BOTH `finalizeExitSequenced` AND `recordRefundSequenced`
       (even under `DrainOnly` or table saturation), and a `sequenced` turnstile unconditionally
       rejects `initiateExit` and `recordRefund`.
    4. **Unbounded Sequenced Escape Hatch (`LOW-A01`):** For any non-`hashNullifier` turnstile,
       even when `spentNullifiers.length + pendingExits.length >= maxNullifiers`,
       `recordRefundSequenced` succeeds for any valid unspent `exitSeq` and unreserved `amt`,
       latches `replayMode = .sequenced` (even under `DrainOnly`), and preserves `Valid`. -/
theorem nullifier_watermark_pruning_prevents_lockout
    (t : SubnetAssetTurnstile) (hv : t.Valid) :
    (∀ nowSecs,
      t.minAcceptedSecs < nowSecs - t.retentionSecs →
      (∀ e ∈ t.spentNullifiers, e.recordedSecs < nowSecs - t.retentionSecs) →
      let t' := t.pruneExpiredNullifiers nowSecs
      t'.Valid ∧
      t'.spentNullifiers = [] ∧
      t'.minAcceptedSecs = nowSecs - t.retentionSecs ∧
      (∀ nf amt initSecs, initSecs < t'.minAcceptedSecs → t'.initiateExit nf amt initSecs = none)) ∧
    (∀ nowSecs e,
      e ∈ t.spentNullifiers →
      let t' := t.pruneExpiredNullifiers nowSecs
      (∀ amt' ts', t'.initiateExit e.nullifier amt' ts' = none) ∧
      (∀ amt' ts', t'.recordRefund e.nullifier amt' ts' = none)) ∧
    ((t.replayMode = .hashNullifier →
        (∀ exitSeq amt initSecs nowSecs, t.finalizeExitSequenced exitSeq amt initSecs nowSecs = none) ∧
        (∀ exitSeq amt, t.recordRefundSequenced exitSeq amt = none)) ∧
     (t.replayMode = .sequenced →
        (∀ nf amt initSecs, t.initiateExit nf amt initSecs = none) ∧
        (∀ nf amt refSecs, t.recordRefund nf amt refSecs = none))) ∧
    (∀ exitSeq amt win',
      t.replayMode ≠ .hashNullifier →
      t.spentNullifiers.length + t.pendingExits.length ≥ t.maxNullifiers →
      0 < amt →
      t.exitSeqWindow.consumeLeaf exitSeq = some win' →
      sumPending t.pendingExits + amt ≤ t.escrowedBalance →
      ∃ t', t.recordRefundSequenced exitSeq amt = some t' ∧
        t'.Valid ∧
        t'.replayMode = .sequenced ∧
        t'.escrowedBalance = t.escrowedBalance - amt ∧
        t'.cumRefunded = t.cumRefunded + amt) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nowSecs hadv hexp
    have hp := turnstile_prune_preserves_valid t nowSecs hv
    dsimp only at hp
    have hnotle : ¬(nowSecs - t.retentionSecs ≤ t.minAcceptedSecs) := by omega
    have hnil : t.spentNullifiers.filter (fun e => decide (nowSecs - t.retentionSecs ≤ e.recordedSecs)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have hlt := hexp e he
      simp [Nat.not_le.mpr hlt]
    have hmin : (t.pruneExpiredNullifiers nowSecs).minAcceptedSecs = nowSecs - t.retentionSecs := by
      unfold SubnetAssetTurnstile.pruneExpiredNullifiers
      simp [hnotle]
    have hsp : (t.pruneExpiredNullifiers nowSecs).spentNullifiers = [] := by
      unfold SubnetAssetTurnstile.pruneExpiredNullifiers
      simp only [hnotle, ↓reduceIte]
      exact hnil
    refine ⟨hp.1, hsp, hmin, ?_⟩
    intro nf amt initSecs hstale
    unfold SubnetAssetTurnstile.initiateExit
    simp [hstale]
  · intro nowSecs e he_mem
    have he_issued_le : e.nullifier.issuedSecs ≤ e.recordedSecs := (hv.2.2.2.2.2.2.1 e he_mem).2
    have hmem_if_ge :
        ∀ t' : SubnetAssetTurnstile,
          t' = t.pruneExpiredNullifiers nowSecs →
          t'.minAcceptedSecs ≤ e.recordedSecs →
          e ∈ t'.spentNullifiers := by
      intro t' ht' hge
      subst ht'
      unfold SubnetAssetTurnstile.pruneExpiredNullifiers at hge ⊢
      dsimp only at hge ⊢
      split at hge
      · rename_i hle
        simp only [hle, ↓reduceIte]
        exact he_mem
      · rename_i hnotle
        simp only [hnotle, ↓reduceIte]
        exact List.mem_filter.mpr ⟨he_mem, decide_eq_true hge⟩
    refine ⟨?_, ?_⟩
    · intro amt' ts'
      unfold SubnetAssetTurnstile.initiateExit
      split
      · rfl
      · rename_i hpre
        have hbind : e.nullifier.issuedSecs = ts' :=
          Decidable.byContradiction fun hne => hpre (Or.inr (Or.inr (Or.inr (Or.inl hne))))
        have hts_ge : (t.pruneExpiredNullifiers nowSecs).minAcceptedSecs ≤ ts' :=
          Nat.le_of_not_lt fun hlt => hpre (Or.inr (Or.inr (Or.inr (Or.inr hlt))))
        have he_in_t' : e ∈ (t.pruneExpiredNullifiers nowSecs).spentNullifiers :=
          hmem_if_ge _ rfl (by omega)
        have he_in_t2 : e ∈ ((t.pruneExpiredNullifiers nowSecs).pruneExpiredNullifiers ts').spentNullifiers := by
          generalize hgen : t.pruneExpiredNullifiers nowSecs = t1 at he_in_t' ⊢
          unfold SubnetAssetTurnstile.pruneExpiredNullifiers
          dsimp only
          split
          · exact he_in_t'
          · exact List.mem_filter.mpr ⟨he_in_t', decide_eq_true (by omega)⟩
        have hspent : hasSpentNullifier ((t.pruneExpiredNullifiers nowSecs).pruneExpiredNullifiers ts').spentNullifiers e.nullifier = true :=
          hasSpentNullifier_of_mem _ e he_in_t2
        simp [hspent]
    · intro amt' ts'
      unfold SubnetAssetTurnstile.recordRefund
      split
      · rfl
      · rename_i hpre
        have hbind : e.nullifier.issuedSecs = ts' :=
          Decidable.byContradiction fun hne => hpre (Or.inr (Or.inr (Or.inl hne)))
        have hts_ge : (t.pruneExpiredNullifiers nowSecs).minAcceptedSecs ≤ ts' :=
          Nat.le_of_not_lt fun hlt => hpre (Or.inr (Or.inr (Or.inr hlt)))
        have he_in_t' : e ∈ (t.pruneExpiredNullifiers nowSecs).spentNullifiers :=
          hmem_if_ge _ rfl (by omega)
        have hspent : hasSpentNullifier (t.pruneExpiredNullifiers nowSecs).spentNullifiers e.nullifier = true :=
          hasSpentNullifier_of_mem _ e he_in_t'
        simp [hspent]
  · refine ⟨?_, ?_⟩
    · intro hmode
      refine ⟨?_, ?_⟩
      · intro exitSeq amt initSecs nowSecs
        unfold SubnetAssetTurnstile.finalizeExitSequenced
        simp [hmode]
      · intro exitSeq amt
        unfold SubnetAssetTurnstile.recordRefundSequenced
        simp [hmode]
    · intro hmode
      refine ⟨?_, ?_⟩
      · intro nf amt initSecs
        unfold SubnetAssetTurnstile.initiateExit
        simp [hmode]
      · intro nf amt refSecs
        unfold SubnetAssetTurnstile.recordRefund
        simp [hmode]
  · intro exitSeq amt win' hmode_ne _hsat hpos hcons hle
    rcases hv with ⟨hwd, hesc, hpend, href, hcap, hwin, hwm, hpbind, hret⟩
    have hne0 : amt ≠ 0 := by omega
    have hnotgt1 : ¬(sumPending t.pendingExits + amt > t.escrowedBalance) := by omega
    have hnotgt2 : ¬(t.grossWithdrawn + amt > t.grossDeposited) := by omega
    let t' : SubnetAssetTurnstile :=
      { t with
        replayMode := .sequenced
        escrowedBalance := t.escrowedBalance - amt
        grossWithdrawn := t.grossWithdrawn + amt
        cumRefunded := t.cumRefunded + amt
        exitSeqWindow := win' }
    have hstep : t.recordRefundSequenced exitSeq amt = some t' := by
      unfold SubnetAssetTurnstile.recordRefundSequenced
      simp [hmode_ne, hne0, hcons, hnotgt1, hnotgt2, t']
    have hv' := (turnstile_recordRefundSequenced_preserves_valid t t' exitSeq amt
      ⟨hwd, hesc, hpend, href, hcap, hwin, hwm, hpbind, hret⟩ hstep).1
    exact ⟨t', hstep, hv', rfl, rfl, rfl⟩

/-- **Theorem 9 (`frozen_subnet_drain_only_recovery_conserved`, `F-05`, `LOW-A01`):**
    On any `DrainOnly` (frozen) subnet turnstile:
    1. `deposit`, `initiateExit`, `finalizeExit`, and `finalizeExitSequenced` are unconditionally rejected (`none`).
    2. Both timestamp-bound `recordRefund` and `recordRefundSequenced` remain available for honest
       recovery up to exact unreserved `escrowedBalance` (each strictly latching its respective
       `replayMode` so namespaces can never mix even under `DrainOnly`), stay permanently in
       `DrainOnly`, preserve `Valid`, enforce `grossWithdrawn <= grossDeposited`, and advance
       `cumRefunded` monotonically. -/
theorem frozen_subnet_drain_only_recovery_conserved
    (t : SubnetAssetTurnstile) (hv : t.Valid) (hfrozen : t.status = .drainOnly) :
    (∀ amt, t.deposit amt = none) ∧
    (∀ nf amt initSecs, t.initiateExit nf amt initSecs = none) ∧
    (∀ nf nowSecs, t.finalizeExit nf nowSecs = none) ∧
    (∀ exitSeq amt initSecs nowSecs, t.finalizeExitSequenced exitSeq amt initSecs nowSecs = none) ∧
    (∀ nf amt refSecs t', t.recordRefund nf amt refSecs = some t' →
      t'.status = .drainOnly ∧ t'.replayMode = .hashNullifier ∧ t'.Valid ∧
      t'.grossWithdrawn ≤ t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded) ∧
    (∀ exitSeq amt t', t.recordRefundSequenced exitSeq amt = some t' →
      t'.status = .drainOnly ∧ t'.replayMode = .sequenced ∧ t'.Valid ∧
      t'.grossWithdrawn ≤ t.grossDeposited ∧ t.cumRefunded ≤ t'.cumRefunded) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro amt; unfold SubnetAssetTurnstile.deposit; simp [hfrozen]
  · intro nf amt initSecs; unfold SubnetAssetTurnstile.initiateExit; simp [hfrozen]
  · intro nf nowSecs; unfold SubnetAssetTurnstile.finalizeExit; simp [hfrozen]
  · intro exitSeq amt initSecs nowSecs; unfold SubnetAssetTurnstile.finalizeExitSequenced; simp [hfrozen]
  · intro nf amt refSecs t' hstep
    rcases turnstile_recordRefund_preserves_valid t t' nf amt refSecs hv hstep with ⟨hv', hdep', href'⟩
    have hst : t'.status = .drainOnly ∧ t'.replayMode = .hashNullifier := by
      unfold SubnetAssetTurnstile.recordRefund at hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      injection hstep with hEq; subst hEq; exact ⟨hfrozen, rfl⟩
    exact ⟨hst.1, hst.2, hv', hdep' ▸ hv'.1, href'⟩
  · intro exitSeq amt t' hstep
    rcases turnstile_recordRefundSequenced_preserves_valid t t' exitSeq amt hv hstep with ⟨hv', hdep', href'⟩
    have hst : t'.status = .drainOnly ∧ t'.replayMode = .sequenced := by
      unfold SubnetAssetTurnstile.recordRefundSequenced at hstep
      split at hstep; · cases hstep
      cases hcons : t.exitSeqWindow.consumeLeaf exitSeq with
      | none => simp [hcons] at hstep
      | some win' =>
        rw [hcons] at hstep; dsimp only at hstep
        split at hstep; · cases hstep
        split at hstep; · cases hstep
        injection hstep with hEq; subst hEq; exact ⟨hfrozen, rfl⟩
    exact ⟨hst.1, hst.2, hv', hdep' ▸ hv'.1, href'⟩

-- ============================================================================
-- 3. Crypto-Agile Suite Registry & Cross-Mode Disjoint Framing (`F-01`)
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

/-- Explicit 1-byte framing mode tag for bare `(suite, domain_tag, payload)` (`0x01`, `F-01`). -/
def SUITE_MODE_BARE : Nat := 1

/-- Explicit 1-byte framing mode tag for context-bound `(suite, replay_ctx, payload)` (`0x02`, `F-01`). -/
def SUITE_MODE_CONTEXT : Nat := 2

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

/-- Exact 34-byte canonical `ReplayContext::to_canonical_bytes` encoding:
    `chain_id(8) ++ shard_id(2) ++ epoch(8) ++ pool_id(8) ++ domain_tag(8)`. -/
def encodeReplayContext (chainId shardId epoch poolId domainTag : Nat) : List Nat :=
  encodeU64LE chainId ++
  encodeU16LE shardId ++
  encodeU64LE epoch ++
  encodeU64LE poolId ++
  encodeU64LE domainTag

/-- Exact canonical sponge preimage hashed by `suite_domain_digest` (37-byte header + payload):
    `magic(16) ++ version_le(2) ++ suite_id_le(2) ++ [0x01] ++ domain_tag_le(8) ++ payload_len_le(8) ++ payload`. -/
def suiteDomainPreimage (version : Nat) (suite : CryptoSuiteId) (domainTag : Nat)
    (payload : List Nat) : List Nat :=
  SUITE_FRAMING_MAGIC ++
  encodeU16LE version ++
  encodeU16LE suite.toNat ++
  [SUITE_MODE_BARE] ++
  encodeU64LE domainTag ++
  encodeU64LE payload.length ++
  payload

/-- Exact canonical sponge preimage hashed by `suite_domain_digest_with_context` (63-byte header + payload):
    `magic(16) ++ version_le(2) ++ suite_id_le(2) ++ [0x02] ++ replay_ctx(34) ++ payload_len_le(8) ++ payload`. -/
def suiteContextPreimage (version : Nat) (suite : CryptoSuiteId)
    (chainId shardId epoch poolId domainTag : Nat) (payload : List Nat) : List Nat :=
  SUITE_FRAMING_MAGIC ++
  encodeU16LE version ++
  encodeU16LE suite.toNat ++
  [SUITE_MODE_CONTEXT] ++
  encodeReplayContext chainId shardId epoch poolId domainTag ++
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
  have hm_len : ([SUITE_MODE_BARE]).length = ([SUITE_MODE_BARE]).length := rfl
  have ⟨_, h3b⟩ := List.append_inj h3 hm_len
  have hd_len : (encodeU64LE d1).length = (encodeU64LE d2).length := rfl
  have ⟨hd_eq, h4⟩ := List.append_inj h3b hd_len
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

private theorem suiteContextPreimage_injective
    (v1 v2 : Nat) (hv1 : v1 < 2 ^ 16) (hv2 : v2 < 2 ^ 16)
    (s1 s2 : CryptoSuiteId)
    (c1 c2 : Nat) (hc1 : c1 < 2 ^ 64) (hc2 : c2 < 2 ^ 64)
    (sh1 sh2 : Nat) (hsh1 : sh1 < 2 ^ 16) (hsh2 : sh2 < 2 ^ 16)
    (e1 e2 : Nat) (he1 : e1 < 2 ^ 64) (he2 : e2 < 2 ^ 64)
    (po1 po2 : Nat) (hpo1 : po1 < 2 ^ 64) (hpo2 : po2 < 2 ^ 64)
    (d1 d2 : Nat) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (p1 p2 : List Nat)
    (heq : suiteContextPreimage v1 s1 c1 sh1 e1 po1 d1 p1 =
           suiteContextPreimage v2 s2 c2 sh2 e2 po2 d2 p2) :
    v1 = v2 ∧ s1 = s2 ∧ c1 = c2 ∧ sh1 = sh2 ∧ e1 = e2 ∧ po1 = po2 ∧ d1 = d2 ∧ p1 = p2 := by
  unfold suiteContextPreimage encodeReplayContext at heq
  simp only [List.append_assoc] at heq
  have h1 := List.append_cancel_left heq
  have ⟨hv_eq, h2⟩ := List.append_inj h1 (rfl : (encodeU16LE v1).length = (encodeU16LE v2).length)
  have ⟨hs_eq, h3⟩ := List.append_inj h2 (rfl : (encodeU16LE s1.toNat).length = (encodeU16LE s2.toNat).length)
  have ⟨_, h4⟩ := List.append_inj h3 (rfl : ([SUITE_MODE_CONTEXT]).length = ([SUITE_MODE_CONTEXT]).length)
  have ⟨hc_eq, h5⟩ := List.append_inj h4 (rfl : (encodeU64LE c1).length = (encodeU64LE c2).length)
  have ⟨hsh_eq, h6⟩ := List.append_inj h5 (rfl : (encodeU16LE sh1).length = (encodeU16LE sh2).length)
  have ⟨he_eq, h7⟩ := List.append_inj h6 (rfl : (encodeU64LE e1).length = (encodeU64LE e2).length)
  have ⟨hpo_eq, h8⟩ := List.append_inj h7 (rfl : (encodeU64LE po1).length = (encodeU64LE po2).length)
  have ⟨hd_eq, h9⟩ := List.append_inj h8 (rfl : (encodeU64LE d1).length = (encodeU64LE d2).length)
  have ⟨_, hp_eq⟩ := List.append_inj h9 (rfl : (encodeU64LE p1.length).length = (encodeU64LE p2.length).length)
  have hv := encodeU16LE_injective v1 v2 hv1 hv2 hv_eq
  have hs_nat : s1.toNat = s2.toNat := by
    apply encodeU16LE_injective s1.toNat s2.toNat
    · cases s1 <;> decide
    · cases s2 <;> decide
    · exact hs_eq
  have hs := cryptoSuiteId_toNat_injective s1 s2 hs_nat
  have hc := encodeU64LE_injective c1 c2 hc1 hc2 hc_eq
  have hsh := encodeU16LE_injective sh1 sh2 hsh1 hsh2 hsh_eq
  have he := encodeU64LE_injective e1 e2 he1 he2 he_eq
  have hpo := encodeU64LE_injective po1 po2 hpo1 hpo2 hpo_eq
  have hd := encodeU64LE_injective d1 d2 hd1 hd2 hd_eq
  exact ⟨hv, hs, hc, hsh, he, hpo, hd, hp_eq⟩

/-- **Theorem 6 (`crypto_suite_domain_separation`):**
    Distinct `(CryptoSuiteId, DomainTag)` pairs unconditionally produce disjoint canonical
    bare preimages regardless of protocol version or arbitrary payload bytes; preimage encoding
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

/-- **Theorem 10 (`crypto_suite_cross_mode_domain_separation`, `F-01`):**
    For ALL protocol versions, crypto suites, domain tags, replay contexts, and arbitrary byte
    payloads:
    1. A bare `suiteDomainPreimage` (`ModeTag = 0x01`) NEVER collides with a context-bound
       `suiteContextPreimage` (`ModeTag = 0x02`).
    2. `suiteContextPreimage` is globally injective across all 8 fields. -/
theorem crypto_suite_cross_mode_domain_separation
    (v1 v2 : Nat) (hv1 : v1 < 2 ^ 16) (hv2 : v2 < 2 ^ 16)
    (s1 s2 : CryptoSuiteId)
    (d1 : Nat) (p1 : List Nat)
    (c1 c2 : Nat) (hc1 : c1 < 2 ^ 64) (hc2 : c2 < 2 ^ 64)
    (sh1 sh2 : Nat) (hsh1 : sh1 < 2 ^ 16) (hsh2 : sh2 < 2 ^ 16)
    (e1 e2 : Nat) (he1 : e1 < 2 ^ 64) (he2 : e2 < 2 ^ 64)
    (po1 po2 : Nat) (hpo1 : po1 < 2 ^ 64) (hpo2 : po2 < 2 ^ 64)
    (d2 d2' : Nat) (hd2 : d2 < 2 ^ 64) (hd2' : d2' < 2 ^ 64)
    (p2 p2' : List Nat) :
    suiteDomainPreimage v1 s1 d1 p1 ≠
      suiteContextPreimage v2 s2 c1 sh1 e1 po1 d2 p2 ∧
    (suiteContextPreimage v1 s1 c1 sh1 e1 po1 d2 p2 =
     suiteContextPreimage v2 s2 c2 sh2 e2 po2 d2' p2' →
      v1 = v2 ∧ s1 = s2 ∧ c1 = c2 ∧ sh1 = sh2 ∧ e1 = e2 ∧ po1 = po2 ∧ d2 = d2' ∧ p2 = p2') := by
  refine ⟨?_, ?_⟩
  · intro heq
    unfold suiteDomainPreimage suiteContextPreimage at heq
    simp only [List.append_assoc] at heq
    have h1 := List.append_cancel_left heq
    have ⟨_, h2⟩ := List.append_inj h1 (rfl : (encodeU16LE v1).length = (encodeU16LE v2).length)
    have ⟨_, h3⟩ := List.append_inj h2 (rfl : (encodeU16LE s1.toNat).length = (encodeU16LE s2.toNat).length)
    have ⟨hm, _⟩ := List.append_inj h3 (rfl : ([SUITE_MODE_BARE]).length = ([SUITE_MODE_CONTEXT]).length)
    simp [SUITE_MODE_BARE, SUITE_MODE_CONTEXT] at hm
  · exact suiteContextPreimage_injective v1 v2 hv1 hv2 s1 s2 c1 c2 hc1 hc2 sh1 sh2 hsh1 hsh2 e1 e2 he1 he2 po1 po2 hpo1 hpo2 d2 d2' hd2 hd2' p2 p2'

end VernamKernel.SovereignModular
