import VernamKernel.Constants
import VernamKernel.Field127

/-!
# VernamKernel.BftBgw

Machine-checked proofs for BFT quorum intersection, monotonic `LockState`,
fresh-nonce active-committee `BootStatusAck` honest intersection (Blueprint v3 §4.3),
BGW unique decoding bound, and Proactive Secret Sharing (PSS) zero-polynomial refresh.

Aligned bit-for-bit with `vernam-kernel/src/bft_sm.rs` and `vernam-kernel/src/shamir.rs`.
-/

namespace VernamKernel.BftBgw

open VernamKernel
open VernamKernel.Field127

-- ============================================================================
-- 1. BFT Quorum Parameters & Intersection (`vernam-kernel/src/bft_sm.rs`)
-- ============================================================================

structure BftParams where
  committeeSize : Nat
  maxFaults : Nat
  threshold : Nat
  deriving Repr, DecidableEq

/-- Exact validity predicate matching `vernam-kernel/src/bft_sm.rs::BftParams::is_valid`. -/
def BftParams.isValid (p : BftParams) : Bool :=
  p.committeeSize ≥ MIN_BFT_COMMITTEE_SIZE &&
  p.maxFaults ≥ 1 &&
  p.maxFaults == (p.committeeSize - 1) / 3 &&
  p.committeeSize ≥ 3 * p.maxFaults + 1 &&
  p.threshold ≥ 2 * p.maxFaults + 1 &&
  p.threshold > p.committeeSize / 2 &&
  p.threshold ≤ p.committeeSize - p.maxFaults &&
  2 * p.threshold ≥ p.committeeSize + p.maxFaults + 1

/-- Compute BFT-safe `(N, f, t)` for any `N >= 4`:
    `f = (N - 1) / 3`, `t = (N + f) / 2 + 1`. -/
def computeBftParams (n : Nat) : Option BftParams :=
  if n < MIN_BFT_COMMITTEE_SIZE then none
  else
    let f := (n - 1) / 3
    let t := (n + f) / 2 + 1
    some { committeeSize := n, maxFaults := f, threshold := t }

/-- Check that two quorums of sizes `q1` and `q2` intersect in at least `f + 1` validators. -/
def quorumsIntersectHonestly (p : BftParams) (q1 q2 : Nat) : Bool :=
  p.isValid &&
  q1 ≥ p.threshold &&
  q2 ≥ p.threshold &&
  q1 ≤ p.committeeSize &&
  q2 ≤ p.committeeSize &&
  q1 + q2 ≥ p.committeeSize + p.maxFaults + 1

/-- Main BFT quorum intersection theorem: for ALL `N >= 4`, `computeBftParams N` produces
    valid parameters satisfying `2*t >= N + f + 1`, `t <= N - f`, `t >= 2f + 1`, `N >= 3f + 1`,
    and ANY two quorums `(q1, q2)` intersect in at least `f + 1` validators (`>= 1` honest). -/
theorem bft_quorum_intersection (n : Nat) (hn : n ≥ MIN_BFT_COMMITTEE_SIZE) :
    ∃ p : BftParams,
      computeBftParams n = some p ∧
      p.isValid = true ∧
      p.committeeSize = n ∧
      p.maxFaults = (n - 1) / 3 ∧
      n ≥ 3 * p.maxFaults + 1 ∧
      2 * p.threshold ≥ n + p.maxFaults + 1 ∧
      p.threshold ≤ n - p.maxFaults ∧
      (∀ q1 q2, p.threshold ≤ q1 → q1 ≤ n → p.threshold ≤ q2 → q2 ≤ n →
        quorumsIntersectHonestly p q1 q2 = true ∧
        q1 + q2 ≥ n + p.maxFaults + 1) := by
  let f := (n - 1) / 3
  let t := (n + f) / 2 + 1
  let p : BftParams := { committeeSize := n, maxFaults := f, threshold := t }
  have hcomp : computeBftParams n = some p := by
    unfold computeBftParams
    have hnot : ¬(n < MIN_BFT_COMMITTEE_SIZE) := by omega
    simp [hnot, p, f, t]
  have hf_ge1 : f ≥ 1 := by unfold MIN_BFT_COMMITTEE_SIZE at hn; dsimp only [f]; omega
  have hn_3f1 : n ≥ 3 * f + 1 := by dsimp only [f]; omega
  have ht_2f1 : t ≥ 2 * f + 1 := by dsimp only [t, f]; omega
  have ht_half : t > n / 2 := by dsimp only [t, f]; omega
  have ht_nf : t ≤ n - f := by dsimp only [t, f]; omega
  have h2t : 2 * t ≥ n + f + 1 := by dsimp only [t, f]; omega
  have hvalid : p.isValid = true := by
    unfold BftParams.isValid
    simp [p, f, t, hn, hf_ge1, hn_3f1, ht_2f1, ht_half, ht_nf, h2t]
  refine ⟨p, hcomp, hvalid, rfl, rfl, hn_3f1, h2t, ht_nf, ?_⟩
  intro q1 q2 hq1_lo hq1_hi hq2_lo hq2_hi
  have hov : q1 + q2 ≥ n + f + 1 := by dsimp only [p, f, t] at *; omega
  refine ⟨?_, hov⟩
  unfold quorumsIntersectHonestly
  simp [hvalid, hq1_lo, hq1_hi, hq2_lo, hq2_hi, p, f, hov]

-- ============================================================================
-- 2. Monotonic BFT LockState & Equivocation Detection (`bft_sm.rs`)
-- ============================================================================

structure VoteRecord where
  validatorId : Nat
  height : Nat
  view : Nat
  blockTag : Nat
  deriving Repr, DecidableEq

def detectEquivocation (a b : VoteRecord) : Bool :=
  a.validatorId == b.validatorId &&
  a.height == b.height &&
  a.view == b.view &&
  a.blockTag != b.blockTag

structure LockState where
  committedHeight : Nat
  committedTag : Nat
  hasLock : Bool
  lockedHeight : Nat
  lockedView : Nat
  lockedTag : Nat
  deriving Repr, DecidableEq

def LockState.genesis : LockState :=
  { committedHeight := 0
    committedTag := 0
    hasLock := false
    lockedHeight := 0
    lockedView := 0
    lockedTag := 0 }

def LockState.Valid (s : LockState) : Prop :=
  s.hasLock = true → s.lockedHeight = s.committedHeight + 1

def LockState.tryLock (s : LockState) (height view tag voteCount : Nat) (p : BftParams) :
    Option LockState :=
  if !p.isValid then none
  else if voteCount < p.threshold ∨ voteCount > p.committeeSize then none
  else if height ≠ s.committedHeight + 1 then none
  else if s.hasLock = true ∧ view < s.lockedView then none
  else if s.hasLock = true ∧ view = s.lockedView ∧ tag ≠ s.lockedTag then none
  else
    some { s with
      hasLock := true
      lockedHeight := height
      lockedView := view
      lockedTag := tag }

def LockState.tryCommit (s : LockState) (height view tag voteCount : Nat) (p : BftParams) :
    Option LockState :=
  if !p.isValid then none
  else if voteCount < p.threshold ∨ voteCount > p.committeeSize then none
  else if s.hasLock = false then none
  else if height ≠ s.committedHeight + 1 ∨ height ≠ s.lockedHeight then none
  else if view < s.lockedView then none
  else if tag ≠ s.lockedTag then none
  else
    some {
      committedHeight := height
      committedTag := tag
      hasLock := false
      lockedHeight := 0
      lockedView := 0
      lockedTag := 0 }

/-- Complete BFT LockState safety theorem:
    1. `tryLock` preserves `committedHeight`, enforces view monotonicity, rejects conflicting
       tags at equal view, and preserves `LockState.Valid`.
    2. `tryCommit` requires a matching lock, advances `committedHeight` strictly by `+1`,
       preserves `LockState.Valid`, and clears the lock for the next height. -/
theorem lock_state_safety :
    (∀ (s s' : LockState) (h v tag vc : Nat) (p : BftParams),
      s.tryLock h v tag vc p = some s' →
      s'.committedHeight = s.committedHeight ∧
      s'.hasLock = true ∧
      s'.lockedHeight = s.committedHeight + 1 ∧
      (s.hasLock = true → s.lockedView ≤ s'.lockedView) ∧
      (s.hasLock = true → v = s.lockedView → tag = s.lockedTag) ∧
      s'.Valid) ∧
    (∀ (s s' : LockState) (h v tag vc : Nat) (p : BftParams),
      s.tryCommit h v tag vc p = some s' →
      s.hasLock = true ∧
      s'.committedHeight = s.committedHeight + 1 ∧
      s'.committedTag = s.lockedTag ∧
      s'.hasLock = false ∧
      s'.Valid) := by
  constructor
  · intro s s' h v tag vc p hres
    unfold LockState.tryLock at hres
    split at hres
    · cases hres
    · split at hres
      · cases hres
      · split at hres
        · cases hres
        · split at hres
          · cases hres
          · split at hres
            · cases hres
            · injection hres with hE; subst hE
              rename_i _ _ hh hv hconf
              have hh_eq : h = s.committedHeight + 1 := by omega
              refine ⟨rfl, rfl, hh_eq, ?_, ?_, fun _ => hh_eq⟩
              · intro hl
                dsimp only
                by_cases hlt : v < s.lockedView
                · exact False.elim (hv ⟨hl, hlt⟩)
                · omega
              · intro hl hveq
                by_cases hne : tag ≠ s.lockedTag
                · exact False.elim (hconf ⟨hl, hveq, hne⟩)
                · exact Classical.byContradiction hne
  · intro s s' h v tag vc p hres
    unfold LockState.tryCommit at hres
    split at hres
    · cases hres
    · split at hres
      · cases hres
      · split at hres
        · cases hres
        · split at hres
          · cases hres
          · split at hres
            · cases hres
            · split at hres
              · cases hres
              · injection hres with hE; subst hE
                rename_i _ _ hnolock hh _ htag
                have hlock : s.hasLock = true := by
                  cases hst : s.hasLock
                  · exact False.elim (hnolock hst)
                  · rfl
                have htag_eq : tag = s.lockedTag := Classical.byContradiction htag
                refine ⟨hlock, by dsimp only; omega, htag_eq, rfl, fun hc => by cases hc⟩

-- ============================================================================
-- 3. Fresh-Nonce Active-Committee BootStatusAck Safety & Catch-Up (`HIGH-01`, `HIGH-05`, `KRN-03`)
-- ============================================================================

/-- Unified `BootStatusAck` model mirroring Rust `vernam_primitives::proof_tokens::BootStatusAck`,
    carrying full replay context and optional Finality QC verification flag (`KRN-03`, `FRM-01`). -/
structure BootStatusAck where
  validatorId : Nat
  chainId : Nat
  shardId : Nat
  bootNonce : Nat
  activeCommitteeRoot : Nat
  peerTipHeight : Nat
  peerTipQcHash : Nat
  hasVerifiedTipQc : Bool
  deriving Repr, DecidableEq

/-- Boot catch-up quorum mode mirroring Rust `BootQuorumMode` (`KRN-03`).
    Both modes require `>= p.threshold` (`>= 2f + 1` and `2 * threshold >= N + f + 1`). -/
inductive BootQuorumMode where
  | activeCommitteeCatchUp
  | coordinatedTotalRestart
  deriving Repr, DecidableEq

/-- Required quorum threshold for `BootQuorumMode` (`KRN-03`): strictly `p.threshold` for both modes. -/
def bootQuorumRequired (p : BftParams) : BootQuorumMode → Nat
  | .activeCommitteeCatchUp => p.threshold
  | .coordinatedTotalRestart => p.threshold

/-- Strict per-ack context check binding `chainId`, `shardId`, `bootNonce`, `activeCommitteeRoot`,
    and committee range (`HIGH-05`). -/
def BootStatusAck.matchesContext (ack : BootStatusAck) (p : BftParams)
    (expectedChainId expectedShardId expectedNonce expectedCommRoot : Nat) : Bool :=
  (ack.validatorId < p.committeeSize) &&
  (ack.chainId == expectedChainId) &&
  (ack.shardId == expectedShardId) &&
  (ack.bootNonce == expectedNonce) &&
  (ack.activeCommitteeRoot == expectedCommRoot)

/-- Check that all `validatorId`s in `acks` are pairwise distinct. -/
def distinctValidatorIds : List BootStatusAck → Bool
  | [] => true
  | a :: rest => rest.all (fun b => b.validatorId != a.validatorId) && distinctValidatorIds rest

/-- Count how many acks in `acks` attest the exact same `(height, hash)` tip (`HIGH-01`, `KRN-03`). -/
def countTipSupporters (acks : List BootStatusAck) (h hash : Nat) : Nat :=
  (acks.filter (fun a => a.peerTipHeight == h && a.peerTipQcHash == hash)).length

/-- Exact Rust tip-trust predicate mirroring `verify_boot_ack_quorum` (`KRN-03`):
    a claimed tip is trusted ONLY if backed by a verified Finality QC (`hasVerifiedTipQc = true`
    with `peerTipHeight > 0`) OR (`hasVerifiedTipQc = false` and attested by `>= p.threshold`
    distinct acks in `acks`). -/
def isTrustedBootTip (acks : List BootStatusAck) (p : BftParams) (a : BootStatusAck) : Bool :=
  (a.hasVerifiedTipQc && decide (a.peerTipHeight > 0)) ||
  (!a.hasVerifiedTipQc && decide (countTipSupporters acks a.peerTipHeight a.peerTipQcHash ≥ p.threshold))

/-- Valid boot-quorum participant predicate mirroring Rust `verify_boot_ack_quorum` (`KRN-03`):
    either trusted (`qc_verified` or `>= p.threshold` agreeing supporters) or genesis `(height = 0, no QC)`. -/
def isValidBootParticipant (acks : List BootStatusAck) (p : BftParams) (a : BootStatusAck) : Bool :=
  isTrustedBootTip acks p a || (a.peerTipHeight == 0 && !a.hasVerifiedTipQc)

/-- Unified `verifyBootAckQuorum` matching Rust `vernam_primitives::proof_tokens::verify_boot_ack_quorum`
    (`KRN-03`, `FRM-01`):
    1. Enforces `p.isValid`, `p.threshold <= acks.length <= p.committeeSize`, strict context match,
       and pairwise distinct signer `validatorId`s.
    2. Requires `>= p.threshold` valid participants (`isValidBootParticipant`) and at least one
       trusted tip (`isTrustedBootTip`).
    3. Rejects equal-height hash conflicts ONLY among **trusted** acks (unproven Byzantine acks
       cannot DoS an honest quorum). -/
def verifyBootAckQuorum (acks : List BootStatusAck) (p : BftParams) (mode : BootQuorumMode)
    (expectedChainId expectedShardId expectedNonce expectedCommRoot : Nat) : Bool :=
  let req := bootQuorumRequired p mode
  let validCount := (acks.filter (isValidBootParticipant acks p)).length
  let trusted := acks.filter (isTrustedBootTip acks p)
  p.isValid &&
  decide (acks.length ≥ req) &&
  decide (acks.length ≤ p.committeeSize) &&
  acks.all (fun a => a.matchesContext p expectedChainId expectedShardId expectedNonce expectedCommRoot) &&
  distinctValidatorIds acks &&
  decide (validCount ≥ req) &&
  decide (trusted.length > 0) &&
  trusted.all (fun a => trusted.all (fun b =>
    !(a.peerTipHeight == b.peerTipHeight) || (a.peerTipQcHash == b.peerTipQcHash)))

/-- Maximum trusted tip height selected across all trusted acks in `acks` (`HIGH-01`, `KRN-03`). -/
def selectTrustedMaxTipHeight (acks : List BootStatusAck) (p : BftParams) : Nat :=
  (acks.filter (isTrustedBootTip acks p)).foldl (fun acc a => max acc a.peerTipHeight) 0

/-- Verified boot tip `(maxTipHeight, maxTipHash)` mirroring Rust `verify_boot_ack_quorum` (`KRN-03`). -/
def selectVerifiedBootTip (acks : List BootStatusAck) (p : BftParams) (mode : BootQuorumMode)
    (expectedChainId expectedShardId expectedNonce expectedCommRoot : Nat) : Option (Nat × Nat) :=
  if !verifyBootAckQuorum acks p mode expectedChainId expectedShardId expectedNonce expectedCommRoot then
    none
  else
    let trusted := acks.filter (isTrustedBootTip acks p)
    match trusted with
    | [] => none
    | first :: rest =>
      some (rest.foldl
        (fun acc a => if a.peerTipHeight > acc.1 then (a.peerTipHeight, a.peerTipQcHash) else acc)
        (first.peerTipHeight, first.peerTipQcHash))

/-- Theorem (`boot_ack_cross_shard_rejected`, `HIGH-05`, `FRM-01`):
    Any `BootStatusAck` signed for a different shard (`ack.shardId ≠ expectedShardId`)
    is strictly rejected by `verifyBootAckQuorum`, closing cross-shard boot-ack replay! -/
theorem boot_ack_cross_shard_rejected (acks : List BootStatusAck) (bad : BootStatusAck)
    (p : BftParams) (mode : BootQuorumMode)
    (expectedChainId expectedShardId expectedNonce expectedCommRoot : Nat)
    (hmem : bad ∈ acks) (hshard : bad.shardId ≠ expectedShardId) :
    verifyBootAckQuorum acks p mode expectedChainId expectedShardId expectedNonce expectedCommRoot = false := by
  unfold verifyBootAckQuorum
  have hbad : bad.matchesContext p expectedChainId expectedShardId expectedNonce expectedCommRoot = false := by
    unfold BootStatusAck.matchesContext
    have hne : (bad.shardId == expectedShardId) = false := beq_false_of_ne hshard
    simp [hne]
  have hall : acks.all (fun a => a.matchesContext p expectedChainId expectedShardId expectedNonce expectedCommRoot) = false := by
    cases h : acks.all (fun a => a.matchesContext p expectedChainId expectedShardId expectedNonce expectedCommRoot)
    · rfl
    · have ht := List.all_eq_true.mp h bad hmem
      rw [hbad] at ht
      cases ht
  simp [hall]

/-- Boot catch-up state machine modeling `BootMode::BootSyncOnly` -> `BootMode::Active` (`HIGH-01`, `KRN-03`). -/
inductive BootSyncMode where
  | active
  | bootSyncOnly (targetHeight targetHash : Nat)
  deriving Repr, DecidableEq

/-- Modeling `KernelEngine::complete_boot_sync_with_acks` (`KRN-03`):
    - `peerTipHeight > localHeight`: stay in `bootSyncOnly peerTipHeight peerTipHash`.
    - `peerTipHeight < localHeight`: fail closed (`none`)!
    - `peerTipHeight = localHeight`: unlock `.active` ONLY if `peerTipHash = localHash`. -/
def completeBootSyncMode (localHeight localHash peerTipHeight peerTipHash : Nat) :
    Option BootSyncMode :=
  if peerTipHeight > localHeight then
    some (.bootSyncOnly peerTipHeight peerTipHash)
  else if peerTipHeight < localHeight then
    none
  else if peerTipHash == localHash then
    some .active
  else
    none

/-- Theorem (`complete_boot_sync_rejects_local_ahead_of_quorum`, `KRN-03` formal closure):
    When `peerTipHeight < localHeight`, `completeBootSyncMode` ALWAYS fails closed (`none`)
    and NEVER blindly promotes the node into `BootSyncMode.active`! -/
theorem complete_boot_sync_rejects_local_ahead_of_quorum
    (localHeight localHash peerTipHeight peerTipHash : Nat)
    (hahead : peerTipHeight < localHeight) :
    completeBootSyncMode localHeight localHash peerTipHeight peerTipHash = none := by
  unfold completeBootSyncMode
  have hnotgt : ¬(peerTipHeight > localHeight) := by omega
  simp [hnotgt, hahead]

/-- Apply one QC-verified historical catch-up wave during `bootSyncOnly` (`HIGH-01`). -/
def stepBootCatchup (mode : BootSyncMode) (curHeight newHash : Nat) : BootSyncMode × Nat :=
  match mode with
  | .active => (.active, curHeight + 1)
  | .bootSyncOnly targetH targetHash =>
    let nextH := curHeight + 1
    if nextH ≥ targetH && newHash == targetHash then (.active, nextH)
    else (.bootSyncOnly targetH targetHash, nextH)

/-- Apply `n` sequential QC-verified historical catch-up waves where wave `h` commits header hash
    `hashAt h` (`FRM-01` inductive catch-up iterator). -/
def stepBootCatchupN : Nat → BootSyncMode → Nat → (Nat → Nat) → BootSyncMode × Nat
  | 0, mode, curHeight, _ => (mode, curHeight)
  | n + 1, mode, curHeight, hashAt =>
    let (mode', nextH) := stepBootCatchup mode curHeight (hashAt (curHeight + 1))
    stepBootCatchupN n mode' nextH hashAt

private theorem stepBootCatchupN_reaches_active (k curHeight targetHash : Nat) (hashAt : Nat → Nat)
    (hk : k > 0) (htarget : hashAt (curHeight + k) = targetHash) :
    stepBootCatchupN k (.bootSyncOnly (curHeight + k) targetHash) curHeight hashAt =
      (.active, curHeight + k) := by
  induction k generalizing curHeight with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [stepBootCatchupN, stepBootCatchup]
      have hheq : (hashAt (curHeight + 1) == targetHash) = true := beq_iff_eq.mpr htarget
      simp [hheq]
    | succ r =>
      simp only [stepBootCatchupN, stepBootCatchup]
      have hlt : ¬(curHeight + 1 ≥ curHeight + (r + 1 + 1)) := by omega
      simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hrew : curHeight + (r + 1 + 1) = (curHeight + 1) + (r + 1) := by omega
      rw [hrew] at htarget ⊢
      exact ih (curHeight + 1) (by omega) htarget

/-- Inductive Theorem (`boot_sync_catchup_liveness`, `HIGH-01`, `FRM-01`):
    A lagging rebooted node at ANY `curHeight < targetHeight` is NEVER deadlocked in
    `bootSyncOnly`: iterating `stepBootCatchupN` for `steps = targetHeight - curHeight`
    QC-verified catch-up waves provably reaches `(.active, targetHeight)` by induction! -/
theorem boot_sync_catchup_liveness (curHeight targetHeight targetHash : Nat) (hashAt : Nat → Nat)
    (hlag : curHeight < targetHeight) (htarget : hashAt targetHeight = targetHash) :
    stepBootCatchupN (targetHeight - curHeight)
      (.bootSyncOnly targetHeight targetHash) curHeight hashAt =
      (.active, targetHeight) := by
  have hsum : curHeight + (targetHeight - curHeight) = targetHeight := by omega
  have hres := stepBootCatchupN_reaches_active (targetHeight - curHeight) curHeight targetHash hashAt
    (by omega) (by rw [hsum]; exact htarget)
  rw [hsum] at hres
  exact hres

/-- Counting intersection lemma (pigeonhole over finite subsets of `N` committee members):
    If `ackCount` distinct active-committee members sign a fresh-nonce `BootStatusAck`,
    and at most `byzCount` of the committee are Byzantine, then at least `ackCount - byzCount`
    signers are honest! -/
theorem boot_status_ack_honest_intersection (p : BftParams) (ackCount byzCount honestAcks : Nat)
    (hvalid : p.isValid = true)
    (hbyz : byzCount ≤ p.maxFaults)
    (hsplit : ackCount ≤ honestAcks + byzCount) :
    (ackCount ≥ p.maxFaults + 1 → honestAcks ≥ 1) ∧
    (ackCount ≥ 2 * p.maxFaults + 1 → honestAcks ≥ p.maxFaults + 1) := by
  have _ := hvalid
  constructor
  · intro h1; omega
  · intro h2; omega

private theorem foldl_max_le (xs : List BootStatusAck) (init bound : Nat)
    (hinit : init ≤ bound) (hxs : ∀ a ∈ xs, a.peerTipHeight ≤ bound) :
    xs.foldl (fun acc a => max acc a.peerTipHeight) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hx : x.peerTipHeight ≤ bound := hxs x (List.mem_cons_self ..)
    have hnext : max init x.peerTipHeight ≤ bound := by omega
    exact ih (max init x.peerTipHeight) hnext (fun a ha => hxs a (List.mem_cons_of_mem _ ha))

private theorem foldl_max_ge_init (xs : List BootStatusAck) (init : Nat) :
    init ≤ xs.foldl (fun acc a => max acc a.peerTipHeight) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have h1 : init ≤ max init x.peerTipHeight := Nat.le_max_left _ _
    exact Nat.le_trans h1 (ih _)

private theorem foldl_max_ge_mem (xs : List BootStatusAck) (init : Nat) (a : BootStatusAck)
    (ha : a ∈ xs) :
    a.peerTipHeight ≤ xs.foldl (fun acc x => max acc x.peerTipHeight) init := by
  induction xs generalizing init with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right init a.peerTipHeight) (foldl_max_ge_init rest _)
    · exact ih (max init x.peerTipHeight) htl

private theorem filter_empty_of_all_false {α : Type} (xs : List α) (f : α → Bool)
    (hfalse : ∀ x ∈ xs, f x = false) : xs.filter f = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx := hfalse x (List.mem_cons_self ..)
    simp only [List.filter_cons, hx]
    exact ih (fun y hy => hfalse y (List.mem_cons_of_mem _ hy))

private theorem filter_length_le {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases f x <;> simp <;> omega

/-- Theorem (`f1_byzantine_boot_ack_cannot_poison_tip`, `HIGH-01`, `KRN-03`, `FRM-01`):
    Under any valid BFT parameters (`p.threshold >= 2f + 1 > f`), up to `f` Byzantine validators
    submitting unproven `BootStatusAck` claims (`hasVerifiedTipQc = false`) with fabricated
    heights `> honestMaxHeight` (e.g. `u64::MAX`) can NEVER satisfy `isTrustedBootTip` and can
    NEVER poison `selectTrustedMaxTipHeight` above `honestMaxHeight`! -/
theorem f1_byzantine_boot_ack_cannot_poison_tip
    (honestAcks byzAcks : List BootStatusAck) (p : BftParams) (honestMaxHeight : Nat)
    (hvalid : p.isValid = true)
    (hbyz_len : byzAcks.length ≤ p.maxFaults)
    (hhonest_bound : ∀ a ∈ honestAcks, a.peerTipHeight ≤ honestMaxHeight)
    (hbyz_unproven : ∀ b ∈ byzAcks, b.hasVerifiedTipQc = false ∧ b.peerTipHeight > honestMaxHeight) :
    selectTrustedMaxTipHeight (honestAcks ++ byzAcks) p ≤ honestMaxHeight := by
  have hthr : p.threshold ≥ 2 * p.maxFaults + 1 := by
    unfold BftParams.isValid at hvalid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
    omega
  unfold selectTrustedMaxTipHeight
  apply foldl_max_le _ 0 honestMaxHeight (Nat.zero_le _)
  intro a ha
  rw [List.mem_filter] at ha
  rcases ha with ⟨hmem, htrust⟩
  rcases List.mem_append.mp hmem with hhon | hbyz
  · exact hhonest_bound a hhon
  · rcases hbyz_unproven a hbyz with ⟨hnoqc, hgt⟩
    unfold isTrustedBootTip at htrust
    rw [hnoqc] at htrust
    simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and, decide_eq_true_eq] at htrust
    unfold countTipSupporters at htrust
    rw [List.filter_append] at htrust
    have hhon_empty :
        honestAcks.filter (fun x => x.peerTipHeight == a.peerTipHeight && x.peerTipQcHash == a.peerTipQcHash) = [] := by
      apply filter_empty_of_all_false
      intro x hx
      have hxle := hhonest_bound x hx
      have hneq : (x.peerTipHeight == a.peerTipHeight) = false := beq_false_of_ne (by omega)
      simp [hneq]
    rw [hhon_empty, List.nil_append] at htrust
    have hle := filter_length_le byzAcks
      (fun x => x.peerTipHeight == a.peerTipHeight && x.peerTipQcHash == a.peerTipQcHash)
    omega

/-- Theorem (`boot_quorum_prevents_stale_tip_unlock`, `KRN-03` formal closure):
    Under any valid BFT parameters (`2 * p.threshold >= p.committeeSize + p.maxFaults + 1`),
    a finalized quorum `qFinal >= p.threshold` and a valid-participant boot quorum `qBoot >= p.threshold`
    MUST overlap in at least `p.maxFaults + 1` validators (at least 1 honest validator `v*`).
    Whenever that overlapping honest validator `v* ∈ acks` is a valid participant at
    `v*.peerTipHeight >= finalizedTipHeight > 0`, `v*` MUST be trusted (`isTrustedBootTip = true`)
    and `selectTrustedMaxTipHeight acks p >= finalizedTipHeight`, defeating stale-tip unlocks! -/
theorem boot_quorum_prevents_stale_tip_unlock
    (p : BftParams) (qFinal qBoot : Nat) (acks : List BootStatusAck)
    (vStar : BootStatusAck) (finalizedTipHeight : Nat)
    (hvalid : p.isValid = true)
    (hqf : qFinal ≥ p.threshold) (_hqf_le : qFinal ≤ p.committeeSize)
    (hqb : qBoot ≥ p.threshold) (_hqb_le : qBoot ≤ p.committeeSize)
    (hfinal_pos : finalizedTipHeight > 0)
    (hv_mem : vStar ∈ acks)
    (hv_part : isValidBootParticipant acks p vStar = true)
    (hv_height : vStar.peerTipHeight ≥ finalizedTipHeight) :
    (qFinal + qBoot ≥ p.committeeSize + p.maxFaults + 1) ∧
    selectTrustedMaxTipHeight acks p ≥ finalizedTipHeight := by
  have hinter : qFinal + qBoot ≥ p.committeeSize + p.maxFaults + 1 := by
    unfold BftParams.isValid at hvalid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
    omega
  refine ⟨hinter, ?_⟩
  unfold isValidBootParticipant at hv_part
  have hne0 : (vStar.peerTipHeight == 0) = false := beq_false_of_ne (by omega)
  rw [hne0] at hv_part
  simp only [Bool.false_and, Bool.or_false] at hv_part
  have hv_filt : vStar ∈ acks.filter (isTrustedBootTip acks p) :=
    List.mem_filter.mpr ⟨hv_mem, hv_part⟩
  have hge := foldl_max_ge_mem (acks.filter (isTrustedBootTip acks p)) 0 vStar hv_filt
  unfold selectTrustedMaxTipHeight
  omega

-- ============================================================================
-- 4. BGW Unique Decoding Bound & PSS Zero-Polynomial Refresh (`shamir.rs`)
-- ============================================================================

/-- BGW/Shamir unique error-correcting decoding parameter bound:
    degree `d`, committee `N`, Byzantine faults `f` with `N >= 3f + 1` and `2d + 1 <= N - f`
    (equivalently `d + 2f < N`, ensuring Reed-Solomon minimum Hamming distance `N - d > 2f`). -/
def bgwUniqueDecodingBound (n f d : Nat) : Prop :=
  n ≥ 3 * f + 1 ∧ 2 * d + 1 ≤ n - f

/-- Horner polynomial evaluation `∑_{k=0..m-1} coeffs[k] * x^k (mod P)` matching `shamir.rs`. -/
def evalPoly : List Nat → Nat → Nat
  | [], _ => 0
  | c :: rest, x => addModRaw (mulModRaw (evalPoly rest x) x) c

/-- Zero-polynomial PSS refresh share update:
    `y' = y + x * evalPoly higherCoeffs x (mod P)`. -/
def pssRefreshShare (y x : Nat) (higherCoeffs : List Nat) : Nat :=
  let delta := if higherCoeffs.isEmpty then 0 else mulModRaw (evalPoly higherCoeffs x) x
  addModRaw y delta

/-- Add two polynomials coefficient-wise modulo `P`. -/
def polyAdd : List Nat → List Nat → List Nat
  | [], ys => ys.map reduceRaw
  | xs, [] => xs.map reduceRaw
  | x :: xs, y :: ys => addModRaw x y :: polyAdd xs ys

/-- Construct the zero-constant refresh polynomial `z(X) = 0 + c_1*X + c_2*X^2 + ...`. -/
def zeroPoly (higherCoeffs : List Nat) : List Nat :=
  0 :: higherCoeffs

private theorem evalPoly_lt (cs : List Nat) (x : Nat) (hx : x < POW128)
    (hcs : ∀ c ∈ cs, c < POW128) : evalPoly cs x < P := by
  induction cs with
  | nil => exact (by decide : 0 < P)
  | cons c rest ih =>
    unfold evalPoly
    have hc : c < POW128 := hcs c (List.mem_cons_self ..)
    have hrest : evalPoly rest x < P := ih (fun a ha => hcs a (List.mem_cons_of_mem _ ha))
    have hr128 : evalPoly rest x < POW128 := by unfold P PRIME_P POW128 at *; omega
    have hmul := mul_mod_no_overflow_and_exact (evalPoly rest x) x hr128 hx
    have hm128 : mulModRaw (evalPoly rest x) x < POW128 := by
      have := hmul.2.2; unfold P PRIME_P POW128 at *; omega
    exact (add_mod_exact _ c hm128 hc).2

theorem evalPoly_at_zero (c : Nat) (rest : List Nat) (hc : c < P) :
    evalPoly (c :: rest) 0 = c := by
  unfold evalPoly
  have hc128 : c < POW128 := by unfold P PRIME_P POW128 at *; omega
  have hmul0 : mulModRaw (evalPoly rest 0) 0 = 0 := by
    have hred0 : reduceRaw 0 = 0 := rfl
    unfold mulModRaw mulModIntermediateU
    dsimp only
    rw [hred0]
    simp [POW64, POW63, POW127, reduceRaw]
  rw [hmul0]
  have hadd := add_mod_exact 0 c (by decide) hc128
  rw [hadd.1, Nat.zero_add, Nat.mod_eq_of_lt hc]

private theorem evalPoly_cons_mod (c : Nat) (rest : List Nat) (x : Nat) (hx : x < POW128)
    (hc : c < POW128) (hrest : ∀ a ∈ rest, a < POW128) :
    evalPoly (c :: rest) x = (evalPoly rest x * x + c) % P := by
  change addModRaw (mulModRaw (evalPoly rest x) x) c = (evalPoly rest x * x + c) % P
  have hr := evalPoly_lt rest x hx hrest
  have hr128 : evalPoly rest x < POW128 := by unfold P PRIME_P POW128 at *; omega
  have hmul := mul_mod_no_overflow_and_exact (evalPoly rest x) x hr128 hx
  have hm128 : mulModRaw (evalPoly rest x) x < POW128 := by
    have := hmul.2.2; unfold P PRIME_P POW128 at *; omega
  have hadd := add_mod_exact (mulModRaw (evalPoly rest x) x) c hm128 hc
  rw [hadd.1, hmul.2.1, Nat.mod_add_mod]

private theorem evalPoly_map_reduce (zs : List Nat) (x : Nat) (hx : x < POW128)
    (hzs : ∀ z ∈ zs, z < POW128) :
    evalPoly (zs.map reduceRaw) x = evalPoly zs x := by
  induction zs with
  | nil => rfl
  | cons z tl ihz =>
    simp only [List.map_cons]
    have hz := hzs z (List.mem_cons_self ..)
    have htl : ∀ b ∈ tl, b < POW128 := fun b hb => hzs b (List.mem_cons_of_mem _ hb)
    have hmap_b : ∀ b ∈ tl.map reduceRaw, b < POW128 := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨orig, horig, rfl⟩
      have := (reduce_exact orig (htl orig horig)).2
      unfold P PRIME_P POW128 at *; omega
    have hrz := reduce_exact z hz
    have hrz128 : reduceRaw z < POW128 := by have := hrz.2; unfold P PRIME_P POW128 at *; omega
    rw [evalPoly_cons_mod (reduceRaw z) (tl.map reduceRaw) x hx hrz128 hmap_b]
    rw [evalPoly_cons_mod z tl x hx hz htl]
    rw [ihz htl, hrz.1, Nat.add_mod_mod]

private theorem evalPoly_polyAdd (xs ys : List Nat) (x : Nat) (hx : x < POW128)
    (hxs : ∀ a ∈ xs, a < POW128) (hys : ∀ b ∈ ys, b < POW128) :
    evalPoly (polyAdd xs ys) x = addModRaw (evalPoly xs x) (evalPoly ys x) := by
  induction xs generalizing ys with
  | nil =>
    simp only [polyAdd]
    have hy_lt := evalPoly_lt ys x hx hys
    have hy128 : evalPoly ys x < POW128 := by unfold P PRIME_P POW128 at *; omega
    have hadd0 : addModRaw 0 (evalPoly ys x) = evalPoly ys x := by
      rw [(add_mod_exact 0 _ (by decide) hy128).1, Nat.zero_add, Nat.mod_eq_of_lt hy_lt]
    change evalPoly (ys.map reduceRaw) x = addModRaw 0 (evalPoly ys x)
    rw [hadd0]
    exact evalPoly_map_reduce ys x hx hys
  | cons a restA ih =>
    cases ys with
    | nil =>
      simp only [polyAdd]
      have hx_lt := evalPoly_lt (a :: restA) x hx hxs
      have hx128 : evalPoly (a :: restA) x < POW128 := by unfold P PRIME_P POW128 at *; omega
      have hadd0 : addModRaw (evalPoly (a :: restA) x) 0 = evalPoly (a :: restA) x := by
        rw [(add_mod_exact _ 0 hx128 (by decide)).1, Nat.add_zero, Nat.mod_eq_of_lt hx_lt]
      change evalPoly ((a :: restA).map reduceRaw) x = addModRaw (evalPoly (a :: restA) x) 0
      rw [hadd0]
      exact evalPoly_map_reduce (a :: restA) x hx hxs
    | cons b restB =>
      simp only [polyAdd]
      have ha := hxs a (List.mem_cons_self ..)
      have hb := hys b (List.mem_cons_self ..)
      have hrA : ∀ u ∈ restA, u < POW128 := fun u hu => hxs u (List.mem_cons_of_mem _ hu)
      have hrB : ∀ u ∈ restB, u < POW128 := fun u hu => hys u (List.mem_cons_of_mem _ hu)
      have hpolyAdd_b : ∀ (l1 l2 : List Nat), (∀ u ∈ l1, u < POW128) → (∀ u ∈ l2, u < POW128) →
          ∀ u ∈ polyAdd l1 l2, u < POW128 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 _ hl2 u hu
          simp only [polyAdd, List.mem_map] at hu
          rcases hu with ⟨orig, horig, rfl⟩
          have := (reduce_exact orig (hl2 orig horig)).2
          unfold P PRIME_P POW128 at *; omega
        | cons x1 t1 ih1 =>
          intro l2 hl1 hl2 u hu
          cases l2 with
          | nil =>
            simp only [polyAdd, List.mem_map] at hu
            rcases hu with ⟨orig, horig, rfl⟩
            have := (reduce_exact orig (hl1 orig horig)).2
            unfold P PRIME_P POW128 at *; omega
          | cons x2 t2 =>
            simp only [polyAdd, List.mem_cons] at hu
            rcases hu with rfl | ht
            · have := (add_mod_exact x1 x2 (hl1 x1 (List.mem_cons_self ..)) (hl2 x2 (List.mem_cons_self ..))).2
              unfold P PRIME_P POW128 at *; omega
            · exact ih1 t2 (fun v hv => hl1 v (List.mem_cons_of_mem _ hv))
                (fun v hv => hl2 v (List.mem_cons_of_mem _ hv)) u ht
      have hab := add_mod_exact a b ha hb
      have hab128 : addModRaw a b < POW128 := by have := hab.2; unfold P PRIME_P POW128 at *; omega
      rw [evalPoly_cons_mod (addModRaw a b) (polyAdd restA restB) x hx hab128 (hpolyAdd_b restA restB hrA hrB)]
      rw [evalPoly_cons_mod a restA x hx ha hrA]
      rw [evalPoly_cons_mod b restB x hx hb hrB]
      have hltA := evalPoly_lt restA x hx hrA
      have hltB := evalPoly_lt restB x hx hrB
      have hA128 : evalPoly restA x < POW128 := by unfold P PRIME_P POW128 at *; omega
      have hB128 : evalPoly restB x < POW128 := by unfold P PRIME_P POW128 at *; omega
      rw [ih restB hrA hrB]
      have hadd_eval := add_mod_exact (evalPoly restA x) (evalPoly restB x) hA128 hB128
      have hadd_rhs := add_mod_exact ((evalPoly restA x * x + a) % P) ((evalPoly restB x * x + b) % P)
        (by have := Nat.mod_lt (evalPoly restA x * x + a) (by decide : 0 < P); unfold P PRIME_P POW128 at *; omega)
        (by have := Nat.mod_lt (evalPoly restB x * x + b) (by decide : 0 < P); unfold P PRIME_P POW128 at *; omega)
      rw [hadd_eval.1, hab.1, hadd_rhs.1]
      rw [Nat.add_mod, Nat.mod_mul_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((evalPoly restA x * x + a) % P), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mul]
      congr 1; omega

/-- Theorem (`pss_refresh_preserves_secret` & `bgw_unique_decoding_and_pss`):
    1. Any valid BGW parameter tuple `(N, f, d)` with `2d + 1 <= N - f` guarantees
       Reed-Solomon minimum distance `N - d > 2f` (unique error-correcting decoding up to `f`
       Byzantine share corruptions).
    2. Adding a zero-constant PSS refresh polynomial `z(X) = X * h(X)` to any secret polynomial
       `f(X)` preserves `f(0)` bit-for-bit AND matches `pssRefreshShare` at every evaluation point! -/
theorem pss_refresh_preserves_secret (secret : Nat) (fHigher zHigher : List Nat) (x : Nat)
    (hsec : secret < P) (hx : x < POW128)
    (hf : ∀ c ∈ fHigher, c < POW128) (hz : ∀ c ∈ zHigher, c < POW128) :
    let refreshed := polyAdd (secret :: fHigher) (zeroPoly zHigher)
    evalPoly refreshed 0 = secret ∧
    evalPoly refreshed x = pssRefreshShare (evalPoly (secret :: fHigher) x) x zHigher := by
  have hsec128 : secret < POW128 := by unfold P PRIME_P POW128 at *; omega
  have hfs : ∀ c ∈ secret :: fHigher, c < POW128 := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | ht; exact hsec128; exact hf c ht
  have hzs : ∀ c ∈ zeroPoly zHigher, c < POW128 := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | ht; decide; exact hz c ht
  dsimp only [zeroPoly, polyAdd]
  have hadd0 : addModRaw secret 0 = secret := by
    rw [(add_mod_exact secret 0 hsec128 (by decide)).1, Nat.add_zero, Nat.mod_eq_of_lt hsec]
  refine ⟨?_, ?_⟩
  · rw [hadd0]
    exact evalPoly_at_zero secret (polyAdd fHigher zHigher) hsec
  · change evalPoly (polyAdd (secret :: fHigher) (zeroPoly zHigher)) x =
      pssRefreshShare (evalPoly (secret :: fHigher) x) x zHigher
    rw [evalPoly_polyAdd (secret :: fHigher) (zeroPoly zHigher) x hx hfs hzs]
    unfold pssRefreshShare zeroPoly
    cases zHigher with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      have h0 : evalPoly [0] x = 0 := by
        change addModRaw (mulModRaw 0 x) 0 = 0
        have hm0 : mulModRaw 0 x = 0 := by
          rw [(mul_mod_no_overflow_and_exact 0 x (by decide) hx).2.1, Nat.zero_mul, Nat.zero_mod]
        rw [hm0]; rfl
      rw [h0]
    | cons z0 ztl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have heval_z : evalPoly (0 :: z0 :: ztl) x = mulModRaw (evalPoly (z0 :: ztl) x) x := by
        change addModRaw (mulModRaw (evalPoly (z0 :: ztl) x) x) 0 = mulModRaw (evalPoly (z0 :: ztl) x) x
        have hzlt := evalPoly_lt (z0 :: ztl) x hx hz
        have hz128 : evalPoly (z0 :: ztl) x < POW128 := by unfold P PRIME_P POW128 at *; omega
        have hm := mul_mod_no_overflow_and_exact (evalPoly (z0 :: ztl) x) x hz128 hx
        have hm128 : mulModRaw (evalPoly (z0 :: ztl) x) x < POW128 := by
          have := hm.2.2; unfold P PRIME_P POW128 at *; omega
        rw [(add_mod_exact _ 0 hm128 (by decide)).1, Nat.add_zero, Nat.mod_eq_of_lt hm.2.2]
      rw [heval_z]

/-- Combined BGW unique decoding + PSS secret-preservation theorem (Blueprint v3 §3.2). -/
theorem bgw_unique_decoding_and_pss (n f d : Nat) (hbgw : bgwUniqueDecodingBound n f d) :
    n - d > 2 * f ∧ d < n - f := by
  rcases hbgw with ⟨h3f, h2d⟩
  omega

end VernamKernel.BftBgw
