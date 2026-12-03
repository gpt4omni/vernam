import VernamKernel.Constants
import VernamKernel.Field127
import VernamKernel.SupplyTurnstile
import VernamKernel.SpdzMac
import VernamKernel.BftBgw
import VernamKernel.CertifiedRandomness
import VernamKernel.CommitGate
import VernamKernel.SovereignModular

/-!
# VernamKernel.Conformance

Deterministic executable conformance vector generator emitting canonical JSON
covering `Field127`, `IFMA`, `SupplyTurnstile`, `SpdzMac`, `BftBgw`,
`CertifiedRandomness`, `CommitGate`/`OtsWindow`, and `SovereignModular` for lockstep
Lean <-> Rust bit-exact parity testing.
-/

namespace VernamKernel.Conformance

open VernamKernel
open VernamKernel.Field127
open VernamKernel.SupplyTurnstile
open VernamKernel.SpdzMac
open VernamKernel.BftBgw
open VernamKernel.CertifiedRandomness
open VernamKernel.CommitGate
open VernamKernel.SovereignModular

/-- Deterministic 64-bit LCG step (Knuth/MMIX constants, pure Nat). -/
def nextRand64 (state : Nat) : Nat :=
  (state * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)

/-- Generate a deterministic 128-bit value from PRNG state. -/
def nextRand128 (state : Nat) : Nat × Nat :=
  let s1 := nextRand64 state
  let s2 := nextRand64 s1
  (s1 * (2 ^ 64) + s2, s2)

private def jsonStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def jsonNatStr (n : Nat) : String :=
  "\"" ++ toString n ++ "\""

private def jsonOptNat : Option Nat → String
  | none => "null"
  | some v => jsonNatStr v

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def joinComma (xs : List String) : String :=
  String.intercalate "," xs

/-- Generate `count` Field127 + IFMA vectors (starting with mandatory edge cases). -/
def genFieldAndIfmaVectors (count seed : Nat) : List String × List String × Nat :=
  let boundaries : List (Nat × Nat) :=
    [ (0, 0),
      (PRIME_P, 0),
      (PRIME_P - 1, PRIME_P - 1),
      (PRIME_P - 1, 2),
      (2 ^ 64, 2 ^ 63),
      (2 ^ 128 - 1, 2 ^ 128 - 1),
      (1, PRIME_P - 1),
      (43, PRIME_P - 2) ]
  let mkFieldVec (a b : Nat) : String :=
    let ra := reduceRaw a
    let rb := reduceRaw b
    let sum := addModRaw a b
    let diff := subModRaw a b
    let prod := mulModRaw a b
    let powVal := powModRaw a (b % 17)
    let invVal := invModRaw a
    "{" ++
      "\"a\":" ++ jsonNatStr a ++ "," ++
      "\"b\":" ++ jsonNatStr b ++ "," ++
      "\"reduce_a\":" ++ jsonNatStr ra ++ "," ++
      "\"reduce_b\":" ++ jsonNatStr rb ++ "," ++
      "\"add\":" ++ jsonNatStr sum ++ "," ++
      "\"sub\":" ++ jsonNatStr diff ++ "," ++
      "\"mul\":" ++ jsonNatStr prod ++ "," ++
      "\"pow_exp\":" ++ toString (b % 17) ++ "," ++
      "\"pow\":" ++ jsonNatStr powVal ++ "," ++
      "\"inv\":" ++ jsonOptNat invVal ++
    "}"
  let mkIfmaVec (a b : Nat) : String :=
    let la := toLimbs a
    let lb := toLimbs b
    let out := ifmaMulModel la lb
    let unpacked := fromLimbs out
    "{" ++
      "\"a\":" ++ jsonNatStr a ++ "," ++
      "\"b\":" ++ jsonNatStr b ++ "," ++
      "\"out_l0\":" ++ jsonNatStr out.l0 ++ "," ++
      "\"out_l1\":" ++ jsonNatStr out.l1 ++ "," ++
      "\"out_l2\":" ++ jsonNatStr out.l2 ++ "," ++
      "\"unpacked\":" ++ jsonNatStr unpacked ++
    "}"
  let rec loop (rem st : Nat) (accF accI : List String) : List String × List String × Nat :=
    match rem with
    | 0 => (accF.reverse, accI.reverse, st)
    | n + 1 =>
      let (a, st1) := nextRand128 st
      let (b, st2) := nextRand128 st1
      loop n st2 (mkFieldVec a b :: accF) (mkIfmaVec a b :: accI)
  let initF := boundaries.map (fun (a, b) => mkFieldVec a b)
  let initI := boundaries.map (fun (a, b) => mkIfmaVec a b)
  let extra := if count > boundaries.length then count - boundaries.length else 0
  let (restF, restI, st') := loop extra seed [] []
  (initF ++ restF, initI ++ restI, st')

/-- Generate SupplyTurnstile conformance vectors. -/
def genSupplyVectors (count seed : Nat) : List String × Nat :=
  let boundaryEpochs : List (Nat × Nat) :=
    [ (0, 0), (1, 100), (1000, 10000), (10000, 999999),
      (75450, 100000000), (75451, 5000000000), (79999, 123456789),
      (80000, 1000000000), (80001, 2100000000000000), (210000, 7777777) ]
  let mkVec (ep fee : Nat) : String :=
    let rew := smoothEpochReward ep
    let cap := maxCumulativeSupplyAtEpoch ep
    let (burned, valShare) := splitFeeBurn fee
    "{" ++
      "\"epoch\":" ++ toString ep ++ "," ++
      "\"reward\":" ++ toString rew ++ "," ++
      "\"max_supply_cap\":" ++ toString cap ++ "," ++
      "\"fee\":" ++ toString fee ++ "," ++
      "\"fee_burned\":" ++ toString burned ++ "," ++
      "\"fee_validator\":" ++ toString valShare ++
    "}"
  let rec loop (rem st : Nat) (acc : List String) : List String × Nat :=
    match rem with
    | 0 => (acc.reverse, st)
    | n + 1 =>
      let s1 := nextRand64 st
      let s2 := nextRand64 s1
      let ep := s1 % 120000
      let fee := s2 % 1000000000000
      loop n s2 (mkVec ep fee :: acc)
  let init := boundaryEpochs.map (fun (e, f) => mkVec e f)
  let extra := if count > boundaryEpochs.length then count - boundaryEpochs.length else 0
  let (rest, st') := loop extra seed []
  (init ++ rest, st')

/-- Generate SpdzMac conformance vectors. -/
def genSpdzVectors (count seed : Nat) : List String × Nat :=
  let rec loop (rem st : Nat) (acc : List String) : List String × Nat :=
    match rem with
    | 0 => (acc.reverse, st)
    | n + 1 =>
      let (macSh, st1) := nextRand128 st
      let (alphaI, st2) := nextRand128 st1
      let (opened, st3) := nextRand128 st2
      let (gammaRaw, st4) := nextRand128 st3
      let m := reduceRaw macSh
      let a := reduceRaw alphaI
      let o := reduceRaw opened
      let g := if reduceRaw gammaRaw == 0 then 1 else reduceRaw gammaRaw
      let res := macResidual m a o
      let rlc := polyEvalModP [m, a, o] g
      let vec :=
        "{" ++
          "\"mac_share\":" ++ jsonNatStr m ++ "," ++
          "\"alpha_i\":" ++ jsonNatStr a ++ "," ++
          "\"opened_val\":" ++ jsonNatStr o ++ "," ++
          "\"residual\":" ++ jsonNatStr res ++ "," ++
          "\"gamma\":" ++ jsonNatStr g ++ "," ++
          "\"rlc_eval\":" ++ jsonNatStr rlc ++
        "}"
      loop n st4 (vec :: acc)
  loop count seed []

/-- Generate BftBgw conformance vectors. -/
def genBftBgwVectors (count seed : Nat) : List String × Nat :=
  let rec loop (idx rem st : Nat) (acc : List String) : List String × Nat :=
    match rem with
    | 0 => (acc.reverse, st)
    | n + 1 =>
      let committeeSize := if idx < 29 then idx + 4 else (nextRand64 st % 128) + 4
      let st1 := nextRand64 st
      let (c0r, st2) := nextRand128 st1
      let (c1r, st3) := nextRand128 st2
      let (z1r, st4) := nextRand128 st3
      let c0 := reduceRaw c0r
      let c1 := reduceRaw c1r
      let z1 := reduceRaw z1r
      let x := (idx % 31) + 1
      let y := evalPoly [c0, c1] x
      let yRef := pssRefreshShare y x [z1]
      let paramJson :=
        match computeBftParams committeeSize with
        | none => "null"
        | some p =>
          "{\"n\":" ++ toString p.committeeSize ++
          ",\"f\":" ++ toString p.maxFaults ++
          ",\"t\":" ++ toString p.threshold ++
          ",\"valid\":" ++ jsonBool p.isValid ++
          ",\"intersect_tt\":" ++ jsonBool (quorumsIntersectHonestly p p.threshold p.threshold) ++ "}"
      let vec :=
        "{" ++
          "\"committee_size\":" ++ toString committeeSize ++ "," ++
          "\"bft_params\":" ++ paramJson ++ "," ++
          "\"eval_x\":" ++ toString x ++ "," ++
          "\"poly_y\":" ++ jsonNatStr y ++ "," ++
          "\"pss_refreshed_y\":" ++ jsonNatStr yRef ++
        "}"
      loop (idx + 1) n st4 (vec :: acc)
  loop 0 count seed []

/-- Generate CertifiedRandomness conformance vectors. -/
def genRandomnessVectors (count seed : Nat) : List String × Nat :=
  let classical : ChshCounts :=
    { n00 := 1000, w00 := 750, n01 := 1000, w01 := 750,
      n10 := 1000, w10 := 750, n11 := 1000, w11 := 750 }
  let quantum : ChshCounts :=
    { n00 := 1000, w00 := 850, n01 := 1000, w01 := 850,
      n10 := 1000, w10 := 850, n11 := 1000, w11 := 850 }
  let mkChsh (c : ChshCounts) (mNum mDen : Nat) (s0 s1 s2 : Nat) : String :=
    let cert := verifyChshRational c mNum mDen
    let millibits := verifyChshMillibits c mNum mDen
    let comb := combineSourcesModP [s0, s1, s2]
    let ip := innerProductModP [s0, s1] [s1, s2]
    "{" ++
      "\"n00\":" ++ toString c.n00 ++ ",\"w00\":" ++ toString c.w00 ++ "," ++
      "\"n01\":" ++ toString c.n01 ++ ",\"w01\":" ++ toString c.w01 ++ "," ++
      "\"n10\":" ++ toString c.n10 ++ ",\"w10\":" ++ toString c.w10 ++ "," ++
      "\"n11\":" ++ toString c.n11 ++ ",\"w11\":" ++ toString c.w11 ++ "," ++
      "\"margin_num\":" ++ toString mNum ++ ",\"margin_den\":" ++ toString mDen ++ "," ++
      "\"certified_excess\":" ++ jsonNatStr cert ++ "," ++
      "\"certified_millibits\":" ++ toString millibits ++ "," ++
      "\"combined_sources\":" ++ jsonNatStr comb ++ "," ++
      "\"inner_product\":" ++ jsonNatStr ip ++
    "}"
  let rec loop (rem st : Nat) (acc : List String) : List String × Nat :=
    match rem with
    | 0 => (acc.reverse, st)
    | n + 1 =>
      let s1 := nextRand64 st
      let s2 := nextRand64 s1
      let s3 := nextRand64 s2
      let w := 650 + (s1 % 210)
      let c : ChshCounts :=
        { n00 := 1000, w00 := w, n01 := 1000, w01 := w,
          n10 := 1000, w10 := w, n11 := 1000, w11 := w }
      loop n s3 (mkChsh c CHSH_DEFAULT_MARGIN_NUM CHSH_MARGIN_SCALE (s1 % P) (s2 % P) (s3 % P) :: acc)
  let init :=
    [ mkChsh classical CHSH_DEFAULT_MARGIN_NUM CHSH_MARGIN_SCALE 1 2 3,
      mkChsh quantum CHSH_DEFAULT_MARGIN_NUM CHSH_MARGIN_SCALE 10 20 30 ]
  let extra := if count > 2 then count - 2 else 0
  let (rest, st') := loop extra seed []
  (init ++ rest, st')

/-- Generate CommitGate OtsWindow conformance vectors (including all HIGH-R2-06 boundaries). -/
def genOtsVectors (count seed : Nat) : List String × Nat :=
  let boundaries : List (OtsWindow × Nat) :=
    [ (OtsWindow.empty, 0),
      (OtsWindow.empty, 64),
      (OtsWindow.empty, 65),
      ({ hwm := 0, window := 1 }, 0),
      ({ hwm := 0, window := 1 }, 63),
      ({ hwm := 0, window := 1 }, 64),
      ({ hwm := 0, window := 1 }, 65),
      ({ hwm := 63, window := (2 ^ 63) + 1 }, 0),
      ({ hwm := 63, window := (2 ^ 63) + 1 }, 1),
      ({ hwm := 64, window := 1 }, 0),
      ({ hwm := U64_MAX - 1, window := 1 }, U64_MAX),
      ({ hwm := U64_MAX, window := 3 }, U64_MAX) ]
  let mkOts (w : OtsWindow) (leaf : Nat) : String :=
    let resJson :=
      match w.consumeLeaf leaf with
      | none => "null"
      | some w' =>
        "{\"hwm\":" ++ jsonNatStr w'.hwm ++ ",\"window\":" ++ jsonNatStr w'.window ++ "}"
    "{" ++
      "\"hwm\":" ++ jsonNatStr w.hwm ++ "," ++
      "\"window\":" ++ jsonNatStr w.window ++ "," ++
      "\"leaf\":" ++ jsonNatStr leaf ++ "," ++
      "\"next\":" ++ resJson ++
    "}"
  let rec loop (rem st : Nat) (cur : OtsWindow) (acc : List String) : List String × Nat :=
    match rem with
    | 0 => (acc.reverse, st)
    | n + 1 =>
      let s1 := nextRand64 st
      let leaf :=
        if cur.window == 0 then s1 % 65
        else if s1 % 3 == 0 then cur.hwm + 1 + (s1 % 8)
        else if cur.hwm ≥ (s1 % 65) then cur.hwm - (s1 % 65)
        else 0
      let nextCur := match cur.consumeLeaf leaf with | none => cur | some w' => w'
      loop n s1 nextCur (mkOts cur leaf :: acc)
  let init := boundaries.map (fun (w, l) => mkOts w l)
  let extra := if count > boundaries.length then count - boundaries.length else 0
  let (rest, st') := loop extra seed OtsWindow.empty []
  (init ++ rest, st')

/-- Generate CommitGate wave-transition, freeze-gate, skipped-epoch mint, and boot-ack quorum
    conformance vectors (`FRM-01`, `KRN-01`, `KRN-02`, `KRN-03`). -/
def genCommitGateWaveAndFreezeVectors : List String :=
  let p4 : BftParams := { committeeSize := 4, maxFaults := 1, threshold := 3 }
  let baseSt : KernelStateHeader := KernelStateHeader.genesis 1 0 p4
  let lockedSt : KernelStateHeader :=
    { baseSt with
      lockState := { baseSt.lockState with hasLock := true, lockedHeight := 1, lockedView := 5 } }
  let qcCtx : ReplayContext := { chainId := 1, shardId := 0, epoch := 0, poolId := 0, domainTag := 1 }
  let qcOk : VerifiedQuorumCert := { digest := 9001, voteCount := 3, ctx := qcCtx }
  let honestOps : WaveOpsInput :=
    { authPayloadDigest := 111
      authSignerAddr := 222
      authOtsLeaf := 0
      authContext := { chainId := 1, shardId := 0, epoch := 0, poolId := 0, domainTag := 10 }
      withdrawQcDigest := 333
      withdrawQcHeight := 1
      withdrawQcView := 0
      withdrawQcContext := { chainId := 1, shardId := 0, epoch := 0, poolId := 1, domainTag := 11 }
      withdrawQcCommitteeRoot := 777
      withdrawQcBftParams := p4 }
  let swappedAuthCtxOps : WaveOpsInput :=
    { honestOps with authContext := { honestOps.authContext with epoch := 999 } }
  let swappedWithdrawCommOps : WaveOpsInput :=
    { honestOps with withdrawQcCommitteeRoot := 888 }
  let chBound : ClaimedHeaderCheck :=
    { headerHash := 9001
      chainId := 1
      shardId := 0
      height := 1
      view := 0
      prevHeaderHash := 42
      activeCommitteeRoot := 0
      txRoot := computeWaveOpsRoot honestOps }
  let decisionStr : StageFreezeDecision → String
    | .accepted => "accepted"
    | .rejectUnbound => "reject_unbound"
    | .rejectStaleHeight => "reject_stale_height"
    | .rejectStaleView => "reject_stale_view"
    | .freezeByzantineQuorum _ => "freeze_byzantine_quorum"
  let mkFreezeVec (name : String) (d : StageFreezeDecision) (stepFreezes : Bool) : String :=
    "{" ++
      "\"case\":" ++ jsonStr name ++ "," ++
      "\"decision\":" ++ jsonStr (decisionStr d) ++ "," ++
      "\"step_freezes\":" ++ jsonBool stepFreezes ++
    "}"
  let dAccepted :=
    evaluateStageWaveFreezeGate baseSt 42 qcOk 1 0 9001 (computeWaveOpsRoot honestOps) (some chBound) true
  let dSwapAuth :=
    evaluateStageWaveFreezeGate baseSt 42 qcOk 1 0 9001 (computeWaveOpsRoot swappedAuthCtxOps) (some chBound) false
  let sSwapAuth :=
    (stepCommitGate baseSt (.emergencySafetyFreeze 42 qcOk 1 0 9001 swappedAuthCtxOps (some chBound))).isSome
  let dSwapWithdraw :=
    evaluateStageWaveFreezeGate baseSt 42 qcOk 1 0 9001 (computeWaveOpsRoot swappedWithdrawCommOps) (some chBound) false
  let sSwapWithdraw :=
    (stepCommitGate baseSt (.emergencySafetyFreeze 42 qcOk 1 0 9001 swappedWithdrawCommOps (some chBound))).isSome
  let dStaleHeight :=
    evaluateStageWaveFreezeGate baseSt 42 qcOk 2 0 9001 (computeWaveOpsRoot honestOps) (some chBound) false
  let sStaleHeight :=
    (stepCommitGate baseSt (.emergencySafetyFreeze 42 qcOk 2 0 9001 honestOps (some chBound))).isSome
  let dStaleView :=
    evaluateStageWaveFreezeGate lockedSt 42 qcOk 1 0 9001 (computeWaveOpsRoot honestOps) (some chBound) false
  let sStaleView :=
    (stepCommitGate lockedSt (.emergencySafetyFreeze 42 qcOk 1 0 9001 honestOps (some chBound))).isSome
  let dFreezeBound :=
    evaluateStageWaveFreezeGate baseSt 42 qcOk 1 0 9001 (computeWaveOpsRoot honestOps) (some chBound) false
  let sFreezeBound :=
    (stepCommitGate baseSt (.emergencySafetyFreeze 42 qcOk 1 0 9001 honestOps (some chBound))).isSome
  -- Skipped-epoch mint check (KRN-02): advance epoch 0 -> 1 without minting, then mint epoch 1
  let skippedMintOk : Bool :=
    match stepLedger LedgerState.genesis .advanceEpoch with
    | none => false
    | some l1 =>
      match stepLedger l1 (.mintEpoch 1 (smoothEpochReward 1)) with
      | none => false
      | some l2 => l2.supply.lastMintedEpoch == some 1 && l2.supply.totalMinted == smoothEpochReward 1
  -- Boot-ack quorum check (KRN-03): f + 1 (2 of 4) rejected, 2f + 1 (3 of 4) accepted, local ahead rejected
  let mkAck (vid h hash : Nat) (hasQc : Bool) : BootStatusAck :=
    { validatorId := vid, chainId := 1, shardId := 0, bootNonce := 77,
      activeCommitteeRoot := 777, peerTipHeight := h, peerTipQcHash := hash, hasVerifiedTipQc := hasQc }
  let bootF1Rejected :=
    !verifyBootAckQuorum [mkAck 0 10 555 true, mkAck 1 10 555 true] p4 .activeCommitteeCatchUp 1 0 77 777
  let boot2F1Accepted :=
    verifyBootAckQuorum [mkAck 0 10 555 true, mkAck 1 10 555 true, mkAck 2 10 555 true]
      p4 .activeCommitteeCatchUp 1 0 77 777
  let bootAheadRejected := (completeBootSyncMode 10 555 9 444).isNone
  [ mkFreezeVec "accepted_valid" dAccepted false,
    mkFreezeVec "krn01_swap_auth_context" dSwapAuth sSwapAuth,
    mkFreezeVec "krn01_swap_withdraw_qc_committee" dSwapWithdraw sSwapWithdraw,
    mkFreezeVec "stale_height_never_freezes" dStaleHeight sStaleHeight,
    mkFreezeVec "stale_view_never_freezes" dStaleView sStaleView,
    mkFreezeVec "quorum_bound_invalid_freezes" dFreezeBound sFreezeBound,
    "{\"case\":\"krn02_skipped_epoch_mint\",\"ok\":" ++ jsonBool skippedMintOk ++
      ",\"epoch1_reward\":" ++ toString (smoothEpochReward 1) ++ "}",
    "{\"case\":\"krn03_boot_quorum_and_ahead\",\"f1_rejected\":" ++ jsonBool bootF1Rejected ++
      ",\"quorum_2f1_accepted\":" ++ jsonBool boot2F1Accepted ++
      ",\"local_ahead_rejected\":" ++ jsonBool bootAheadRejected ++ "}" ]

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ joinComma (xs.map toString) ++ "]"

/-- Generate SovereignModular v6.0/v6.1 conformance vectors covering `F-01`, `F-02`, `F-04`, `F-05`. -/
def genSovereignModularVectors : List String :=
  -- 1. F-01: Exact bare & context-bound preimages (including adversarial aliasing check)
  let payloadB : List Nat := List.replicate 32 170
  let ctxBytes : List Nat := encodeReplayContext 1 58 0 3405691582 8
  -- Construct exact F-01 aliasing payload_a = epoch[6..8] ++ pool_id(8) ++ domain(8) ++ len(8) ++ payloadB(32)
  let payloadA : List Nat := (ctxBytes.drop 16) ++ encodeU64LE 32 ++ payloadB
  let bareWots := suiteDomainPreimage 1 .wotsSha3_256 1 payloadA
  let ctxWots := suiteContextPreimage 1 .wotsSha3_256 1 58 0 3405691582 8 payloadB
  let bareHybrid := suiteDomainPreimage 1 .hybridWotsUss 8 [1, 2, 3, 4]
  let ctxHybrid := suiteContextPreimage 1 .hybridWotsUss 1 0 10 0 1 [1, 2, 3, 4]
  let crossDisjoint := bareWots != ctxWots
  let downgradeOk11 := (validateNoDowngrade .wotsSha3_256 .wotsSha3_256).isSome
  let downgradeOk12 := (validateNoDowngrade .wotsSha3_256 .hybridWotsUss).isSome
  let downgradeRej21 := (validateNoDowngrade .hybridWotsUss .wotsSha3_256).isNone
  let downgradeOk22 := (validateNoDowngrade .hybridWotsUss .hybridWotsUss).isSome
  -- 2. F-04: Multi-asset policy enforcement (initial_supply, PAUSABLE, ALLOWLIST_ONLY)
  let flagsB : AssetPolicyFlags :=
    { fixedCap := true, mintable := false, burnEnabled := false, allowlistOnly := true, pausable := true }
  let emptyL : MultiAssetLedger := { assets := fun _ => none }
  let overCapRej := (stepMultiAsset emptyL (.register 1 flagsB 500 501 10)).isNone
  let l1 := (stepMultiAsset emptyL (.register 1 flagsB 500 500 10)).getD emptyL
  let mintDisabledRej := (stepMultiAsset l1 (.mint 1 10 1)).isNone
  let unlistedRej := (stepMultiAsset l1 (.transfer 1 10 20 100)).isNone
  let l2 := (stepMultiAsset l1 (.setAllowlist 1 10 true)).getD l1
  let l3 := (stepMultiAsset l2 (.setAllowlist 1 20 true)).getD l2
  let listedOk := (stepMultiAsset l3 (.transfer 1 10 20 100)).isSome
  let l4 := (stepMultiAsset l3 (.setPaused 1 true)).getD l3
  let pausedRej := (stepMultiAsset l4 (.transfer 1 10 20 100)).isNone
  let l5 := (stepMultiAsset l4 (.setPaused 1 false)).getD l4
  let unpausedOk := (stepMultiAsset l5 (.transfer 1 10 20 100)).isSome
  -- 3. F-02 & F-05 & SLICE-A-01 & LOW-A01: Watermark pruning + cross-prune replay immunity +
  --    strict replay-mode mutual exclusion + DrainOnly recovery
  let nf101 : TeleportNullifier := { payloadId := 101, issuedSecs := 1000 }
  let nf102 : TeleportNullifier := { payloadId := 102, issuedSecs := 1000 }
  let nf103 : TeleportNullifier := { payloadId := 103, issuedSecs := 1100 }
  let nf104 : TeleportNullifier := { payloadId := 104, issuedSecs := 1700 }
  let nf105 : TeleportNullifier := { payloadId := 105, issuedSecs := 1700 }
  let nf106 : TeleportNullifier := { payloadId := 106, issuedSecs := 500 }
  let nf107 : TeleportNullifier := { payloadId := 107, issuedSecs := 1700 }
  let nf108 : TeleportNullifier := { payloadId := 108, issuedSecs := 2400 }
  let nf109 : TeleportNullifier := { payloadId := 109, issuedSecs := 1700 }
  let t0 : SubnetAssetTurnstile :=
    { subnetId := 7, assetId := 1, escrowedBalance := 0, grossDeposited := 0,
      grossWithdrawn := 0, cumRefunded := 0, maturitySecs := 60, retentionSecs := 600,
      minAcceptedSecs := 0, maxNullifiers := 2, status := .active,
      pendingExits := [], spentNullifiers := [], exitSeqWindow := OtsWindow.empty }
  let t1 := (t0.deposit 1000).getD t0
  let t2 := (t1.initiateExit nf101 1 1000).getD t1
  let prematureRej := (t2.finalizeExit nf101 1059).isNone
  let t3 := (t2.finalizeExit nf101 1060).getD t2
  let t4 := (t3.initiateExit nf102 1 1000).getD t3
  let t5 := (t4.finalizeExit nf102 1060).getD t4
  let fullDepRej := (t5.deposit 100).isNone
  let fullInitRej := (t5.initiateExit nf103 10 1100).isNone
  let seqOnHashFullRej := (t5.recordRefundSequenced 0 100).isNone
  let t7 := t5.pruneExpiredNullifiers 1601
  let prunedEmpty := t7.spentNullifiers.isEmpty
  let staleRej := (t7.initiateExit nf101 1 1000).isNone
  let forgedReplayRej := (t7.initiateExit nf101 1 1700).isNone
  let staleRefundRej := (t7.recordRefund nf106 10 500).isNone
  let t8 := t7.freeze
  let frozenDepRej := (t8.deposit 10).isNone
  let frozenInitRej := (t8.initiateExit nf104 10 1700).isNone
  let drainRefundOk := (t8.recordRefund nf105 400 1700).isSome
  let t9 := (t8.recordRefund nf105 400 1700).getD t8
  let drainSeqOnHashRej := (t9.recordRefundSequenced 1 598).isNone
  let drainRefund2Ok := (t9.recordRefund nf107 598 1700).isSome
  let t10 := (t9.recordRefund nf107 598 1700).getD t9
  let t11 := t10.pruneExpiredNullifiers 2301
  let drainOverdrawRej := (t11.recordRefund nf108 1 2400).isNone
  -- Separate Unset turnstile frozen into DrainOnly: recordRefundSequenced latches .sequenced
  -- and permanently rejects subsequent recordRefund!
  let ts0 := ((t0.deposit 500).getD t0).freeze
  let unsetDrainSeqOk := (ts0.recordRefundSequenced 0 200).isSome
  let ts1 := (ts0.recordRefundSequenced 0 200).getD ts0
  let unsetDrainHashAfterSeqRej := (ts1.recordRefund nf109 100 1700).isNone
  let ts2 := (ts1.recordRefundSequenced 1 300).getD ts1
  let unsetDrainFinalEscrowed := ts2.escrowedBalance
  [ "{" ++
      "\"case\":\"f01_cross_mode_framing\"," ++
      "\"bare_wots_preimage\":" ++ jsonNatList bareWots ++ "," ++
      "\"ctx_wots_preimage\":" ++ jsonNatList ctxWots ++ "," ++
      "\"bare_hybrid_preimage\":" ++ jsonNatList bareHybrid ++ "," ++
      "\"ctx_hybrid_preimage\":" ++ jsonNatList ctxHybrid ++ "," ++
      "\"cross_mode_disjoint\":" ++ jsonBool crossDisjoint ++ "," ++
      "\"downgrade_1_1_ok\":" ++ jsonBool downgradeOk11 ++ "," ++
      "\"downgrade_1_2_ok\":" ++ jsonBool downgradeOk12 ++ "," ++
      "\"downgrade_2_1_rej\":" ++ jsonBool downgradeRej21 ++ "," ++
      "\"downgrade_2_2_ok\":" ++ jsonBool downgradeOk22 ++
    "}",
    "{" ++
      "\"case\":\"f04_asset_policy_flags\"," ++
      "\"flags_bitmask\":" ++ toString flagsB.toBitmask ++ "," ++
      "\"over_cap_rejected\":" ++ jsonBool overCapRej ++ "," ++
      "\"mint_disabled_rejected\":" ++ jsonBool mintDisabledRej ++ "," ++
      "\"unlisted_rejected\":" ++ jsonBool unlistedRej ++ "," ++
      "\"listed_accepted\":" ++ jsonBool listedOk ++ "," ++
      "\"paused_rejected\":" ++ jsonBool pausedRej ++ "," ++
      "\"unpaused_accepted\":" ++ jsonBool unpausedOk ++
    "}",
    "{" ++
      "\"case\":\"f02_f05_turnstile_pruning_and_drain\"," ++
      "\"premature_rejected\":" ++ jsonBool prematureRej ++ "," ++
      "\"full_deposit_rejected\":" ++ jsonBool fullDepRej ++ "," ++
      "\"full_init_rejected\":" ++ jsonBool fullInitRej ++ "," ++
      "\"seq_refund_on_hash_full_rejected\":" ++ jsonBool seqOnHashFullRej ++ "," ++
      "\"pruned_empty\":" ++ jsonBool prunedEmpty ++ "," ++
      "\"min_accepted_secs\":" ++ toString t7.minAcceptedSecs ++ "," ++
      "\"stale_init_rejected\":" ++ jsonBool staleRej ++ "," ++
      "\"forged_replay_rejected\":" ++ jsonBool forgedReplayRej ++ "," ++
      "\"stale_refund_rejected\":" ++ jsonBool staleRefundRej ++ "," ++
      "\"frozen_deposit_rejected\":" ++ jsonBool frozenDepRej ++ "," ++
      "\"frozen_init_rejected\":" ++ jsonBool frozenInitRej ++ "," ++
      "\"drain_refund_ok\":" ++ jsonBool drainRefundOk ++ "," ++
      "\"drain_seq_on_hash_rejected\":" ++ jsonBool drainSeqOnHashRej ++ "," ++
      "\"drain_refund2_ok\":" ++ jsonBool drainRefund2Ok ++ "," ++
      "\"final_escrowed\":" ++ toString t10.escrowedBalance ++ "," ++
      "\"final_cum_refunded\":" ++ toString t10.cumRefunded ++ "," ++
      "\"drain_overdraw_rejected\":" ++ jsonBool drainOverdrawRej ++ "," ++
      "\"unset_drain_seq_ok\":" ++ jsonBool unsetDrainSeqOk ++ "," ++
      "\"unset_drain_hash_after_seq_rejected\":" ++ jsonBool unsetDrainHashAfterSeqRej ++ "," ++
      "\"unset_drain_final_escrowed\":" ++ toString unsetDrainFinalEscrowed ++
    "}" ]

/-- Generate complete canonical JSON conformance bundle distributed across all subsystems. -/
def generateConformanceJson (totalCount seed : Nat) : String :=
  let perSuite := Nat.max 12 ((totalCount + 6) / 7)
  let (fieldVecs, ifmaVecs, s1) := genFieldAndIfmaVectors perSuite seed
  let (supplyVecs, s2) := genSupplyVectors perSuite s1
  let (spdzVecs, s3) := genSpdzVectors perSuite s2
  let (bftVecs, s4) := genBftBgwVectors perSuite s3
  let (randVecs, s5) := genRandomnessVectors perSuite s4
  let (otsVecs, _) := genOtsVectors perSuite s5
  let waveFreezeVecs := genCommitGateWaveAndFreezeVectors
  let sovereignVecs := genSovereignModularVectors
  let actualTotal :=
    fieldVecs.length + ifmaVecs.length + supplyVecs.length + spdzVecs.length +
    bftVecs.length + randVecs.length + otsVecs.length + waveFreezeVecs.length +
    sovereignVecs.length
  "{" ++
    "\"schema_version\":1," ++
    "\"lean_toolchain\":" ++ jsonStr "leanprover/lean4:v4.35.0" ++ "," ++
    "\"seed\":" ++ toString seed ++ "," ++
    "\"requested_count\":" ++ toString totalCount ++ "," ++
    "\"total_vectors\":" ++ toString actualTotal ++ "," ++
    "\"field127\":[" ++ joinComma fieldVecs ++ "]," ++
    "\"ifma\":[" ++ joinComma ifmaVecs ++ "]," ++
    "\"supply_turnstile\":[" ++ joinComma supplyVecs ++ "]," ++
    "\"spdz_mac\":[" ++ joinComma spdzVecs ++ "]," ++
    "\"bft_bgw\":[" ++ joinComma bftVecs ++ "]," ++
    "\"certified_randomness\":[" ++ joinComma randVecs ++ "]," ++
    "\"commit_gate_ots\":[" ++ joinComma otsVecs ++ "]," ++
    "\"commit_gate_wave_freeze\":[" ++ joinComma waveFreezeVecs ++ "]," ++
    "\"sovereign_modular\":[" ++ joinComma sovereignVecs ++ "]" ++
  "}"

end VernamKernel.Conformance
