//! Vernam (VRNM) v4.0.0 End-to-End Cross-Subsystem Integration Tests.
//!
//! Verifies the complete unified v4.0 stack across all merged Phase 3B subsystems:
//! 1. All 6 compact fraud proofs (`state_validity`, `spdz_mpc`, `agent_capability`,
//!    `it_stream_channel`, `ots_session`, `fractal_wan_mesh`) bridged cleanly into `<= 4,096 B`
//!    `glass_break::UniversalFraudCert`.
//! 2. Glass-Break honest-minority `RecoveryCommitteePlan` bridged directly into
//!    `epoch_ratchet::EpochRatchetEngine::handover_spdz_committee` with exact balance preservation.
//! 3. Zero-copy `ots_session::SessionDelegationHeader` -> `agent_capability::SessionDelegationHeader`
//!    unification driving `ItStreamChannel` ticks & `ChannelDisputeProof` slashing.
//! 4. `FractalShardMesh` + `HomomorphicDeltaNetter` + `RsErasureDa (8,12)` + `ShardDynamicFeeMarket`
//!    (`1 vern` Express / `25 vern` Shielded floor, per-shard spam isolation, exact 20%/80% burn).
//! 5. Adaptive AGI Runtime (`.vca` v2 Express + Confidential SPDZ), `AntiMevDarkPoolBatch` (0 MEV),
//!    and `BlindComputeEscrow`.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use vernam_rs::address::{Network, VernamAddress};
use vernam_rs::agent_capability::{
    AgentCapabilityCert, CAP_DOMAIN_EXPRESS, CapabilityLedgerTracker,
    DelegatedAgentWallet, SessionDelegationHeader as AgentSessionHeader,
};
use vernam_rs::agi_runtime::{
    AgiIntentBundle, AgiOp, AgiProgram, AgiRuntime, AgiRuntimeError, AgiSchema, IntentLeg,
    ObjectOwner,
};
use vernam_rs::blind_compute_escrow::{BlindComputeEscrow, EscrowState};
use vernam_rs::epoch_ratchet::EpochRatchetEngine;
use vernam_rs::field::{add_mod, random_nonzero_field_elem};
use vernam_rs::fractal_wan_mesh::{
    FractalShardMesh, HomomorphicDeltaNetter, RsErasureDa, ShardDeltaFraudProof,
};
use vernam_rs::glass_break::{
    ChannelAnchorRecord, MAX_UNIVERSAL_FRAUD_CERT_BYTES,
    UniversalFraudCert, UniversalFraudKind, UniversalFraudVerifyContext,
    shard_delta_sign_bytes, unilateral_close_claim_sign_bytes,
};
use vernam_rs::it_stream_channel::ItStreamChannel;
use vernam_rs::ots_session::{
    CompactFastTx, HotSessionOtsTree, SessionCapTracker, SessionDelegationCert,
    SessionDelegationHeader, SessionLane,
};
use vernam_rs::ots_sig::{OtsMerkleTree, OtsSecretSeed};
use vernam_rs::ots_wal::OtsKeystoreWal;
use vernam_rs::protocol_bridge::{
    Sha3StateHash256, UnifiedTxAuthVerifier, bridge_capability_breach_to_universal_cert,
    bridge_channel_dispute_to_universal_cert, bridge_delegation_breach_to_universal_cert,
    bridge_shard_delta_fraud_to_universal_cert, bridge_spdz_blame_to_universal_cert,
    bridge_state_fraud_to_universal_cert, handover_spdz_for_glass_break_plan,
};
use vernam_rs::safety_finality::SubjectiveCheckpoint;
use vernam_rs::spdz_mpc::{
    BlameCertificate, CheaterReason, ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzProtocolEngine,
};
use vernam_rs::spdz_simd_batch::{AntiMevDarkPoolBatch, OrderSide};
use vernam_rs::state_validity::{DeterministicStateEngine, TxKind, ValidatedTx};
use vernam_rs::tokenomics::{
    FeeLane, MAX_SUPPLY, SHARD_MAX_FEE_MULTIPLIER, ShardDynamicFeeMarket,
};

static V4_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = V4_SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!(
        "vernam_v4_e2e_{label}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).expect("create v4 test temp dir");
    p
}

#[test]
fn test_v4_all_compact_fraud_proofs_bridge_to_universal_cert_under_4096b() {
    let tmp = fresh_temp_dir("fraud_bridges");
    let chain_id = Network::Mainnet.chain_id();

    // Register validator keys for C-06 cryptographic offender binding across all 6 fraud kinds!
    let mut auth = vernam_rs::safety_finality::ValidatorAuthRegistry::new();
    let mut vkeys = std::collections::BTreeMap::new();
    for vid in 0..=15u64 {
        let mut seed = [0u8; 32];
        seed[0] = (vid + 1) as u8;
        let k = vernam_rs::safety_finality::HashOtsValidatorKey::from_seed_with_height(vid, seed, 4);
        auth.register_public_key(k.public_key());
        vkeys.insert(vid, k);
    }

    // 1. StateFraudProof -> UniversalFraudCert (C-06: offender-signed SFAQ envelope)
    let state_eng = DeterministicStateEngine::<Sha3StateHash256>::genesis();
    let pub_tx_v = UnifiedTxAuthVerifier::public_ots(chain_id, 1);
    let mut bad_hdr = state_eng.tip_header().clone();
    bad_hdr.prev_block_hash = state_eng.tip_header().header_hash::<Sha3StateHash256>();
    bad_hdr.height = 1;
    bad_hdr.supply.total_minted = MAX_SUPPLY + 1;
    bad_hdr.supply.circulating_supply = MAX_SUPPLY + 1;
    bad_hdr.supply.liquid_supply = MAX_SUPPLY + 1;
    let bad_mint = ValidatedTx {
        kind: TxKind::MintSubsidy,
        sender_addr: [0u8; 32],
        recipient_addr: [0x11u8; 32],
        amount: MAX_SUPPLY + 1,
        fee_burn: 0,
        ots_leaf_index: 0,
        auth_payload: Vec::new(),
    };
    let state_fp = state_eng
        .audit_proposed_block(&bad_hdr, &[bad_mint], &pub_tx_v)
        .expect_err("over-mint emits StateFraudProof");
    let offending_bft_hdr = vernam_rs::safety_finality::BlockHeader {
        shard_id: 0,
        height: 1,
        epoch: bad_hdr.epoch,
        view: 0,
        proposer_id: 0,
        prev_header_hash: vernam_rs::safety_finality::GENESIS_HEADER_HASH,
        tx_root: bad_hdr.tx_root,
        state_root: bad_hdr.consensus_state_root(),
        validator_set_root: [0x20u8; 32],
        nullifier_root: bad_hdr.nullifier_root,
        total_minted: bad_hdr.supply.total_minted,
        total_burned: bad_hdr.supply.total_burned,
        circulating_supply: bad_hdr.supply.circulating_supply,
        timestamp_secs: 1,
    };
    let sf_msg = offending_bft_hdr.vote_sign_bytes(vernam_rs::safety_finality::VotePhase::Commit);
    let sf_sigs = vec![
        vkeys[&0].sign_message(&sf_msg),
        vkeys[&1].sign_message(&sf_msg),
    ];
    let c1 = bridge_state_fraud_to_universal_cert(
        &state_fp,
        None,
        &offending_bft_hdr,
        vernam_rs::safety_finality::VotePhase::Commit,
        chain_id,
        &sf_sigs,
        &auth,
        None,
    )
    .unwrap();
    let b1 = c1.to_bytes().unwrap();
    assert!(b1.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b1).unwrap(), c1);
    assert!(c1.verify(&auth).is_ok());
    // C-06 adversarial check: swapping in an unauthenticated honest offender MUST fail!
    let mut c1_forged = c1.clone();
    c1_forged.offenders.push(2);
    assert!(c1_forged.verify(&auth).is_err());

    // 2. SPDZ BlameCertificate -> UniversalFraudCert (C-03/H-25: pre-committed BDOZ keys + culprit pre-opening sig!)
    let spdz_k = 0x1122_3344_5566_7789u128;
    let spdz_s = 0x99AA_BBCC_DDEE_FF01u128;
    let spdz_x = 123u128;
    let spdz_rho = [0x5Au8; 16];
    let spdz_bad_tag = vernam_rs::field::add_mod(
        vernam_rs::field::add_mod(vernam_rs::field::mul_mod(spdz_k, spdz_x), spdz_s),
        1,
    );
    let spdz_ctx = [0xBB; 32];
    let blame = BlameCertificate::new(
        99,
        Some(3),
        Some(0),
        CheaterReason::PairwiseItMacMismatch,
        vernam_rs::state_validity::encode_verifiable_spdz_bdoz_blame_transcript(
            spdz_ctx,
            10,
            spdz_rho,
            spdz_k,
            spdz_s,
            spdz_x,
            spdz_bad_tag,
        ),
    );
    let committee_map = [10u64, 11, 12, 13];
    let mut bdoz_commits = std::collections::BTreeMap::new();
    bdoz_commits.insert(
        (99u64, 10u64, 13u64),
        vernam_rs::state_validity::compute_bdoz_key_commitment_scoped(
            chain_id,
            2,
            5,
            99,
            10,
            13,
            spdz_k,
            spdz_s,
            &spdz_rho,
        ),
    );
    let spdz_msg = vernam_rs::state_validity::spdz_blame_culprit_sign_bytes_scoped(
        chain_id,
        2,
        5,
        &spdz_ctx,
        99,
        13,
        &blame.transcript_bytes,
    )
    .unwrap();
    let spdz_sig = vkeys[&13].sign_message(&spdz_msg);
    let c2 = bridge_spdz_blame_to_universal_cert(
        &blame,
        chain_id,
        2,
        5,
        &committee_map,
        &spdz_sig,
        &auth,
        Some(&bdoz_commits),
    )
    .unwrap();
    let b2 = c2.to_bytes().unwrap();
    assert_eq!(c2.kind, UniversalFraudKind::SpdzBlame);
    assert_eq!(c2.offenders, vec![13]);
    assert!(b2.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b2).unwrap(), c2);
    // C-03: Must fail without pre-committed BDOZ keys and pass with registered commitment context!
    assert!(c2.verify(&auth).is_err());
    let ctx_spdz = UniversalFraudVerifyContext {
        chain_id,
        bdoz_key_commitments: Some(&bdoz_commits),
        ..Default::default()
    };
    assert!(c2.verify_with_context(&auth, &ctx_spdz).is_ok());

    // 3. Agent CapabilityBreachProof -> UniversalFraudCert (M-02/H-25: verified against registered cert!)
    let owner_seed = OtsSecretSeed::from_parts([0x11u8; 32], [0x22u8; 32]);
    let owner_tree = OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
    let agent_seed = OtsSecretSeed::from_parts([0x33u8; 32], [0x44u8; 32]);
    let agent_tree = OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
    let vendor = [0xAAu8; 32];
    let attacker = [0xEEu8; 32];
    let cap_cert = AgentCapabilityCert::issue_signed(
        &owner_tree,
        &owner_seed,
        0,
        agent_tree.public_key(),
        chain_id,
        4,
        1,
        10,
        1_000,
        400,
        600,
        CAP_DOMAIN_EXPRESS,
        vec![vendor],
        1,
    )
    .unwrap();
    let mut cap_tracker = CapabilityLedgerTracker::new(chain_id);
    cap_tracker.register_cert(cap_cert.clone()).unwrap();
    let mut wallet = DelegatedAgentWallet::new(cap_cert.clone(), agent_seed, agent_tree).unwrap();
    let bad_recip_req = wallet
        .sign_spend(2, CAP_DOMAIN_EXPRESS, attacker, 100, [1u8; 32])
        .unwrap();
    let recip_breach = cap_tracker.authorize_and_record_spend(&bad_recip_req, 2).unwrap_err();
    assert!(!recip_breach.verify_stateless());
    assert!(recip_breach.verify_with_cert(&cap_cert, &bad_recip_req, chain_id));
    let bad_domain_req = wallet
        .sign_spend(2, vernam_rs::agent_capability::CAP_DOMAIN_SHIELDED, vendor, 100, [2u8; 32])
        .unwrap();
    let cap_breach = cap_tracker.authorize_and_record_spend(&bad_domain_req, 2).unwrap_err();
    let mut reg_caps = std::collections::BTreeMap::new();
    reg_caps.insert(cap_cert.cert_id, (9u64, cap_cert.clone()));
    let c3 = bridge_capability_breach_to_universal_cert(
        &cap_breach,
        &cap_cert,
        &bad_domain_req,
        9,
        &reg_caps,
        chain_id,
        2,
    )
    .unwrap();
    let b3 = c3.to_bytes().unwrap();
    assert_eq!(c3.kind, UniversalFraudKind::DelegationCapBreach);
    assert!(b3.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b3).unwrap(), c3);
    // M-02: Must fail without registered_cap_certs and pass with registered cert context!
    assert!(c3.verify(&auth).is_err());
    let ctx_cap = UniversalFraudVerifyContext {
        chain_id,
        registered_cap_certs: Some(&reg_caps),
        ..Default::default()
    };
    assert!(c3.verify_with_context(&auth, &ctx_cap).is_ok());

    // 4. ItStreamChannel ChannelDisputeProof -> UniversalFraudCert (H-25: payer's original unilateral-close claim sig!)
    let ots_hdr = SessionDelegationHeader::new(
        chain_id,
        3,
        1,
        50,
        1_000_000,
        10_000,
        SessionLane::ItStreamChannel,
        VernamAddress::from_bytes([0x10u8; 32]),
        [0x20u8; 32],
    )
    .unwrap();
    let agent_hdr: AgentSessionHeader = (&ots_hdr).into();
    assert_eq!(agent_hdr.shard_id, 3);
    assert_eq!(agent_hdr.max_spend_cap, 1_000_000);
    let mut ch = ItStreamChannel::open(
        55,
        agent_hdr,
        5,
        [0x20u8; 32],
        [0x10u8; 32],
        500_000,
        100_000,
        64,
    )
    .unwrap();
    let tk1 = ch.emit_tick(5, 1, 100).unwrap();
    ch.accept_tick(5, tk1).unwrap();
    let tk2 = ch.emit_tick(5, 2, 500).unwrap();
    ch.accept_tick(5, tk2).unwrap();
    let stale_claim = ch.initiate_unilateral_close(5, tk1, 1).unwrap();
    let (dispute, _settle) = ch.contest_stale_close(stale_claim).unwrap();
    let anchor = ChannelAnchorRecord {
        channel_id: dispute.channel_id,
        expected_r: dispute.revealed_r,
        payer_hash_anchor: dispute.payer_hash_anchor,
        counterparty_id: 7,
    };
    let disp_msg = unilateral_close_claim_sign_bytes(
        3,
        dispute.channel_id,
        dispute.stale_seq,
        dispute.stale_cumulative,
    );
    let disp_sig = vkeys[&7].sign_message(&disp_msg);
    let c4 = bridge_channel_dispute_to_universal_cert(&dispute, &anchor, 3, 2, &disp_sig, &auth)
        .unwrap();
    let b4 = c4.to_bytes().unwrap();
    assert!(b4.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b4).unwrap(), c4);
    // C-06: ChannelDispute MUST fail without on-chain anchor and PASS with registered anchor!
    assert!(c4.verify(&auth).is_err());
    let mut anchors = std::collections::BTreeMap::new();
    anchors.insert(anchor.channel_id, anchor);
    let ctx_ch = UniversalFraudVerifyContext {
        chain_id,
        channel_anchors: Some(&anchors),
        ..Default::default()
    };
    assert!(c4.verify_with_context(&auth, &ctx_ch).is_ok());

    // 5. OTS DelegationCapBreachProof -> UniversalFraudCert (H-25: self-authenticating DCBQ!)
    let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
        tmp.join("cold"),
        OtsSecretSeed::from_master_seed(&[0x77u8; 32]),
        Network::Mainnet,
        4,
        None,
        0,
    )
    .unwrap();
    let mut d_hot = HotSessionOtsTree::from_seed([0xCCu8; 32]);
    let d_hdr = SessionDelegationHeader::new(
        chain_id,
        7,
        1,
        10,
        50_000,
        100,
        SessionLane::Express,
        ks.address(),
        d_hot.session_key_root(),
    )
    .unwrap()
    .with_owner_account_idx(1);
    let d_cert = SessionDelegationCert::sign_offline(&mut ks, d_hdr, None).unwrap();
    let mut d_tracker = SessionCapTracker::from_verified_cert(&d_cert);
    let over_tx = CompactFastTx::new(1, 2, 60_000, 1, 0).unwrap();
    let over_tx_bytes = over_tx.to_bytes();
    let over_sig = d_hot
        .sign_spend(
            &d_cert.cert_id(),
            SessionLane::Express,
            7,
            5,
            over_tx.amount,
            1,
            &over_tx_bytes,
        )
        .unwrap();
    let d_breach = d_tracker
        .check_and_record_spend(7, 5, over_tx.amount, 1, &over_tx_bytes, &over_sig)
        .unwrap_err()
        .into_breach()
        .unwrap();
    // M-04/M-20: Must bind offenders to registered (cert_id -> owner_vid) in context!
    let mut reg_sess = std::collections::BTreeMap::new();
    reg_sess.insert(d_cert.cert_id(), 4u64);
    let c5 = bridge_delegation_breach_to_universal_cert(&d_breach, 4, &reg_sess, 5).unwrap();
    let b5 = c5.to_bytes().unwrap();
    assert_eq!(c5.kind, UniversalFraudKind::DelegationCapBreach);
    assert!(b5.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b5).unwrap(), c5);
    let ctx_sess = UniversalFraudVerifyContext {
        chain_id,
        registered_session_certs: Some(&reg_sess),
        ..Default::default()
    };
    assert!(c5.verify_with_context(&auth, &ctx_sess).is_ok());

    // 6. FractalShardMesh ShardDeltaFraudProof -> UniversalFraudCert (C-05/C-06/C-28: offender-signed SDFQ!)
    let bad_deltas = vec![
        vernam_rs::fractal_wan_mesh::AccountNetDelta {
            account_id: 1,
            net_delta: 500,
        },
        vernam_rs::fractal_wan_mesh::AccountNetDelta {
            account_id: 2,
            net_delta: -400, // +100 supply inflation!
        },
    ];
    let bad_digest = HomomorphicDeltaNetter::compute_deltas_digest(&bad_deltas);
    let bad_state_root = HomomorphicDeltaNetter::compute_state_commit(&[0u8; 32], &bad_digest);
    let bad_shard_hdr = vernam_rs::fractal_wan_mesh::ShardCheckpointHeader {
        shard_id: 7,
        flags: 1,
        tx_count: 2,
        epoch: 12,
        net_delta_count: 2,
        da_k: 8,
        da_n: 12,
        prev_root: [0u8; 32],
        new_root: bad_state_root,
        delta_cw_digest: bad_digest,
        rlc_proof_tag: [0u8; 16],
        da_root: [0u8; 32],
        supply_zero_tag: [0u8; 8],
    };
    let derived_gamma = vernam_rs::fractal_wan_mesh::derive_shard_rlc_gamma(&bad_shard_hdr);
    let shard_fp = ShardDeltaFraudProof {
        bad_header: bad_shard_hdr,
        claimed_supply_sum_mod_p: 100,
        sample_deltas: bad_deltas,
        merkle_sum_proof: None,
    };
    let sd_msg = shard_delta_sign_bytes(7, 12, &shard_fp.bad_header.to_bytes());
    let sd_sigs = vec![
        vkeys[&10].sign_message(&sd_msg),
        vkeys[&11].sign_message(&sd_msg),
    ];
    let c6 = bridge_shard_delta_fraud_to_universal_cert(&shard_fp, derived_gamma, &sd_sigs, &auth)
        .unwrap();
    let b6 = c6.to_bytes().unwrap();
    assert_eq!(c6.kind, UniversalFraudKind::ShardDeltaFraud);
    assert!(b6.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b6).unwrap(), c6);
    assert!(c6.verify(&auth).is_ok());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v4_glass_break_plan_to_epoch_ratchet_spdz_handover() {
    let commit = ItCwCommitmentScheme::new_random();
    let old_cfg = SpdzCommitteeConfig::default_for_parties(10).unwrap();
    let old_engine = SpdzProtocolEngine::new(old_cfg).unwrap();
    let old_slots = vec![
        EpochRatchetEngine::deal_epoch_bound_slot(10, &old_engine, 42_000_000).unwrap(),
        EpochRatchetEngine::deal_epoch_bound_slot(10, &old_engine, 9_999_999).unwrap(),
    ];

    // Simulate a 90% cartel Glass-Break recovery on shard 3, epoch 10 -> 11, shrinking 10 -> 5
    // honest survivors+standby via an activated GlassBreakCoordinator (R12 C-03).
    let mut auth = vernam_rs::safety_finality::ValidatorAuthRegistry::new();
    let mut vkeys = std::collections::BTreeMap::new();
    for vid in 0..=13u64 {
        let mut seed = [0u8; 32];
        seed[0] = (vid + 1) as u8;
        let k = vernam_rs::safety_finality::HashOtsValidatorKey::from_seed_with_height(vid, seed, 4);
        auth.register_public_key(k.public_key());
        vkeys.insert(vid, k);
    }

    let safe_cp = SubjectiveCheckpoint {
        height: 100,
        header_hash: [0x5Au8; 32],
        state_root: [0x11u8; 32],
        validator_set_root: [0x22u8; 32],
    };
    let mut gb = vernam_rs::glass_break::GlassBreakCoordinator::new(
        3,
        10,
        (0..10u64).collect(),
        safe_cp,
        vernam_rs::dynamic_quorum::QuorumDiversityPolicy::default(),
    )
    .expect("create GlassBreakCoordinator");
    let mut tok = vernam_rs::tokenomics::TokenomicsEngine::with_defaults();
    for vid in 0..10u64 {
        tok.register_genesis_validator(vid).unwrap();
    }

    let h_a = vernam_rs::safety_finality::BlockHeader {
        shard_id: 3,
        height: 101,
        epoch: 10,
        view: 0,
        proposer_id: 0,
        prev_header_hash: [0x5Au8; 32],
        tx_root: [0xA1u8; 32],
        state_root: [0x11u8; 32],
        validator_set_root: [0x22u8; 32],
        nullifier_root: [0x33u8; 32],
        total_minted: 0,
        total_burned: 0,
        circulating_supply: 0,
        timestamp_secs: 1000,
    };
    let mut h_b = h_a.clone();
    h_b.tx_root = [0xB1u8; 32];
    let msg_a = h_a.vote_sign_bytes(vernam_rs::safety_finality::VotePhase::Commit);
    let msg_b = h_b.vote_sign_bytes(vernam_rs::safety_finality::VotePhase::Commit);
    for evil in 0..9u64 {
        let eq = vernam_rs::safety_finality::EquivocationProof {
            validator_id: evil,
            height: 101,
            view_a: 0,
            view_b: 0,
            phase: vernam_rs::safety_finality::VotePhase::Commit,
            phase_b: None,
            sig_a: vkeys[&evil].sign_message(&msg_a),
            header_a: h_a.clone(),
            sig_b: vkeys[&evil].sign_message(&msg_b),
            header_b: h_b.clone(),
        };
        let cert = UniversalFraudCert::from_verified_equivocation(3, &eq, &auth)
            .expect("verified equivocation cert");
        gb.ingest_fraud_cert(cert, &auth, &mut tok)
            .expect("ingest cartel equivocation cert");
    }
    assert!(gb.is_frozen(), "9/10 equivocators (> f) must freeze GlassBreakCoordinator");

    let candidates: Vec<vernam_rs::glass_break::RecoveryCandidate> = (9..=13u64)
        .map(|vid| vernam_rs::glass_break::RecoveryCandidate {
            validator_id: vid,
            was_honest_core_survivor: vid == 9,
            verified_pop_epochs: 10,
            diversity: vernam_rs::dynamic_quorum::QuorumDiversityProfile {
                os_family: (vid - 9) as u8,
                cpu_isa: (vid - 9) as u8,
                compiler_lineage: (vid - 9) as u8,
                asn: 64_800 + vid as u32,
                geo_cell_id: vid as u16,
            },
        })
        .collect();
    let plan = gb
        .propose_reconstitution(&candidates, 5)
        .expect("propose 5-member honest reconstitution plan");
    assert_eq!(plan.reconstituted_committee.len(), 5);

    // Sign RecoveryGenesisHeader with >= 2f_new + 1 (4 of 5) reconstituted honest validators (M-10).
    let mut rec_hdr = plan.build_genesis_header();
    let rec_msg = rec_hdr.sign_bytes();
    for &vid in &plan.reconstituted_committee[..4] {
        rec_hdr.signatures.push(vkeys[&vid].sign_message(&rec_msg));
    }
    let activated = gb
        .activate_recovery(rec_hdr, &auth)
        .expect("activate Glass-Break recovery");

    let mut ratchet = EpochRatchetEngine::new(10);
    let handed = handover_spdz_for_glass_break_plan(
        &gb,
        &mut ratchet,
        &plan,
        &activated,
        &auth,
        5000,
        old_engine,
        old_slots,
        &commit,
    )
    .expect("SPDZ committee handover from verified Glass-Break RecoveryGenesisHeader");

    assert_eq!(handed.receipt.old_num_parties, 10);
    assert_eq!(handed.receipt.new_num_parties, 5);
    assert!(handed.receipt.blinded_mac_verified);
    assert_eq!(
        EpochRatchetEngine::verify_epoch_bound_slot(5001, 11, &handed.engine, &handed.slots[0], &commit).unwrap(),
        42_000_000
    );
    assert_eq!(
        EpochRatchetEngine::verify_epoch_bound_slot(5002, 11, &handed.engine, &handed.slots[1], &commit).unwrap(),
        9_999_999
    );
}

#[test]
fn test_v4_fractal_mesh_rs_da_and_per_shard_1_vern_fee_market() {
    // 1. FractalShardMesh + HomomorphicDeltaNetter + RsErasureDa (8, 12) exact recovery.
    // B-01/B-02: Honest 3x proposer fanout + client ingress + full RsErasureDa shred DAS accounting:
    // 1,000,000 TPS/shard across 1,024 shards honestly exceeds even a 10 Gbps NIC, whereas a
    // 16-shard / 10k TPS/shard deployment fits comfortably inside a 1 Gbps commodity VPS NIC.
    let mesh = FractalShardMesh::new(1_024, 8, 12).unwrap();
    let budget = mesh.evaluate_wan_budget(1_000_000.0, 48.0);
    assert!(budget.projected_global_wan_tps >= 1_000_000_000.0);
    assert!(budget.das_sampling_mbps > 10_000.0);
    assert!(!budget.fits_1gbps_commodity_vps);
    assert!(!budget.fits_10gbps_datacenter_nic);

    let mesh_1g = FractalShardMesh::new(16, 8, 12).unwrap();
    let budget_1g = mesh_1g.evaluate_wan_budget(10_000.0, 48.0);
    assert!(budget_1g.fits_1gbps_commodity_vps);

    let da = RsErasureDa::new(8, 12).unwrap();
    let data = b"Vernam v4.0 Fractal WAN Reed-Solomon Data Availability Shred Payload!".repeat(8);
    let (shreds, root) = da.try_encode_bytes_merkle(&data).unwrap();
    // Drop 4 of 12 shreds -> exact Lagrange reconstruction from remaining 8!
    let recovered = da.decode_bytes_verified(&shreds[4..12], &root).unwrap();
    assert_eq!(&recovered[..data.len()], data.as_slice());

    // 2. Per-Shard Dynamic 1-Vern Micro-Fee Market: spam on Shard 7 leaves Shard 0 at 1 vern!
    let mut fees = ShardDynamicFeeMarket::new();
    assert_eq!(fees.quote_fee(0, FeeLane::Express), 1);
    assert_eq!(fees.quote_fee(0, FeeLane::Shielded), 25);
    for _ in 0..10 {
        fees.update_shard_utilization(7, 9_900);
    }
    assert_eq!(fees.quote_fee(7, FeeLane::Express), SHARD_MAX_FEE_MULTIPLIER);
    assert_eq!(fees.quote_fee(0, FeeLane::Express), 1);
    let rcpt = fees.collect_shard_fee(7, FeeLane::Express);
    assert_eq!(rcpt.burned_vern + rcpt.validator_reward_vern, rcpt.total_fee_vern);
    assert_eq!(rcpt.burned_vern, rcpt.total_fee_vern / 5);
}

#[test]
fn test_v4_agi_runtime_dark_pool_and_blind_compute_escrow_integration() {
    let commit = ItCwCommitmentScheme::new_random();
    let spdz = SpdzProtocolEngine::new(SpdzCommitteeConfig::default_for_parties(8).unwrap()).unwrap();

    // 1. Anti-MEV Dark-Pool: order-independent clearing price & tamper abort.
    let grid = vec![90, 95, 100, 105, 110];
    let mut b1 = AntiMevDarkPoolBatch::new(1, grid.clone()).unwrap();
    let mut b2 = AntiMevDarkPoolBatch::new(1, grid.clone()).unwrap();
    let specs = [
        ([1u8; 32], OrderSide::Buy, 3usize, 100u64),
        ([2u8; 32], OrderSide::Buy, 2, 60),
        ([3u8; 32], OrderSide::Sell, 1, 90),
        ([4u8; 32], OrderSide::Sell, 2, 50),
    ];
    for &(tid, side, lvl, qty) in &specs {
        b1.submit_blind_order(
            AntiMevDarkPoolBatch::encrypt_order(&spdz, tid, side, lvl, qty, grid.len()).unwrap(),
        )
        .unwrap();
    }
    for &(tid, side, lvl, qty) in specs.iter().rev() {
        b2.submit_blind_order(
            AntiMevDarkPoolBatch::encrypt_order(&spdz, tid, side, lvl, qty, grid.len()).unwrap(),
        )
        .unwrap();
    }
    let r1 = b1.seal_and_clear(100, &spdz, &commit).unwrap();
    let r2 = b2.seal_and_clear(200, &spdz, &commit).unwrap();
    assert_eq!(r1, r2);
    assert_eq!(r1.clearing_price, 100);
    assert_eq!(r1.matched_volume, 140);

    // 2. BlindComputeEscrow: valid confidential inference -> atomic release; bogus -> 100% refund.
    let enc_x: Vec<_> = [4u128, 6].iter().map(|&v| spdz.deal_secret(v).unwrap()).collect();
    let enc_w: Vec<_> = [5u128, 7].iter().map(|&v| spdz.deal_secret(v).unwrap()).collect();
    let bias = spdz.deal_secret(3).unwrap(); // 4*5 + 6*7 + 3 = 65
    let make_triples = |base: u64| {
        (0..5u64)
            .map(|i| {
                let p = spdz.generate_beaver_triple().unwrap();
                let s = spdz.generate_beaver_triple().unwrap();
                spdz.sacrifice_verify_triple(base + i * 10, p, s, random_nonzero_field_elem(), &commit)
                    .unwrap()
            })
            .collect::<Vec<_>>()
    };
    let mut esc_ok = BlindComputeEscrow::lock_verified(
        1,
        299,
        [1; 32],
        [2; 32],
        10_000,
        100,
        enc_x.clone(),
        enc_w.clone(),
        bias.clone(),
        &spdz,
        &commit,
    )
    .unwrap();
    let settled = esc_ok
        .execute_and_settle(
            &[2; 32],
            300,
            50,
            &spdz,
            &enc_w,
            &bias,
            spdz.deal_secret(65).unwrap(),
            make_triples(400),
            &commit,
        )
        .unwrap();
    assert_eq!(settled.state, EscrowState::ReleasedToProvider);
    assert_eq!(settled.provider_payout, 10_000);

    let mut esc_bad = BlindComputeEscrow::lock_verified(
        2,
        499,
        [1; 32],
        [2; 32],
        10_000,
        100,
        enc_x,
        enc_w.clone(),
        bias.clone(),
        &spdz,
        &commit,
    )
    .unwrap();
    let refunded = esc_bad
        .execute_and_settle(
            &[2; 32],
            500,
            50,
            &spdz,
            &enc_w,
            &bias,
            spdz.deal_secret(66).unwrap(),
            make_triples(600),
            &commit,
        )
        .unwrap();
    assert_eq!(refunded.state, EscrowState::RefundedInvalidCompute);
    assert_eq!(refunded.buyer_refund, 10_000);

    // 3. AgiRuntime atomic rollback on slippage guard failure + SPDZ VM tamper detection.
    let mut rt = AgiRuntime::new();
    let treasury_seed = OtsSecretSeed::from_parts([0x51u8; 32], [0x52u8; 32]);
    let treasury_tree =
        OtsMerkleTree::from_seed(&treasury_seed, treasury_seed.derive_pub_seed(), 4).unwrap();
    let treasury = treasury_tree.public_key().root;
    let agent = [2u8; 32];
    rt.credit_account(treasury, 50_000);
    let schema = AgiSchema::define("Vault", vec!["val".into()], true).unwrap();
    let sid = rt.register_schema(schema);
    let prog = AgiProgram::compile_and_verify(
        "mul_conf",
        sid,
        100,
        vec![
            AgiOp::LoadInput { dst: 1, input_idx: 0 },
            AgiOp::LoadField { dst: 2, field_idx: 0 },
            AgiOp::Mul { dst: 0, a: 1, b: 2 },
            AgiOp::Halt,
        ],
    )
    .unwrap();
    rt.deploy_program(prog.clone()).unwrap();
    let mut fields = vec![spdz.deal_secret(9).unwrap()];
    let inputs = vec![spdz.deal_secret(11).unwrap()];
    let ok_rcpt = rt
        .execute_confidential_spdz_for_schema(
            700,
            &spdz,
            &prog,
            &fields,
            &inputs,
            vec![make_triples(800).remove(0)],
            &commit,
        )
        .unwrap();
    assert_eq!(spdz.open_and_mac_check(701, &ok_rcpt.output_reg0, &commit).unwrap(), 99);

    // Tamper 1 vern on share -> immediate BlameCertificate abort!
    fields[0].shares_mut()[0].value = add_mod(fields[0].shares()[0].value, 1);
    assert!(matches!(
        rt.execute_confidential_spdz_for_schema(
            702,
            &spdz,
            &prog,
            &fields,
            &inputs,
            vec![make_triples(900).remove(0)],
            &commit,
        ),
        Err(AgiRuntimeError::Blame(_))
    ));

    // Express atomic bundle rollback check.
    let bad_bundle = AgiIntentBundle {
        bundle_id: 9,
        legs: vec![
            IntentLeg::CreateObject {
                creator: treasury,
                object_id: 1,
                schema_id: sid,
                owner: ObjectOwner::Address(treasury),
                initial_fields: vec![10],
                fund_escrow_vern: 1_000,
            },
            IntentLeg::AssertMinBalance {
                account: agent,
                min_balance: 500,
            },
        ],
    };
    let bad_auth = vernam_rs::agi_runtime::BundleAuth::new().with_principal_sig(
        vernam_rs::agi_runtime::PrincipalBundleSig::sign(
            &treasury_tree,
            &treasury_seed,
            0,
            rt.chain_id(),
            &bad_bundle,
        )
        .unwrap(),
    );
    assert!(matches!(
        rt.execute_intent_bundle(&bad_bundle, &bad_auth),
        Err(AgiRuntimeError::SlippageGuardFailed { .. })
    ));
    assert_eq!(rt.balance_of(&treasury), 50_000);
}

#[test]
fn test_4node_sync_offline_restart_partition_recovery() {
    use std::collections::BTreeSet;
    use std::thread;
    use std::time::{Duration, Instant};
    use vernam_rs::p2p_node::{
        BlockSealKey, P2pNode, P2pNodeConfig, P2pTx, http_get, http_post_json,
    };

    let tmp_root = std::env::temp_dir().join(format!(
        "vernam_4node_resilience_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_root);
    fs::create_dir_all(&tmp_root).unwrap();

    let cluster_key = BlockSealKey::generate();
    let dirs: Vec<_> = (0..4)
        .map(|i| tmp_root.join(format!("node{i}")))
        .collect();

    // 1. Start 4 independent live-TCP P2P validator nodes with on-disk persistence (peers.json + blocks.json).
    let n0 = P2pNode::bind(P2pNodeConfig {
        node_id: 0,
        bind_addr: "127.0.0.1:0".into(),
        advertise_addr: "127.0.0.1:0".into(),
        seeds: Vec::new(),
        gossip_interval_ms: 80,
        cluster_seal_key: Some(cluster_key.clone()),
    })
    .unwrap();
    n0.enable_persistence(dirs[0].clone()).unwrap();
    let addr0 = n0.advertise_addr();
    n0.start().unwrap();

    let mut peers = vec![n0];
    let mut addrs = vec![addr0.clone()];
    for i in 1..4u64 {
        let node = P2pNode::bind(P2pNodeConfig {
            node_id: i,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: "127.0.0.1:0".into(),
            seeds: vec![addr0.clone()],
            gossip_interval_ms: 80,
            cluster_seal_key: Some(cluster_key.clone()),
        })
        .unwrap();
        node.enable_persistence(dirs[i as usize].clone()).unwrap();
        let a = node.advertise_addr();
        node.start().unwrap();
        addrs.push(a);
        peers.push(node);
    }

    // Wait for full 4-node mesh convergence over live TCP (including active PEX!).
    let wait_until = |cond: &dyn Fn() -> bool, msg: &str| {
        let deadline = Instant::now() + Duration::from_secs(8);
        while Instant::now() < deadline {
            if cond() {
                return;
            }
            thread::sleep(Duration::from_millis(30));
        }
        panic!("timeout waiting for: {msg}");
    };

    wait_until(
        &|| {
            peers
                .iter()
                .all(|n| n.state().lock().unwrap().healthy_peer_count() >= 3)
        },
        "4-node full mesh discovery",
    );

    // Verify peers.json persisted on disk for every node!
    for d in &dirs {
        assert!(d.join("peers.json").exists(), "peers.json must persist at {}", d.display());
    }

    // Fund account 1 on node 0 -> ALL 4 nodes sync to height 1 with identical tip_tag & balance!
    let (st, _) = http_post_json(&addrs[0], "/faucet", r#"{"account_id":1,"amount":5000}"#).unwrap();
    assert_eq!(st, 200);
    wait_until(
        &|| peers.iter().all(|n| n.state().lock().unwrap().height == 1),
        "all 4 nodes sync height 1",
    );
    let tip1 = peers[0].state().lock().unwrap().tip_tag;
    for n in &peers {
        let arc = n.state();
        let st = arc.lock().unwrap();
        assert_eq!(st.tip_tag, tip1);
        assert_eq!(st.balances.get(&1).copied(), Some(5000));
    }

    // 2. Take Node 3 OFFLINE -> remaining 3 nodes stay alive & finalize heights 2 and 3!
    let node3_dir = dirs[3].clone();
    let node3_addr = addrs[3].clone();
    let node3_offline = peers.pop().unwrap();
    node3_offline.stop();
    drop(node3_offline);

    // Register one-time CW-MAC auth keys for account 1 on the 3 surviving nodes and submit real P2P txs.
    let key1_r = vernam_rs::field::random_nonzero_field_elem();
    let key1_s = vernam_rs::field::random_field_elem();
    let key2_r = vernam_rs::field::random_nonzero_field_elem();
    let key2_s = vernam_rs::field::random_field_elem();
    for n in &peers {
        n.state()
            .lock()
            .unwrap()
            .register_sender_auth_keys(1, &[(1, key1_r, key1_s), (2, key2_r, key2_s)])
            .unwrap();
    }
    let tx1 = P2pTx::new_authenticated(1, 2, 1000, 1, 1, key1_r, key1_s);
    let (st_tx1, _) = http_post_json(&addrs[1], "/p2p/tx", &tx1.to_json()).unwrap();
    assert_eq!(st_tx1, 200);
    wait_until(
        &|| peers.iter().all(|n| n.state().lock().unwrap().height == 2),
        "3 surviving nodes finalize height 2 while node 3 is offline",
    );
    let tx2 = P2pTx::new_authenticated(1, 3, 500, 2, 2, key2_r, key2_s);
    let (st_tx2, _) = http_post_json(&addrs[2], "/p2p/tx", &tx2.to_json()).unwrap();
    assert_eq!(st_tx2, 200);
    wait_until(
        &|| peers.iter().all(|n| n.state().lock().unwrap().height == 3),
        "3 surviving nodes finalize height 3 while node 3 is offline",
    );

    // 3. Restart Node 3 from disk with ZERO explicit CLI seeds (relies on persisted peers.json + blocks.json)!
    let node3_restarted = P2pNode::bind(P2pNodeConfig {
        node_id: 3,
        bind_addr: node3_addr.clone(),
        advertise_addr: node3_addr.clone(),
        seeds: Vec::new(), // reloaded automatically from peers.json!
        gossip_interval_ms: 80,
        cluster_seal_key: Some(cluster_key.clone()),
    })
    .unwrap();
    node3_restarted.enable_persistence(node3_dir).unwrap();
    // Register sender auth keys for replay validation during catch-up sync.
    node3_restarted
        .state()
        .lock()
        .unwrap()
        .register_sender_auth_keys(1, &[(1, key1_r, key1_s), (2, key2_r, key2_s)])
        .unwrap();
    // Restored height 1 immediately from disk before network catch-up!
    assert_eq!(node3_restarted.state().lock().unwrap().height, 1);
    node3_restarted.start().unwrap();
    peers.push(node3_restarted);

    wait_until(
        &|| peers[3].state().lock().unwrap().height == 3,
        "restarted node 3 catches up to height 3 from peers via persisted peers.json",
    );
    let tip3 = peers[0].state().lock().unwrap().tip_tag;
    for n in &peers {
        let arc = n.state();
        let st = arc.lock().unwrap();
        assert_eq!(st.height, 3);
        assert_eq!(st.tip_tag, tip3);
        assert_eq!(st.balances.get(&1).copied(), Some(3500));
        assert_eq!(st.balances.get(&2).copied(), Some(1000));
        assert_eq!(st.balances.get(&3).copied(), Some(500));
    }

    // 4. Temporary network partition ({N0, N1, N2} isolated from {N3}) -> majority finalizes height 4,
    //    then partition heals -> ALL 4 nodes converge cleanly to height 4 with ZERO safety violations!
    let block_n3: BTreeSet<String> = [addrs[3].clone()].into_iter().collect();
    let block_maj: BTreeSet<String> = [addrs[0].clone(), addrs[1].clone(), addrs[2].clone()]
        .into_iter()
        .collect();
    for n in &peers[0..3] {
        n.set_partition_blocked_peers(block_n3.clone());
    }
    peers[3].set_partition_blocked_peers(block_maj);

    let (st_f2, _) = http_post_json(&addrs[0], "/faucet", r#"{"account_id":4,"amount":2000}"#).unwrap();
    assert_eq!(st_f2, 200);
    wait_until(
        &|| peers[0..3].iter().all(|n| n.state().lock().unwrap().height == 4),
        "majority partition finalizes height 4",
    );
    // Partitioned minority node 3 is still at height 3 during the split.
    assert_eq!(peers[3].state().lock().unwrap().height, 3);

    // Heal partition!
    for n in &peers {
        n.set_partition_blocked_peers(BTreeSet::new());
    }
    wait_until(
        &|| peers.iter().all(|n| n.state().lock().unwrap().height == 4),
        "all 4 nodes converge to height 4 after partition heal",
    );
    let tip4 = peers[0].state().lock().unwrap().tip_tag;
    for (idx, n) in peers.iter().enumerate() {
        {
            let arc = n.state();
            let st = arc.lock().unwrap();
            assert_eq!(st.height, 4, "node {idx} height mismatch after heal");
            assert_eq!(st.tip_tag, tip4, "node {idx} tip_tag diverged after heal");
            assert!(!st.finality_guard.is_safety_frozen(), "zero safety violations expected");
            assert_eq!(st.balances.get(&4).copied(), Some(2000));
        }
        let (code, body) = http_get(&addrs[idx], "/health").unwrap();
        assert_eq!(code, 200);
        assert!(body.contains("\"version\":\"4.1.0\""));
    }

    for n in peers {
        n.stop();
    }
    let _ = fs::remove_dir_all(&tmp_root);
}
