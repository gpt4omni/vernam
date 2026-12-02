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
    MAX_UNIVERSAL_FRAUD_CERT_BYTES, RecoveryCommitteePlan, UniversalFraudCert, UniversalFraudKind,
};
use vernam_rs::it_stream_channel::ItStreamChannel;
use vernam_rs::ots_session::{
    CompactFastTx, SessionCapTracker, SessionDelegationCert, SessionDelegationHeader, SessionLane,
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

    // 1. StateFraudProof -> UniversalFraudCert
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
    let c1 = bridge_state_fraud_to_universal_cert(&state_fp, 0, 1, vec![0, 1]).unwrap();
    let b1 = c1.to_bytes().unwrap();
    assert!(b1.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b1).unwrap(), c1);

    // 2. SPDZ BlameCertificate -> UniversalFraudCert
    let blame = BlameCertificate::new(
        99,
        Some(3),
        Some(0),
        CheaterReason::PairwiseItMacMismatch,
        vec![0xAA; 32],
    );
    let c2 = bridge_spdz_blame_to_universal_cert(&blame, 2, 5, 3).unwrap();
    let b2 = c2.to_bytes().unwrap();
    assert_eq!(c2.kind, UniversalFraudKind::SpdzBlame);
    assert!(b2.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b2).unwrap(), c2);

    // 3. Agent CapabilityBreachProof -> UniversalFraudCert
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
    let mut wallet = DelegatedAgentWallet::new(cap_cert, agent_seed, agent_tree).unwrap();
    let bad_req = wallet
        .sign_spend(2, CAP_DOMAIN_EXPRESS, attacker, 100, [1u8; 32])
        .unwrap();
    let cap_breach = cap_tracker.authorize_and_record_spend(&bad_req, 2).unwrap_err();
    let c3 = bridge_capability_breach_to_universal_cert(&cap_breach, 2, 9).unwrap();
    let b3 = c3.to_bytes().unwrap();
    assert_eq!(c3.kind, UniversalFraudKind::DelegationCapBreach);
    assert!(b3.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b3).unwrap(), c3);

    // 4. ItStreamChannel ChannelDisputeProof -> UniversalFraudCert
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
    // Test zero-copy From<&ots_session::SessionDelegationHeader> -> AgentSessionHeader!
    let agent_hdr: AgentSessionHeader = (&ots_hdr).into();
    assert_eq!(agent_hdr.shard_id, 3);
    assert_eq!(agent_hdr.max_spend_cap, 1_000_000);
    let mut ch = ItStreamChannel::open(55, agent_hdr, [0x10u8; 32], [0x20u8; 32], 500_000, 100_000, 64)
        .unwrap();
    let tk1 = ch.emit_tick(1, 100).unwrap();
    ch.accept_tick(tk1).unwrap();
    let tk2 = ch.emit_tick(2, 500).unwrap();
    ch.accept_tick(tk2).unwrap();
    let (dispute, _settle) = ch.contest_stale_close(tk1).unwrap();
    let c4 = bridge_channel_dispute_to_universal_cert(&dispute, 3, 2, 7).unwrap();
    let b4 = c4.to_bytes().unwrap();
    assert!(b4.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b4).unwrap(), c4);

    // 5. OTS DelegationCapBreachProof -> UniversalFraudCert
    let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
        tmp.join("cold"),
        OtsSecretSeed::from_master_seed(&[0x77u8; 32]),
        Network::Mainnet,
        4,
        None,
        0,
    )
    .unwrap();
    let d_hdr = SessionDelegationHeader::new(
        chain_id,
        7,
        1,
        10,
        50_000,
        100,
        SessionLane::Express,
        ks.address(),
        [0xCCu8; 32],
    )
    .unwrap();
    let d_cert = SessionDelegationCert::sign_offline(&mut ks, d_hdr).unwrap();
    let mut d_tracker = SessionCapTracker::from_verified_cert(&d_cert);
    let over_tx = CompactFastTx::new(1, 2, 60_000, 1, 0).unwrap();
    let d_breach = d_tracker
        .check_and_record_spend(7, 5, over_tx.amount, 1, &over_tx.to_bytes())
        .unwrap_err();
    let c5 = bridge_delegation_breach_to_universal_cert(&d_breach, 5, 4).unwrap();
    let b5 = c5.to_bytes().unwrap();
    assert_eq!(c5.kind, UniversalFraudKind::DelegationCapBreach);
    assert!(b5.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b5).unwrap(), c5);

    // 6. FractalShardMesh ShardDeltaFraudProof -> UniversalFraudCert
    let pkg = HomomorphicDeltaNetter::net_epoch_batch(
        7,
        12,
        [0u8; 16],
        8,
        12,
        [0u8; 16],
        &[1, 2],
        &[2, 3],
        &[500, 250],
        0x1234_5678_9ABC_DEF1u128,
    )
    .unwrap();
    let mut bad_deltas = pkg.deltas.clone();
    bad_deltas[0].net_delta += 100; // corrupt supply conservation!
    let shard_fp = ShardDeltaFraudProof {
        bad_header: pkg.header,
        claimed_supply_sum_mod_p: 100,
        sample_deltas: bad_deltas,
    };
    let c6 = bridge_shard_delta_fraud_to_universal_cert(&shard_fp, vec![10, 11]).unwrap();
    let b6 = c6.to_bytes().unwrap();
    assert_eq!(c6.kind, UniversalFraudKind::ShardDeltaFraud);
    assert!(b6.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    assert_eq!(UniversalFraudCert::from_bytes(&b6).unwrap(), c6);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v4_glass_break_plan_to_epoch_ratchet_spdz_handover() {
    let commit = ItCwCommitmentScheme::new_random();
    let old_cfg = SpdzCommitteeConfig::default_for_parties(10).unwrap();
    let old_engine = SpdzProtocolEngine::new(old_cfg).unwrap();
    let old_slots = vec![
        old_engine.deal_secret(42_000_000).unwrap(),
        old_engine.deal_secret(9_999_999).unwrap(),
    ];

    // Simulate a 90% cartel Glass-Break RecoveryCommitteePlan shrinking 10 -> 5 honest survivors+standby!
    let plan = RecoveryCommitteePlan {
        shard_id: 3,
        compromised_epoch: 10,
        recovery_epoch: 11,
        last_safe_checkpoint: SubjectiveCheckpoint {
            height: 100,
            header_hash: [0x5Au8; 32],
            state_root: [0x11u8; 32],
            validator_set_root: [0x22u8; 32],
        },
        slashed_offenders: vec![0, 1, 2, 3, 4, 5, 6, 7, 8],
        reconstituted_committee: vec![9, 10, 11, 12, 13],
        recovery_seed: [0x99u8; 32],
        fraud_bundle_root: [0xAAu8; 32],
    };

    let mut ratchet = EpochRatchetEngine::new(10);
    let handed = handover_spdz_for_glass_break_plan(
        &mut ratchet,
        &plan,
        5000,
        old_engine,
        old_slots,
        &commit,
    )
    .expect("SPDZ committee handover from Glass-Break RecoveryCommitteePlan");

    assert_eq!(handed.receipt.old_num_parties, 10);
    assert_eq!(handed.receipt.new_num_parties, 5);
    assert!(handed.receipt.blinded_mac_verified);
    assert_eq!(
        handed.engine.open_and_mac_check(5001, &handed.slots[0], &commit).unwrap(),
        42_000_000
    );
    assert_eq!(
        handed.engine.open_and_mac_check(5002, &handed.slots[1], &commit).unwrap(),
        9_999_999
    );
}

#[test]
fn test_v4_fractal_mesh_rs_da_and_per_shard_1_vern_fee_market() {
    // 1. FractalShardMesh + HomomorphicDeltaNetter + RsErasureDa (8, 12) exact recovery.
    let mesh = FractalShardMesh::new(1_024, 8, 12).unwrap();
    let budget = mesh.evaluate_wan_budget(1_000_000.0, 16.0);
    assert!(budget.projected_global_wan_tps >= 1_000_000_000.0);
    assert!(budget.fits_1gbps_commodity_vps);

    let da = RsErasureDa::new(8, 12).unwrap();
    let data = b"Vernam v4.0 Fractal WAN Reed-Solomon Data Availability Shred Payload!".repeat(8);
    let (shreds, _root) = da.encode_bytes(&data, 0x1122_3344_5566_7788u128);
    // Drop 4 of 12 shreds -> exact Lagrange reconstruction from remaining 8!
    let recovered = da.decode_bytes(&shreds[4..12]).unwrap();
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
        (0..3u64)
            .map(|i| {
                let p = spdz.generate_beaver_triple().unwrap();
                let s = spdz.generate_beaver_triple().unwrap();
                spdz.sacrifice_verify_triple(base + i * 10, p, s, random_nonzero_field_elem(), &commit)
                    .unwrap()
            })
            .collect::<Vec<_>>()
    };
    let mut esc_ok = BlindComputeEscrow::lock(1, [1; 32], [2; 32], 10_000, 100, enc_x.clone()).unwrap();
    let settled = esc_ok
        .execute_and_settle(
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

    let mut esc_bad = BlindComputeEscrow::lock(2, [1; 32], [2; 32], 10_000, 100, enc_x).unwrap();
    let refunded = esc_bad
        .execute_and_settle(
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
    let treasury = [1u8; 32];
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
    let mut fields = vec![spdz.deal_secret(9).unwrap()];
    let inputs = vec![spdz.deal_secret(11).unwrap()];
    let ok_rcpt = AgiRuntime::execute_confidential_spdz(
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
        AgiRuntime::execute_confidential_spdz(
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
    assert!(matches!(
        rt.execute_intent_bundle(&bad_bundle),
        Err(AgiRuntimeError::SlippageGuardFailed { .. })
    ));
    assert_eq!(rt.balance_of(&treasury), 50_000);
}
