//! End-to-End Integration Tests for `vernam-subnet-kit` (`BlindComputeEscrow` + `AgiRuntime` + Dark Pool).

use vernam_rs::agi_runtime::{
    AgiIntentBundle, AgiOp, AgiProgram, AgiRuntime, AgiRuntimeError, AgiSchema, BundleAuth,
    IntentLeg, ObjectOwner, PrincipalBundleSig,
};
use vernam_rs::field::{add_mod, random_nonzero_field_elem};
use vernam_rs::ots_sig::{OtsMerkleTree, OtsSecretSeed};
use vernam_rs::spdz_mpc::{ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzProtocolEngine};
use vernam_rs::spdz_simd_batch::{AntiMevDarkPoolBatch, OrderSide};
use vernam_subnet_kit::blind_compute_escrow::{BlindComputeEscrow, EscrowState};

#[test]
fn test_v4_agi_runtime_dark_pool_and_blind_compute_escrow_integration() {
    let commit = ItCwCommitmentScheme::new_random();
    let spdz =
        SpdzProtocolEngine::new(SpdzCommitteeConfig::default_for_parties(8).unwrap()).unwrap();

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
    let enc_x: Vec<_> = [4u128, 6]
        .iter()
        .map(|&v| spdz.deal_secret(v).unwrap())
        .collect();
    let enc_w: Vec<_> = [5u128, 7]
        .iter()
        .map(|&v| spdz.deal_secret(v).unwrap())
        .collect();
    let bias = spdz.deal_secret(3).unwrap(); // 4*5 + 6*7 + 3 = 65
    let make_triples = |base: u64| {
        (0..5u64)
            .map(|i| {
                let p = spdz.generate_beaver_triple().unwrap();
                let s = spdz.generate_beaver_triple().unwrap();
                spdz.sacrifice_verify_triple(
                    base + i * 10,
                    p,
                    s,
                    random_nonzero_field_elem(),
                    &commit,
                )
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
    .unwrap()
    .into_verified()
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
    .unwrap()
    .into_verified()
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
            AgiOp::LoadInput {
                dst: 1,
                input_idx: 0,
            },
            AgiOp::LoadField {
                dst: 2,
                field_idx: 0,
            },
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
    assert_eq!(
        spdz.open_and_mac_check(701, &ok_rcpt.output_reg0, &commit)
            .unwrap(),
        99
    );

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
    let bad_auth = BundleAuth::new().with_principal_sig(
        PrincipalBundleSig::sign(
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
