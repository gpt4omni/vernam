//! Vernam (VRNM) v3.0 End-to-End Cross-Subsystem Integration Tests.
//!
//! Verifies the complete integration across all three v3.0 architecture pillars:
//! 1. Offline Air-Gapped OTS/Hybrid Cold Wallet -> `protocol_bridge` -> 1-of-N `DeterministicStateEngine` -> `LightClient` Emergency Safety Freeze.
//! 2. Live HTTP `P2pNode` + `StatelessRpcGateway` -> real `/uss/share`, `/account/<bech32m>`, `/tx/signed`, replay & tamper rejection.
//! 3. Live HTTP `TestnetServer` + `WalletRpcClient` -> Bech32m account state + OTS `SignedTx` verification & replay blocking.
//! 4. Dishonest-majority 15-of-16 SPDZ IT-MPC (52-bit 21M supply cap + PSS tamper abort) + 100%-colluding-validators `ClientBlindedVault`.
//! 5. Anti-eclipse 16x `/24` Sybil defense (`AntiEclipsePeerTable`) + real WOTS+ validator equivocation -> `StatelessRpcGateway` Emergency Safety Freeze.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use vernam_rs::address::{Network, VernamAddress};
use vernam_rs::client_shield::{ClientBlindedVault, VaultError};
use vernam_rs::cold_wallet::{
    UssVerifierExportBundle, airgapped_keygen_hybrid, airgapped_keygen_ots,
    airgapped_sign_hybrid_tx_file, airgapped_sign_tx_file, online_prepare_unsigned_tx,
    online_prepare_unsigned_tx_with_uss_hwm,
};
use vernam_rs::field::{PRIME_P, add_mod, random_nonzero_field_elem};
use vernam_rs::ots_sig::OtsSecretSeed;
use vernam_rs::ots_wal::OtsKeystoreWal;
use vernam_rs::p2p_mesh::{
    AntiEclipsePeerTable, MeshPeer, PeerBanManager, SubnetDiversityPolicy, derive_node_id,
};
use vernam_rs::p2p_node::{P2pNode, P2pNodeConfig};
use vernam_rs::protocol_bridge::{
    Sha3StateHash256, UnifiedTxAuthVerifier, WotsConsensusAuthVerifier,
    bridge_state_fraud_to_safety_fraud, signed_tx_to_validated_tx,
};
use vernam_rs::rpc_gateway::{RpcGatewayConfig, StatelessRpcGateway};
use vernam_rs::safety_finality::{
    BlockHeader, EquivocationProof, FraudAction, FraudProof, LightClient, QuorumCertificate,
    VotePhase,
};
use vernam_rs::spdz_mpc::{
    CheaterReason, ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzError, SpdzProtocolEngine,
};
use vernam_rs::state_validity::{
    DeterministicStateEngine, FraudProofKind, TxKind, ValidatedTx,
};
use vernam_rs::testnet_server::{TestnetConfig, TestnetServer, parse_json_u64};
use vernam_rs::tokenomics::{MAX_SUPPLY, VERN_PER_VRNM};
use vernam_rs::uss_it::{UssParams, UssVerifierKeyStore};
use vernam_rs::wallet::WalletRpcClient;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!(
        "vernam_v3_e2e_{label}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).expect("create test temp dir");
    p
}

#[test]
fn test_v3_airgapped_cold_wallet_to_state_engine_and_bridged_fraud_freeze() {
    let tmp = fresh_temp_dir("cold_to_freeze");
    let cold_dir = tmp.join("alice_hybrid");
    let chain_id = Network::Mainnet.chain_id();

    // 1. Air-gapped HybridDual keygen (Pure-IT USS N=4 + PQ OTS WOTS+ height=4, 0 network).
    let uss_params = UssParams::full_dishonest_majority(4).unwrap();
    let (watch, _wp, bundle) = airgapped_keygen_hybrid(
        &cold_dir,
        "alice",
        Network::Mainnet,
        4,
        uss_params,
        4,
        Some(b"airgap-pass"),
        false,
    )
    .expect("airgapped_keygen_hybrid");
    assert!(watch.address.to_bech32m(Network::Mainnet).starts_with("vrnm1"));
    assert_eq!(bundle.verifier_files.len(), 4);

    // Load honest verifier #3's encrypted split USS share file independently (C-08).
    let v3_key = bundle.verifier_key(bundle.verifier_files[3].0).expect("v3 key");
    let (share_acct, v3_shares) = UssVerifierExportBundle::load_verifier_file_encrypted(
        &bundle.verifier_files[3].1,
        &v3_key,
        Some(b"airgap-pass"),
    )
    .expect("load verifier 3 USS share file");
    assert_eq!(share_acct, watch.address);
    let mut v3_store = UssVerifierKeyStore::new(4).unwrap();
    for s in v3_shares {
        v3_store.install_share(*share_acct.as_bytes(), s).unwrap();
    }

    // 2. Online watch-only prepare -> offline air-gapped HybridDual sign (WAL burn-before-sign).
    let bob = VernamAddress::from_bytes([0xB0u8; 32]);
    let u_path = tmp.join("u0.json");
    let s_path = tmp.join("s0.json");
    online_prepare_unsigned_tx_with_uss_hwm(
        &watch,
        bob,
        2_500,
        100,
        0,
        500,
        0,
        Some(0),
        Some("e2e".into()),
        &u_path,
    )
    .expect("prepare unsigned tx");
    let signed_file =
        airgapped_sign_hybrid_tx_file(&cold_dir, Some(b"airgap-pass"), &u_path, &s_path)
            .expect("sign hybrid offline");

    // 3. Execute inside 1-of-N DeterministicStateEngine using Sha3StateHash256 + UnifiedTxAuthVerifier.
    let vtx = signed_tx_to_validated_tx(&signed_file.signed_tx).expect("convert to ValidatedTx");
    let verifier = UnifiedTxAuthVerifier::with_uss_store(chain_id, 10, v3_store);
    let mut engine = DeterministicStateEngine::<Sha3StateHash256>::genesis();

    let mint = ValidatedTx {
        kind: TxKind::MintSubsidy,
        sender_addr: [0u8; 32],
        recipient_addr: *watch.address.as_bytes(),
        amount: 10_000,
        fee_burn: 0,
        ots_leaf_index: 0,
        auth_payload: Vec::new(),
    };
    engine
        .apply_block_verified(&[mint], &verifier)
        .expect("genesis mint");
    let hdr = engine
        .apply_block_verified(&[vtx.clone()], &verifier)
        .expect("apply HybridDual tx");
    assert_eq!(hdr.height, 2);
    assert_eq!(engine.balance_of(watch.address.as_bytes()), 7_400);
    assert_eq!(engine.balance_of(bob.as_bytes()), 2_500);

    // Replaying the exact same SignedTx MUST fail at BOTH layers:
    // (a) UnifiedTxAuthVerifier rejects immediately because USS slot 0 is permanently burned,
    // (b) Public OTS verifier reaches the engine and is rejected by SpentNullifierReplay!
    let replay_uss_err = engine
        .apply_block_verified(&[vtx.clone()], &verifier)
        .expect_err("USS burned-slot replay must fail");
    assert_eq!(replay_uss_err, FraudProofKind::InvalidSignature);

    let pub_verifier_replay = UnifiedTxAuthVerifier::public_ots(chain_id, 10);
    let replay_ots_err = engine
        .apply_block_verified(&[vtx], &pub_verifier_replay)
        .expect_err("OTS spent-nullifier replay must fail");
    assert_eq!(replay_ots_err, FraudProofKind::SpentNullifierReplay);

    // 4. Malicious 99.9% validator cartel attempts to mint MAX_SUPPLY in 1 block ->
    //    1 honest full node emits StateFraudProof -> bridged into LightClient Emergency Safety Freeze!
    let evil_mint = ValidatedTx {
        kind: TxKind::MintSubsidy,
        sender_addr: [0u8; 32],
        recipient_addr: *bob.as_bytes(),
        amount: MAX_SUPPLY,
        fee_burn: 0,
        ots_leaf_index: 0,
        auth_payload: Vec::new(),
    };
    let mut bad_hdr = engine.tip_header().clone();
    bad_hdr.prev_block_hash = engine.tip_header().header_hash::<Sha3StateHash256>();
    bad_hdr.height = 3;
    bad_hdr.supply.total_minted = MAX_SUPPLY;
    bad_hdr.supply.circulating_supply = MAX_SUPPLY;
    bad_hdr.supply.liquid_supply = MAX_SUPPLY;

    let pub_verifier = UnifiedTxAuthVerifier::public_ots(chain_id, 3);
    let state_fp = engine
        .audit_proposed_block(&bad_hdr, &[evil_mint], &pub_verifier)
        .expect_err("over-mint must emit StateFraudProof");
    assert_eq!(state_fp.kind, FraudProofKind::SupplyInflation);

    let val_dir = tmp.join("val0");
    let mut val_ks = OtsKeystoreWal::create_from_seed_with_kdf(
        &val_dir,
        OtsSecretSeed::from_master_seed(&[0x71u8; 32]),
        Network::Mainnet,
        4,
        None,
        0,
    )
    .unwrap();
    let mut cons_verifier = WotsConsensusAuthVerifier::new(chain_id);
    cons_verifier.register_validator(0, val_ks.public_key());

    let tip = engine.tip_header();
    let parent_hdr = BlockHeader {
        shard_id: 0,
        height: 2,
        epoch: tip.epoch,
        view: 0,
        proposer_id: 0,
        prev_header_hash: [0u8; 32],
        tx_root: tip.tx_root,
        state_root: tip.consensus_state_root(),
        validator_set_root: [0x20u8; 32],
        nullifier_root: tip.nullifier_root,
        total_minted: tip.supply.total_minted,
        total_burned: tip.supply.total_burned,
        circulating_supply: tip.supply.circulating_supply,
        timestamp_secs: 2,
    };
    let offending_hdr = BlockHeader {
        shard_id: 0,
        height: 3,
        epoch: bad_hdr.epoch,
        view: 0,
        proposer_id: 0,
        prev_header_hash: parent_hdr.header_hash(),
        tx_root: bad_hdr.tx_root,
        state_root: bad_hdr.consensus_state_root(),
        validator_set_root: [0x20u8; 32],
        nullifier_root: bad_hdr.nullifier_root,
        total_minted: bad_hdr.supply.total_minted,
        total_burned: bad_hdr.supply.total_burned,
        circulating_supply: bad_hdr.supply.circulating_supply,
        timestamp_secs: 3,
    };
    let vote_msg = offending_hdr.vote_sign_bytes(VotePhase::Commit);
    let qc_sig = WotsConsensusAuthVerifier::sign_vote_wots(&mut val_ks, 0, chain_id, &vote_msg)
        .expect("sign qc vote");
    let bridged = bridge_state_fraud_to_safety_fraud(
        &state_fp,
        &pub_verifier,
        parent_hdr,
        offending_hdr.clone(),
        QuorumCertificate {
            height: 3,
            view: 0,
            header_hash: offending_hdr.header_hash(),
            phase: VotePhase::Commit,
            signatures: vec![qc_sig],
        },
    )
    .expect("bridge state fraud proof");

    let mut lc = LightClient::new(1).unwrap();
    let act = lc
        .apply_fraud_proof(bridged, &cons_verifier)
        .expect("light client accepts bridged fraud proof");
    assert!(matches!(act, FraudAction::SlashAndSafetyFreeze { .. }));
    assert!(lc.is_safety_frozen());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v3_live_p2p_node_and_stateless_gateway_signed_tx_and_uss_share_roundtrip() {
    let tmp = fresh_temp_dir("p2p_gateway");
    let cold_dir = tmp.join("cold_testnet");

    // Start live decentralized P2pNode (node_id=0 -> USS verifier_x = 1).
    let node = P2pNode::bind(P2pNodeConfig {
        node_id: 0,
        bind_addr: "127.0.0.1:0".to_string(),
        advertise_addr: "127.0.0.1:0".to_string(),
        seeds: Vec::new(),
        gossip_interval_ms: 5_000,
        cluster_seal_key: None,
    })
    .expect("bind P2pNode");
    let node_addr = node.local_addr().to_string();
    node.start().expect("start P2pNode");

    // Start StatelessRpcGateway (zero keys!) pointing at the P2pNode.
    let gw_pks: Vec<vernam_rs::safety_finality::HashOtsPublicKey> = (0..4u64)
        .map(|vid| {
            vernam_rs::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                vid,
                [0x61 + vid as u8; 32],
                4,
            )
            .public_key()
        })
        .collect();
    let gw = StatelessRpcGateway::bind(
        RpcGatewayConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            upstream_nodes: vec![node_addr.clone()],
            committee_size: 4,
            checkpoints: Vec::new(),
        },
        gw_pks,
    )
    .expect("bind StatelessRpcGateway");
    assert!(!gw.state().lock().unwrap().holds_any_secret_keys());
    gw.start().expect("start gateway");
    let gw_url = format!("http://{}", gw.local_addr());
    let gw_rpc = WalletRpcClient::new(&gw_url).expect("gateway rpc client");
    let direct_node_rpc =
        WalletRpcClient::new(&format!("http://{node_addr}")).expect("direct node rpc client");

    // Generate HybridDual offline wallet on Testnet (matches P2pNode's default Testnet chain_id).
    let uss_params = UssParams::full_dishonest_majority(4).unwrap();
    let (watch, _wp, bundle) = airgapped_keygen_hybrid(
        &cold_dir,
        "alice_net",
        Network::Testnet,
        4,
        uss_params,
        2,
        None,
        false,
    )
    .expect("keygen hybrid testnet");

    // Seed genesis balance for alice's air-gapped Bech32m address on the P2P node.
    node.state()
        .lock()
        .unwrap()
        .address_balances
        .insert(watch.address, 50_000);

    let v0_key = bundle.verifier_key(bundle.verifier_files[0].0).expect("v0 key");
    let (_acct, v0_shares) = UssVerifierExportBundle::load_verifier_file_encrypted(
        &bundle.verifier_files[0].1,
        &v0_key,
        None,
    )
    .unwrap();

    // Sign cryptographic owner-authorization enrollment proof (burns OTS leaf #0).
    let mut cold_ks = OtsKeystoreWal::open(&cold_dir, None).expect("open cold keystore");
    let (owner_pk, enroll_sig) = cold_ks
        .sign_uss_share_enrollment(Network::Testnet.chain_id(), &v0_shares[0], None)
        .expect("sign USS share enrollment");
    drop(cold_ks);

    // 1a. Security Regression: StatelessRpcGateway MUST refuse POST /uss/share (403 Forbidden)
    //     so private Pure-IT verifier shares are NEVER multi-broadcast to all upstream nodes!
    let gw_uss_err = gw_rpc
        .submit_uss_verifier_share(&watch.address, &v0_shares[0], &owner_pk, &enroll_sig)
        .expect_err("gateway must refuse POST /uss/share with 403");
    assert!(
        gw_uss_err.to_string().contains("403"),
        "expected HTTP 403 from gateway, got: {gw_uss_err}"
    );

    // 1b. Security Regression: Anonymous attacker calling POST /uss/share directly on P2pNode
    //     without Alice's owner OTS signature MUST be rejected (401 Unauthorized)!
    let attacker_share_hex: String = v0_shares[0]
        .to_bytes()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let anon_body = format!(
        "{{\"account_hex\":\"{}\",\"share_hex\":\"{}\"}}",
        watch.address.to_hex(),
        attacker_share_hex
    );
    let (anon_status, _) =
        vernam_rs::p2p_node::http_post_json(&node_addr, "/uss/share", &anon_body)
            .expect("raw POST /uss/share");
    assert_eq!(anon_status, 401, "unauthenticated POST /uss/share must return 401");

    // 1c. Deliver verifier #0's owner-authenticated USS share directly pairwise to P2pNode!
    let uss_resp = direct_node_rpc
        .submit_uss_verifier_share(&watch.address, &v0_shares[0], &owner_pk, &enroll_sig)
        .expect("direct pairwise POST /uss/share to target P2pNode");
    assert!(uss_resp.contains("\"status\":\"installed\""));

    // 1d. Replaying the exact same enrollment proof MUST be rejected (401 leaf replay)!
    let replay_enroll = direct_node_rpc
        .submit_uss_verifier_share(&watch.address, &v0_shares[0], &owner_pk, &enroll_sig);
    assert!(replay_enroll.is_err(), "replayed USS enrollment must fail");

    // 2. Query GET /account/<tvrnm1...> through gateway (leaf #0 was burned by enrollment)!
    let acct_resp = gw_rpc
        .get_account_state(&watch.address, Network::Testnet)
        .expect("GET /account/<tvrnm1...> through gateway");
    assert_eq!(parse_json_u64(&acct_resp, "balance"), Some(50_000));
    assert_eq!(parse_json_u64(&acct_resp, "min_unused_leaf"), Some(1));
    assert_eq!(parse_json_u64(&acct_resp, "uss_slots_installed"), Some(1));

    // 3. Prepare & sign offline HybridDual tx (leaf #1), broadcast through gateway -> P2pNode!
    let recip = VernamAddress::from_bytes([0x99u8; 32]);
    let u_path = tmp.join("u_gw.json");
    let s_path = tmp.join("s_gw.json");
    online_prepare_unsigned_tx_with_uss_hwm(
        &watch,
        recip,
        500,
        10_000,
        0,
        100_000,
        1,
        Some(0),
        None,
        &u_path,
    )
    .unwrap();
    let signed_file = airgapped_sign_hybrid_tx_file(&cold_dir, None, &u_path, &s_path).unwrap();

    let tx_resp = gw_rpc
        .submit_signed_tx(&signed_file.signed_tx)
        .expect("POST /tx/signed through gateway");
    assert!(tx_resp.contains("\"accepted_nodes\":1"));

    // Verify balances & leaf burn updated on-chain via gateway query.
    let acct_after = gw_rpc
        .get_account_state(&watch.address, Network::Testnet)
        .expect("GET /account after spend");
    assert_eq!(parse_json_u64(&acct_after, "balance"), Some(39_500));
    assert_eq!(parse_json_u64(&acct_after, "min_unused_leaf"), Some(2));

    // 4. Replay of the exact same HybridDual SignedTx MUST be rejected by P2pNode!
    let replay_res = gw_rpc.submit_signed_tx(&signed_file.signed_tx);
    assert!(replay_res.is_err(), "replayed SignedTx must be rejected");

    // 5. Tampering with amount by +1 MUST be rejected by P2pNode!
    let mut tampered = signed_file.signed_tx.clone();
    tampered.tx.amount += 1;
    let tamper_res = gw_rpc.submit_signed_tx(&tampered);
    assert!(tamper_res.is_err(), "tampered SignedTx must be rejected");

    gw.stop();
    node.stop();
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v3_live_testnet_server_bech32m_account_and_ots_signed_tx() {
    let tmp = fresh_temp_dir("testnet_ots");
    let cold_dir = tmp.join("cold_ots");

    let server = TestnetServer::bind(TestnetConfig {
        bind_addr: "127.0.0.1:0".to_string(),
        data_dir: None,
        ..TestnetConfig::default()
    })
    .expect("bind TestnetServer");
    let addr = server.local_addr().unwrap();
    let rpc = WalletRpcClient::new(&format!("http://{addr}")).unwrap();
    let (watch, _wp) = airgapped_keygen_ots(&cold_dir, "bob", Network::Testnet, 4, None, false)
        .expect("keygen ots testnet");
    // Credit Bob's offline Bech32m address on TestnetServer before starting listener.
    server
        .state()
        .lock()
        .unwrap()
        .address_balances
        .insert(watch.address, 50_000);
    let handle = thread::spawn(move || {
        server.serve_n_requests(5);
    });

    // 1. Pre-spend GET /account/<tvrnm1...> returns min_unused_leaf = 0 and balance = 50_000.
    let acct0 = rpc
        .get_account_state(&watch.address, Network::Testnet)
        .expect("get account state 0");
    assert_eq!(parse_json_u64(&acct0, "balance"), Some(50_000));
    assert_eq!(parse_json_u64(&acct0, "min_unused_leaf"), Some(0));

    // 2. Offline prepare + sign + broadcast OtsHash SignedTx with Express lane fee (10_000 vern).
    let recip = VernamAddress::from_bytes([0x33u8; 32]);
    let u_path = tmp.join("u_ts.json");
    let s_path = tmp.join("s_ts.json");
    online_prepare_unsigned_tx(&watch, recip, 1_234, 10_000, 0, 100_000, 0, None, &u_path).unwrap();
    let signed_file = airgapped_sign_tx_file(&cold_dir, None, &u_path, &s_path).unwrap();

    let ok_resp = rpc
        .submit_signed_tx(&signed_file.signed_tx)
        .expect("submit OtsHash tx to TestnetServer");
    assert!(ok_resp.contains("\"status\":\"finalized\""));

    // 3. Post-spend GET /account/<tvrnm1...> now reports min_unused_leaf = 1 and balance = 38_766!
    let acct1 = rpc
        .get_account_state(&watch.address, Network::Testnet)
        .expect("get account state 1");
    assert_eq!(parse_json_u64(&acct1, "balance"), Some(38_766));
    assert_eq!(parse_json_u64(&acct1, "min_unused_leaf"), Some(1));

    // 4. Replay rejected with HTTP 401!
    assert!(rpc.submit_signed_tx(&signed_file.signed_tx).is_err());

    // 5. Tampered tx rejected with HTTP 401!
    let mut tampered = signed_file.signed_tx.clone();
    tampered.tx.amount += 1;
    assert!(rpc.submit_signed_tx(&tampered).is_err());

    handle.join().expect("testnet server exit");
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v3_dishonest_majority_15_of_16_spdz_and_100_percent_client_blinded_vault() {
    let commit = ItCwCommitmentScheme::new_random();
    let gamma = random_nonzero_field_elem();

    // Part A: 15-of-16 full-threshold SPDZ IT-MPC with 52-bit full 21M supply cap!
    let cfg = SpdzCommitteeConfig::default_for_parties(16).unwrap();
    let engine = SpdzProtocolEngine::new(cfg).unwrap();
    let full_21m = MAX_SUPPLY as u128;
    let send_amt = 1_000_000u128 * VERN_PER_VRNM as u128;

    let mut alice = engine.deal_secret(full_21m).unwrap();
    let mut bob = engine.deal_secret(0).unwrap();
    let v_bits = engine.deal_bits(send_amt).unwrap();
    let rem_bits = engine.deal_bits(full_21m - send_amt).unwrap();
    let rec_bits = engine.deal_bits(send_amt).unwrap();
    let squares: Vec<_> = (0..(3 * cfg.range_bits))
        .map(|_| engine.generate_beaver_square().unwrap())
        .collect();
    let blind_tr = engine.generate_beaver_triple().unwrap();

    engine
        .execute_verified_transfer(
            1,
            &mut alice,
            &mut bob,
            &v_bits,
            &rem_bits,
            &rec_bits,
            squares,
            blind_tr,
            gamma,
            &commit,
        )
        .expect("15-of-16 SPDZ 1M VRNM transfer");
    assert_eq!(
        engine.open_and_mac_check(2, &alice, &commit).unwrap(),
        full_21m - send_amt
    );
    assert_eq!(engine.open_and_mac_check(3, &bob, &commit).unwrap(), send_amt);

    // Authenticated PSS refresh catches +1 vern inflation by party 15 and rolls back atomically.
    let mut slots = vec![alice, bob];
    let (mut bad_vd, bad_md) = engine.generate_honest_pss_deltas(2).unwrap();
    bad_vd[15][0][15] = add_mod(bad_vd[15][0][15], 1);
    let pss_err = engine
        .authenticated_pss_refresh(4, &mut slots, &bad_vd, &bad_md, gamma, &commit)
        .unwrap_err();
    assert!(matches!(
        pss_err,
        SpdzError::Blame(cert) if cert.reason == CheaterReason::RefreshMacFailed
    ));

    // Part B: User-as-Party-0 ClientBlindedVault surviving 100% (16/16) colluding validators!
    let mut vault = ClientBlindedVault::open_vault([0x42u8; 32], 16, 52, 500_000_000).unwrap();
    let v_sum = vault.validators.colluding_validator_value_sum();
    let m_sum = vault.validators.colluding_validator_mac_sum();
    let a_sum = vault.validators.colluding_validator_alpha_sum();
    for &cand in &[0u128, 1, full_21m, PRIME_P - 1] {
        ClientBlindedVault::verify_blinding_zero_info_consistency(v_sum, m_sum, a_sum, cand)
            .expect("100% validator view must have 0 Shannon mutual information");
    }
    // 1-vern active tamper by validator 0 aborts!
    vault.validators.validator_shares[0].value =
        add_mod(vault.validators.validator_shares[0].value, 1);
    assert!(matches!(
        vault.verify_and_reconstruct_balance(5, &commit),
        Err(VaultError::ValidatorTamperingDetected(_))
    ));
}

#[test]
fn test_v3_anti_eclipse_16x_slash24_sybil_defense_and_wots_equivocation_freeze() {
    let tmp = fresh_temp_dir("eclipse_equiv");

    // Part A: 16x /24 Sybil eclipse attack inside one /16 fails to displace honest anchors/outbound.
    let self_id = derive_node_id(b"v3-honest-node", 0);
    let mut table = AntiEclipsePeerTable::new(self_id, SubnetDiversityPolicy::default());
    let bans = PeerBanManager::default();
    let now = 1_700_000_000u64;

    let make_peer = |id_num: u64, addr: &str| MeshPeer {
        node_id: derive_node_id(addr.as_bytes(), id_num),
        addr: addr.to_string(),
        resolved_ip: None,
        validator_id: None,
        verified_height: 0,
        verified_tip_hash: [0u8; 32],
        last_seen_secs: now,
        dialback_verified: false,
        is_anchor: false,
    };

    table.pin_anchor(make_peer(1, "198.51.100.1:8080"));
    table.pin_anchor(make_peer(2, "203.0.113.1:8080"));
    let mut attacker_out = 0usize;
    for s in 0..16u8 {
        for h in 1..=4u8 {
            let addr = format!("45.77.{s}.{h}:8080");
            let p = make_peer(1000 + (s as u64) * 10 + h as u64, &addr);
            if table.promote_verified_dialback(p, &bans, now).is_ok()
                && table.connect_outbound(&addr).is_ok()
            {
                attacker_out += 1;
            }
        }
    }
    assert!(attacker_out <= 1, "attacker /16 capped at <= 1 outbound slot");
    assert!(table.contains_outbound("198.51.100.1:8080"));
    assert!(table.contains_outbound("203.0.113.1:8080"));

    // Part B: Real WOTS+ validator equivocation (> f in N=4 -> 2 equivocators) freezes StatelessRpcGateway's LightClient!
    let chain_id = Network::Mainnet.chain_id();
    let mut ks0 = OtsKeystoreWal::create_from_seed_with_kdf(
        tmp.join("v0"),
        OtsSecretSeed::from_master_seed(&[0xD0u8; 32]),
        Network::Mainnet,
        4,
        None,
        0,
    )
    .unwrap();
    let mut ks1 = OtsKeystoreWal::create_from_seed_with_kdf(
        tmp.join("v1"),
        OtsSecretSeed::from_master_seed(&[0xD1u8; 32]),
        Network::Mainnet,
        4,
        None,
        0,
    )
    .unwrap();
    let mut cons_verifier = WotsConsensusAuthVerifier::new(chain_id);
    cons_verifier.register_validator(0, ks0.public_key());
    cons_verifier.register_validator(1, ks1.public_key());

    let gw_pks2: Vec<vernam_rs::safety_finality::HashOtsPublicKey> = (0..4u64)
        .map(|vid| {
            vernam_rs::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                vid,
                [0x71 + vid as u8; 32],
                4,
            )
            .public_key()
        })
        .collect();
    let gw = StatelessRpcGateway::bind(
        RpcGatewayConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            upstream_nodes: Vec::new(),
            committee_size: 4, // f = 1
            checkpoints: Vec::new(),
        },
        gw_pks2,
    )
    .unwrap();

    let hdr_a = BlockHeader {
        shard_id: 0,
        height: 10,
        epoch: 1,
        view: 0,
        proposer_id: 0,
        prev_header_hash: [0xAAu8; 32],
        tx_root: [0x11u8; 32],
        state_root: [0x22u8; 32],
        validator_set_root: [0x33u8; 32],
        nullifier_root: [0x44u8; 32],
        total_minted: 500 * VERN_PER_VRNM,
        total_burned: 0,
        circulating_supply: 500 * VERN_PER_VRNM,
        timestamp_secs: 10,
    };
    let mut hdr_b = hdr_a.clone();
    hdr_b.state_root = [0xFFu8; 32];

    let msg_a = hdr_a.vote_sign_bytes(VotePhase::Commit);
    let msg_b = hdr_b.vote_sign_bytes(VotePhase::Commit);

    // 1st equivocator (<= f = 1) -> SlashValidator (network stays live, offender slashed 100%)
    let action0 = gw
        .state()
        .lock()
        .unwrap()
        .ingest_fraud_proof(
            FraudProof::Equivocation(EquivocationProof {
                validator_id: 0,
                height: 10,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                header_a: hdr_a.clone(),
                sig_a: WotsConsensusAuthVerifier::sign_vote_wots(&mut ks0, 0, chain_id, &msg_a)
                    .unwrap(),
                header_b: hdr_b.clone(),
                sig_b: WotsConsensusAuthVerifier::sign_vote_wots(&mut ks0, 0, chain_id, &msg_b)
                    .unwrap(),
            }),
            &cons_verifier,
        )
        .expect("gateway ingests V0 WOTS+ equivocation proof");
    assert!(matches!(action0, FraudAction::SlashValidators { .. }));
    assert!(!gw.state().lock().unwrap().freeze_status().frozen);

    // 2nd equivocator (> f = 1, BFT safety violated!) -> SlashAndSafetyFreeze!
    let action1 = gw
        .state()
        .lock()
        .unwrap()
        .ingest_fraud_proof(
            FraudProof::Equivocation(EquivocationProof {
                validator_id: 1,
                height: 10,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                header_a: hdr_a,
                sig_a: WotsConsensusAuthVerifier::sign_vote_wots(&mut ks1, 1, chain_id, &msg_a)
                    .unwrap(),
                header_b: hdr_b,
                sig_b: WotsConsensusAuthVerifier::sign_vote_wots(&mut ks1, 1, chain_id, &msg_b)
                    .unwrap(),
            }),
            &cons_verifier,
        )
        .expect("gateway ingests V1 WOTS+ equivocation proof");
    assert!(matches!(action1, FraudAction::SlashAndSafetyFreeze { .. }));
    assert!(gw.state().lock().unwrap().freeze_status().frozen);
    assert_eq!(gw.state().lock().unwrap().freeze_status().slashed_equivocators.len(), 2);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v3_verifier_security_regressions() {
    use vernam_rs::ots_sig::{TxDomain, UnsignedTx};
    use vernam_rs::safety_finality::{
        ConsensusAuthVerifier, HashOtsValidatorKey, TxAuthVerifier as SafetyTxAuthVerifier,
        ValidatorAuthRegistry, ValidatorVoteSig, cw_vote_tag_it,
    };
    use vernam_rs::state_validity::TxAuthVerifier as StateTxAuthVerifier;

    let tmp = fresh_temp_dir("verifier_regressions");
    let chain_id = Network::Mainnet.chain_id();

    // 1. Cross-lane domain confusion & fail-closed checks in UnifiedTxAuthVerifier.
    let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
        tmp.join("alice"),
        OtsSecretSeed::from_master_seed(&[0x55u8; 32]),
        Network::Mainnet,
        4,
        None,
        0,
    )
    .unwrap();
    let sender = ks.address();
    let recip = VernamAddress::from_bytes([0x66u8; 32]);
    let express_tx = UnsignedTx::express(Network::Mainnet, sender, recip, 1_000, 10, 0, 100);
    let signed_express = ks.sign_tx_crash_safe(&express_tx, None).unwrap();
    let pub_verifier = UnifiedTxAuthVerifier::public_ots(chain_id, 1);

    // Valid as ExpressTransfer...
    let mut vtx = signed_tx_to_validated_tx(&signed_express).unwrap();
    assert!(StateTxAuthVerifier::verify_tx_auth(&pub_verifier, &vtx).is_ok());
    // ...MUST FAIL if replayed as ShieldWithdraw, ShieldDeposit, or MintSubsidy!
    for bad_kind in [TxKind::ShieldWithdraw, TxKind::ShieldDeposit, TxKind::MintSubsidy] {
        vtx.kind = bad_kind;
        assert!(
            StateTxAuthVerifier::verify_tx_auth(&pub_verifier, &vtx).is_err(),
            "Express SignedTx must NEVER verify under {bad_kind:?}"
        );
    }

    // SafetyTxAuthVerifier MUST fail closed on empty tx_bytes or wrong sender length!
    let proof_bytes = signed_express.to_bytes();
    assert!(
        SafetyTxAuthVerifier::verify_tx_auth(&pub_verifier, &[], sender.as_bytes(), &proof_bytes)
            .is_err(),
        "empty tx_bytes must fail closed"
    );
    assert!(
        SafetyTxAuthVerifier::verify_tx_auth(
            &pub_verifier,
            &express_tx.canonical_signing_bytes(),
            &[0u8; 16],
            &proof_bytes
        )
        .is_err(),
        "non-32-byte sender must fail closed"
    );

    // 2. Single-use IT consensus shares + zero `ots_ok || it_ok` bypass in BOTH
    //    WotsConsensusAuthVerifier AND ValidatorAuthRegistry.
    let r = 0x1122_3344_5566_7788u128;
    let s = 0x8877_6655_4433_2211u128;
    let msg1 = b"vote_height_1_block_A";
    let msg2 = b"vote_height_2_block_B";

    // (a) WotsConsensusAuthVerifier
    let mut wots_reg = WotsConsensusAuthVerifier::new(chain_id);
    wots_reg.register_validator(0, ks.public_key());
    wots_reg.register_local_it_share(0, r, s).unwrap();
    let forged_it_only = ValidatorVoteSig {
        validator_id: 0,
        ots_sig_bytes: Vec::new(), // invalid/empty OTS!
        uss_tag: Some(cw_vote_tag_it(r, s, msg1)),
    };
    assert!(
        !wots_reg.verify_validator_vote(0, msg1, &forged_it_only),
        "IT tag alone must NEVER bypass OTS check even when require_hybrid_dual == false"
    );
    wots_reg.require_hybrid_dual = true;
    let valid_h1 = WotsConsensusAuthVerifier::sign_vote_hybrid(&mut ks, 0, chain_id, msg1, r, s)
        .unwrap();
    assert!(wots_reg.verify_validator_vote(0, msg1, &valid_h1));
    assert_eq!(wots_reg.remaining_local_it_shares(0), 0, "IT share must burn on first use");
    // Idempotent re-check of exact same msg1 passes...
    assert!(wots_reg.verify_validator_vote(0, msg1, &valid_h1));
    // ...but reusing the SAME (r, s) on a second distinct msg2 MUST FAIL!
    let reuse_h2 = WotsConsensusAuthVerifier::sign_vote_hybrid(&mut ks, 0, chain_id, msg2, r, s)
        .unwrap();
    assert!(
        !wots_reg.verify_validator_vote(0, msg2, &reuse_h2),
        "static (r, s) reuse on distinct msg2 must fail"
    );

    // (b) ValidatorAuthRegistry
    let hk = HashOtsValidatorKey::from_seed(0, [0x99u8; 32]);
    let mut reg = ValidatorAuthRegistry::new();
    reg.register_public_key(hk.public_key());
    reg.register_local_it_share(0, r, s).unwrap();
    assert!(
        !reg.verify_validator_vote(0, msg1, &forged_it_only),
        "ValidatorAuthRegistry must never allow IT-only bypass of OTS"
    );
    reg.require_hybrid_dual = true;
    let mut hv1 = hk.sign_message(msg1);
    hv1.uss_tag = Some(cw_vote_tag_it(r, s, msg1));
    assert!(reg.verify_validator_vote(0, msg1, &hv1));
    assert_eq!(reg.remaining_local_it_shares(0), 0);
    let mut hv2 = hk.sign_message(msg2);
    hv2.uss_tag = Some(cw_vote_tag_it(r, s, msg2));
    assert!(
        !reg.verify_validator_vote(0, msg2, &hv2),
        "ValidatorAuthRegistry must reject (r, s) reuse on distinct msg2"
    );

    // 3. Invalid TxDomain (KeyRotate) on POST /tx/signed rejected with 400 Bad Request!
    let server = TestnetServer::bind(TestnetConfig {
        bind_addr: "127.0.0.1:0".to_string(),
        data_dir: None,
        ..TestnetConfig::default()
    })
    .unwrap();
    let srv_addr = server.local_addr().unwrap();
    let handle = thread::spawn(move || server.serve_n_requests(1));
    let mut bad_domain_tx = UnsignedTx::express(Network::Mainnet, sender, recip, 100, 10, 0, 0);
    bad_domain_tx.domain = TxDomain::KeyRotate;
    let signed_bad_domain = ks.sign_tx_crash_safe(&bad_domain_tx, None).unwrap();
    let rpc = WalletRpcClient::new(&format!("http://{srv_addr}")).unwrap();
    let err = rpc
        .submit_signed_tx(&signed_bad_domain)
        .expect_err("KeyRotate domain must be rejected on POST /tx/signed");
    assert!(err.to_string().contains("400"), "expected 400 Bad Request, got: {err}");
    handle.join().unwrap();

    let _ = fs::remove_dir_all(&tmp);
}
