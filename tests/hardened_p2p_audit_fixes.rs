//! External Audit Acceptance Tests (Findings 1-5) for the Hardened P2P-to-Kernel Bridge.
//!
//! Proves all 5 High-severity findings are permanently fixed:
//! 1. Empty genesis zero-supply parity between outer P2P and Ring 0 `DurableKernel` across reopen.
//! 2. Exact header-vs-local execution reconciliation (`state_root`, `nullifier_root`,
//!    `circulating_supply`, `total_burned`) with 1-bit tamper rejection and zero state mutation.
//! 3. Spendable validator fee-reward crediting with exact conservation and full survival across reopen.
//! 4. Production authenticated peer boot catch-up (`POST /p2p/boot_ack` +
//!    `P2pNode::run_authenticated_peer_catchup`) and crash height reconciliation against `DurableKernel`.
//! 5. WAL-backed durable `HashOtsValidatorKey` transport-cert signing with zero WOTS+ leaf reuse
//!    across restarts.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use vernam_rs::address::{Network, VernamAddress};
use vernam_rs::ots_sig::{
    AuthTier, OtsMerkleTree, OtsSecretSeed, SignedTx, TxAuthProof, TxDomain, UnsignedTx,
};
use vernam_rs::p2p_node::{
    BlockSealKey, P2pBlock, P2pNode, P2pNodeConfig, TREASURY_ACCOUNT_ID,
    validator_fee_reward_address,
};
use vernam_rs::safety_finality::{
    BlockHeader, HashOtsPublicKey, HashOtsValidatorKey, QuorumCertificate, VotePhase,
};
use vernam_rs::storage::LiveDurableKernelGuard;

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let pid = std::process::id();
        let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vernam_audit_fix_{label}_{pid}_{nanos}_{seq}"
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}

fn make_signed_tx_hex(
    seed: &OtsSecretSeed,
    tree: &OtsMerkleTree,
    chain_id: u64,
    recipient: VernamAddress,
    amount: u64,
    fee: u64,
    leaf: u32,
    nonce: u64,
) -> String {
    let utx = UnsignedTx {
        version: 1,
        chain_id,
        domain: TxDomain::Express,
        sender: tree.address(),
        recipient,
        amount,
        fee,
        nonce,
        expiry_height: 100,
        payload_hash: [0u8; 32],
    };
    let msg = utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
    let sig = tree
        .sign_leaf_raw(seed, leaf, utx.domain, utx.chain_id, &msg)
        .unwrap();
    let signed = SignedTx {
        tx: utx,
        auth: TxAuthProof::OtsHash {
            sender_pubkey: tree.public_key(),
            sig,
        },
    };
    hex_encode(&signed.to_bytes())
}

fn sign_qc(header: &BlockHeader, vkeys: &[HashOtsValidatorKey]) -> QuorumCertificate {
    let msg = header.vote_sign_bytes(VotePhase::Commit);
    QuorumCertificate {
        height: header.height,
        view: header.view,
        phase: VotePhase::Commit,
        header_hash: header.header_hash(),
        signatures: vkeys[0..3].iter().map(|k| k.sign_message(&msg)).collect(),
    }
}

fn copy_dir_recursive(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let src_path = entry.path();
        let dst_path = dst.join(entry.file_name());
        if src_path.is_dir() {
            copy_dir_recursive(&src_path, &dst_path);
        } else if src_path.is_file() {
            fs::copy(&src_path, &dst_path).unwrap();
        }
    }
}

// =============================================================================
// Finding 1: Empty Genesis Zero-Supply Parity & Reopen
// =============================================================================

#[test]
fn test_f1_empty_genesis_zero_supply_parity_and_reopen() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mainnet_genesis_raw = fs::read_to_string(manifest_dir.join("genesis/mainnet.json"))
        .expect("genesis/mainnet.json must exist");
    assert!(
        mainnet_genesis_raw.contains("\"premine_vern\": 0"),
        "genesis/mainnet.json must specify zero premine"
    );
    assert!(
        mainnet_genesis_raw.contains("\"initial_allocations\": []"),
        "genesis/mainnet.json must specify empty initial_allocations"
    );

    let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
        .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x41u8.wrapping_add(id as u8); 32], 5))
        .collect();
    let pubkeys: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();
    let seal_key = BlockSealKey::generate();
    let dir = TempDirGuard::new("f1_genesis_zero");

    // 1. Fresh mainnet hardened node with empty genesis allocations.
    {
        let node = P2pNode::bind_hardened_with_network(
            P2pNodeConfig {
                node_id: 1,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            pubkeys.clone(),
            Network::Mainnet,
        )
        .unwrap();
        node.enable_persistence(dir.path().to_path_buf()).unwrap();

        let st_arc = node.state();
        let st = st_arc.lock().unwrap();
        assert_eq!(st.chain_id, Network::Mainnet.chain_id());
        assert!(st.address_balances.is_empty());
        assert_eq!(st.balance_of(TREASURY_ACCOUNT_ID), 0);
        assert_eq!(st.current_circulating_supply(), 0);
        assert_eq!(st.total_fees_burned, 0);
        assert_eq!(st.total_fees_rewarded, 0);

        let dk = st.durable_kernel().expect("DurableKernel must be active");
        let supply = dk.header().supply();
        assert_eq!(supply.total_minted, 0, "kernel total_minted must be 0");
        assert_eq!(supply.circulating_supply, 0, "kernel circulating_supply must be 0");
        assert_eq!(supply.liquid_supply, 0, "kernel liquid_supply must be 0");
        assert_eq!(supply.total_burned, 0, "kernel total_burned must be 0");
        assert_eq!(dk.header().express_balances_sum(), 0, "kernel express_balances_sum must be 0");
        assert_eq!(dk.last_qc_circulating_supply(), 0);
        drop(st);
        node.stop();
    }

    // 2. Close + reopen from disk: both outer P2P and DurableKernel MUST remain 0.
    {
        let reopened = P2pNode::bind_hardened_with_network(
            P2pNodeConfig {
                node_id: 1,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key),
            },
            pubkeys,
            Network::Mainnet,
        )
        .unwrap();
        reopened.enable_persistence(dir.path().to_path_buf()).unwrap();

        let st_arc = reopened.state();
        let st = st_arc.lock().unwrap();
        assert!(st.address_balances.is_empty());
        assert_eq!(st.balance_of(TREASURY_ACCOUNT_ID), 0);
        assert_eq!(st.current_circulating_supply(), 0);

        let dk = st.durable_kernel().expect("reopened DurableKernel must be active");
        let supply = dk.header().supply();
        assert_eq!(supply.total_minted, 0, "reopened kernel total_minted must stay 0");
        assert_eq!(supply.circulating_supply, 0, "reopened kernel circulating_supply must stay 0");
        assert_eq!(dk.header().express_balances_sum(), 0, "reopened express_balances_sum must stay 0");
        drop(st);
        reopened.stop();
    }

    // 3. Direct storage guard check: open_or_genesis_qc_bridge with &[] must also stay 0.
    let direct_dir = TempDirGuard::new("f1_direct_bridge");
    let seed = [0x7Au8; 32];
    {
        let dk = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
            direct_dir.path(),
            Network::Mainnet.chain_id(),
            seed,
            &[],
        )
        .unwrap();
        assert_eq!(dk.header().supply().total_minted, 0);
        assert_eq!(dk.header().supply().circulating_supply, 0);
        assert_eq!(dk.header().express_balances_sum(), 0);
    }
    {
        let dk_re = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
            direct_dir.path(),
            Network::Mainnet.chain_id(),
            seed,
            &[],
        )
        .unwrap();
        assert_eq!(dk_re.header().supply().total_minted, 0);
        assert_eq!(dk_re.header().supply().circulating_supply, 0);
        assert_eq!(dk_re.header().express_balances_sum(), 0);
    }
}

// =============================================================================
// Finding 2: Hardened P2P Header vs Local Execution Reconciliation
// =============================================================================

#[test]
fn test_f2_header_reconciliation_exact_match_and_tamper_reject() {
    let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
        .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x51u8.wrapping_add(id as u8); 32], 6))
        .collect();
    let pubkeys: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();
    let seal_key = BlockSealKey::generate();
    let dir = TempDirGuard::new("f2_reconcile");

    let sender_seed = OtsSecretSeed::from_master_seed(&[0x91u8; 32]);
    let sender_tree =
        OtsMerkleTree::from_seed(&sender_seed, sender_seed.derive_pub_seed(), 4).unwrap();
    let sender_addr = sender_tree.address();
    let recip_addr = VernamAddress::from_bytes([0x92u8; 32]);

    let stx_hex = make_signed_tx_hex(
        &sender_seed,
        &sender_tree,
        Network::Testnet.chain_id(),
        recip_addr,
        25_000,
        10_000,
        0,
        1,
    );
    let blk1 = P2pBlock::seal_with_signed_txs(
        1,
        0,
        &[0u8; 16],
        now_secs(),
        vec![],
        vec![stx_hex],
        &seal_key,
    );

    let expected_sr;
    let expected_nr;
    let expected_cs;
    let expected_tb;

    {
        let node = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 20,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            pubkeys.clone(),
        )
        .unwrap();
        node.enable_persistence(dir.path().to_path_buf()).unwrap();

        let st_arc = node.state();
        let mut st = st_arc.lock().unwrap();
        st.address_balances.insert(sender_addr, 100_000);

        let (sr, nr, cs, tb) = st.preview_qc_post_state_commitments(&blk1).unwrap();
        expected_sr = sr;
        expected_nr = nr;
        expected_cs = cs;
        expected_tb = tb;

        let base_hdr = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 1,
            proposer_id: 0,
            timestamp_secs: blk1.timestamp_secs,
            prev_header_hash: [0u8; 32],
            state_root: sr,
            tx_root: blk1.compute_tx_root(),
            nullifier_root: nr,
            validator_set_root: [0x33u8; 32],
            total_minted: cs + tb,
            total_burned: tb,
            circulating_supply: cs,
        };

        // Tamper 1: flip 1 bit in header.state_root -> MUST reject with zero state mutation!
        {
            let mut bad_sr_hdr = base_hdr.clone();
            bad_sr_hdr.state_root[0] ^= 0x01;
            let bad_qc = sign_qc(&bad_sr_hdr, &vkeys);
            let err = st
                .certify_and_accept_qc_block(blk1.clone(), bad_sr_hdr, bad_qc)
                .expect_err("1-bit tampered state_root must be rejected");
            assert!(
                err.contains("state_root") || err.contains("reconciliation"),
                "unexpected error for tampered state_root: {err}"
            );
            assert_eq!(st.height, 0);
            assert_eq!(st.address_balances.get(&sender_addr).copied(), Some(100_000));
            assert_eq!(st.address_balances.get(&recip_addr).copied(), None);
            assert!(st.spent_nullifiers.is_empty());
            assert!(st.qc_headers.is_empty());
            assert!(st.finality_guard.locked_header(1).is_none());
            assert_eq!(st.durable_kernel().unwrap().height(), 0);
        }

        // Tamper 2: flip 1 bit in header.nullifier_root -> MUST reject with zero state mutation!
        {
            let mut bad_nr_hdr = base_hdr.clone();
            bad_nr_hdr.nullifier_root[31] ^= 0x01;
            let bad_qc = sign_qc(&bad_nr_hdr, &vkeys);
            let err = st
                .certify_and_accept_qc_block(blk1.clone(), bad_nr_hdr, bad_qc)
                .expect_err("1-bit tampered nullifier_root must be rejected");
            assert!(
                err.contains("nullifier_root") || err.contains("reconciliation"),
                "unexpected error for tampered nullifier_root: {err}"
            );
            assert_eq!(st.height, 0);
            assert_eq!(st.address_balances.get(&sender_addr).copied(), Some(100_000));
            assert!(st.spent_nullifiers.is_empty());
            assert!(st.finality_guard.locked_header(1).is_none());
            assert_eq!(st.durable_kernel().unwrap().height(), 0);
        }

        // Tamper 3: flip 1 bit in header.circulating_supply (and keep circulating + burned == minted
        // so only local execution reconciliation catches it!) -> MUST reject with zero state mutation!
        {
            let mut bad_cs_hdr = base_hdr.clone();
            bad_cs_hdr.circulating_supply ^= 1;
            bad_cs_hdr.total_minted = bad_cs_hdr.circulating_supply + bad_cs_hdr.total_burned;
            let bad_qc = sign_qc(&bad_cs_hdr, &vkeys);
            let err = st
                .certify_and_accept_qc_block(blk1.clone(), bad_cs_hdr, bad_qc)
                .expect_err("1-bit tampered circulating_supply must be rejected");
            assert!(
                err.contains("circulating_supply") || err.contains("reconciliation"),
                "unexpected error for tampered circulating_supply: {err}"
            );
            assert_eq!(st.height, 0);
            assert_eq!(st.address_balances.get(&sender_addr).copied(), Some(100_000));
            assert!(st.spent_nullifiers.is_empty());
            assert!(st.finality_guard.locked_header(1).is_none());
            assert_eq!(st.durable_kernel().unwrap().height(), 0);
        }

        // Honest reconciled header -> MUST commit cleanly and match across header, local state, and kernel!
        let good_qc = sign_qc(&base_hdr, &vkeys);
        assert!(
            st.certify_and_accept_qc_block(blk1, base_hdr.clone(), good_qc)
                .expect("honest reconciled QC block must commit")
        );
        assert_eq!(st.height, 1);
        assert_eq!(st.current_state_root(), base_hdr.state_root);
        assert_eq!(st.current_nullifier_root(), base_hdr.nullifier_root);
        assert_eq!(st.current_circulating_supply(), base_hdr.circulating_supply);
        assert_eq!(st.total_fees_burned, base_hdr.total_burned);

        let dk = st.durable_kernel().unwrap();
        assert_eq!(dk.height(), 1);
        assert_eq!(dk.last_qc_state_root(), Some(expected_sr));
        assert_eq!(dk.last_qc_nullifier_root(), Some(expected_nr));
        assert_eq!(dk.last_qc_circulating_supply(), expected_cs);
        assert_eq!(dk.last_qc_total_burned(), expected_tb);
        drop(st);
        node.stop();
    }

    // Reopen from disk and assert exact commitment parity across reopened state and reopened kernel!
    {
        let reopened = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 20,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key),
            },
            pubkeys,
        )
        .unwrap();
        reopened.enable_persistence(dir.path().to_path_buf()).unwrap();

        let st_arc = reopened.state();
        let st = st_arc.lock().unwrap();
        assert_eq!(st.height, 1);
        assert_eq!(st.current_state_root(), expected_sr);
        assert_eq!(st.current_nullifier_root(), expected_nr);
        assert_eq!(st.current_circulating_supply(), expected_cs);
        assert_eq!(st.total_fees_burned, expected_tb);

        let dk = st.durable_kernel().unwrap();
        assert_eq!(dk.height(), 1);
        assert_eq!(dk.last_qc_state_root(), Some(expected_sr));
        assert_eq!(dk.last_qc_nullifier_root(), Some(expected_nr));
        assert_eq!(dk.last_qc_circulating_supply(), expected_cs);
        assert_eq!(dk.last_qc_total_burned(), expected_tb);
        drop(st);
        reopened.stop();
    }
}

// =============================================================================
// Finding 3: Signed-Transfer Fee Reward Credited & Survives Reopen
// =============================================================================

#[test]
fn test_f3_signed_transfer_fee_reward_credited_and_survives_reopen() {
    let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
        .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x61u8.wrapping_add(id as u8); 32], 6))
        .collect();
    let pubkeys: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();
    let seal_key = BlockSealKey::generate();
    let dir = TempDirGuard::new("f3_fee_rewards");

    let payer_seed = OtsSecretSeed::from_master_seed(&[0xA1u8; 32]);
    let payer_tree =
        OtsMerkleTree::from_seed(&payer_seed, payer_seed.derive_pub_seed(), 4).unwrap();
    let payer_addr = payer_tree.address();
    let recip_addr = VernamAddress::from_bytes([0xA2u8; 32]);

    // Validator 0 has a real spendable OtsMerkleTree reward address so we can prove spendability!
    let val0_seed = OtsSecretSeed::from_master_seed(&[0xA3u8; 32]);
    let val0_tree = OtsMerkleTree::from_seed(&val0_seed, val0_seed.derive_pub_seed(), 4).unwrap();
    let val0_reward_addr = val0_tree.address();
    let third_party_addr = VernamAddress::from_bytes([0xA4u8; 32]);
    let val1_default_reward_addr = validator_fee_reward_address(1);

    let initial_payer_balance = 200_000u64;
    let amount1 = 50_000u64;
    let fee1 = 20_000u64; // 20% burned = 4_000, 80% rewarded = 16_000
    let burn1 = 4_000u64;
    let reward1 = 16_000u64;

    let amount2 = 5_000u64;
    let fee2 = 10_000u64; // 20% burned = 2_000, 80% rewarded = 8_000
    let burn2 = 2_000u64;
    let reward2 = 8_000u64;

    let expected_payer_bal = initial_payer_balance - (amount1 + fee1);
    let expected_recip_bal = amount1;
    let expected_val0_bal_after_b2 = reward1 - (amount2 + fee2);
    let expected_val1_bal_after_b2 = reward2;
    let expected_total_burned = burn1 + burn2;
    let expected_total_rewarded = reward1 + reward2;

    {
        let node = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 30,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            pubkeys.clone(),
        )
        .unwrap();
        node.enable_persistence(dir.path().to_path_buf()).unwrap();

        let st_arc = node.state();
        let mut st = st_arc.lock().unwrap();
        st.address_balances.insert(payer_addr, initial_payer_balance);
        st.set_validator_reward_address(0, val0_reward_addr);

        // Block #1 (proposed by validator 0): payer -> recipient
        let stx1 = make_signed_tx_hex(
            &payer_seed,
            &payer_tree,
            st.chain_id,
            recip_addr,
            amount1,
            fee1,
            0,
            1,
        );
        let blk1 = P2pBlock::seal_with_signed_txs(
            1,
            0,
            &[0u8; 16],
            now_secs(),
            vec![],
            vec![stx1],
            &seal_key,
        );
        let (sr1, nr1, cs1, tb1) = st.preview_qc_post_state_commitments(&blk1).unwrap();
        let hdr1 = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 1,
            proposer_id: 0,
            timestamp_secs: blk1.timestamp_secs,
            prev_header_hash: [0u8; 32],
            state_root: sr1,
            tx_root: blk1.compute_tx_root(),
            nullifier_root: nr1,
            validator_set_root: [0x33u8; 32],
            total_minted: cs1 + tb1,
            total_burned: tb1,
            circulating_supply: cs1,
        };
        let qc1 = sign_qc(&hdr1, &vkeys);
        assert!(st.certify_and_accept_qc_block(blk1, hdr1.clone(), qc1).unwrap());

        // Exact conservation check on Block #1:
        let payer_debit = initial_payer_balance - st.address_balances[&payer_addr];
        let recip_credit = st.address_balances[&recip_addr];
        let val0_credit = st.address_balances[&val0_reward_addr];
        let burned = st.total_fees_burned;
        assert_eq!(payer_debit, recip_credit + val0_credit + burned);
        assert_eq!(val0_credit, reward1);
        assert_eq!(st.total_fees_rewarded, reward1);
        assert_eq!(burned, burn1);

        // Block #2 (proposed by validator 1): Validator 0 SPENDS its earned fee reward!
        let stx2 = make_signed_tx_hex(
            &val0_seed,
            &val0_tree,
            st.chain_id,
            third_party_addr,
            amount2,
            fee2,
            0,
            1,
        );
        let blk2 = P2pBlock::seal_with_signed_txs(
            2,
            1,
            &st.tip_tag,
            now_secs(),
            vec![],
            vec![stx2],
            &seal_key,
        );
        let (sr2, nr2, cs2, tb2) = st.preview_qc_post_state_commitments(&blk2).unwrap();
        let hdr2 = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 0,
            view: 2,
            proposer_id: 1,
            timestamp_secs: blk2.timestamp_secs,
            prev_header_hash: hdr1.header_hash(),
            state_root: sr2,
            tx_root: blk2.compute_tx_root(),
            nullifier_root: nr2,
            validator_set_root: [0x33u8; 32],
            total_minted: cs2 + tb2,
            total_burned: tb2,
            circulating_supply: cs2,
        };
        let qc2 = sign_qc(&hdr2, &vkeys);
        assert!(st.certify_and_accept_qc_block(blk2, hdr2, qc2).unwrap());

        assert_eq!(st.address_balances[&payer_addr], expected_payer_bal);
        assert_eq!(st.address_balances[&recip_addr], expected_recip_bal);
        assert_eq!(st.address_balances[&val0_reward_addr], expected_val0_bal_after_b2);
        assert_eq!(st.address_balances[&third_party_addr], amount2);
        assert_eq!(st.address_balances[&val1_default_reward_addr], expected_val1_bal_after_b2);
        assert_eq!(st.total_fees_burned, expected_total_burned);
        assert_eq!(st.total_fees_rewarded, expected_total_rewarded);
        assert_eq!(
            st.current_circulating_supply() + st.total_fees_burned,
            initial_payer_balance
        );
        drop(st);
        node.stop();
    }

    // Close + reopen: assert ALL four accounting quantities match identically!
    {
        let reopened = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 30,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key),
            },
            pubkeys,
        )
        .unwrap();
        reopened.enable_persistence(dir.path().to_path_buf()).unwrap();

        let st_arc = reopened.state();
        let st = st_arc.lock().unwrap();
        assert_eq!(st.height, 2);
        assert_eq!(st.address_balances[&payer_addr], expected_payer_bal);
        assert_eq!(st.address_balances[&recip_addr], expected_recip_bal);
        assert_eq!(st.address_balances[&val0_reward_addr], expected_val0_bal_after_b2);
        assert_eq!(st.address_balances[&third_party_addr], amount2);
        assert_eq!(st.address_balances[&val1_default_reward_addr], expected_val1_bal_after_b2);
        assert_eq!(st.total_fees_burned, expected_total_burned);
        assert_eq!(st.total_fees_rewarded, expected_total_rewarded);
        assert_eq!(
            st.current_circulating_supply() + st.total_fees_burned,
            initial_payer_balance
        );
        drop(st);
        reopened.stop();
    }
}

// =============================================================================
// Finding 4: Restarted Hardened P2P Authenticated Peer Catch-Up & Crash Reconcile
// =============================================================================

#[test]
fn test_f4_restart_authenticated_catchup_and_crash_reconciliation() {
    let dir_peers = TempDirGuard::new("f4_peers");
    let dir_target = TempDirGuard::new("f4_target");
    let chain_id = Network::Testnet.chain_id();

    // Create 4 validator keys (V0..V2 backed by durable WALs for live peer servers, V3 as 4th pubkey).
    let mut peer_vkeys: Vec<HashOtsValidatorKey> = Vec::new();
    for id in 0..3u64 {
        let vk = HashOtsValidatorKey::open_durable_with_height(
            id,
            [0x71u8.wrapping_add(id as u8); 32],
            6,
            chain_id,
            dir_peers.path().join(format!("wal_v{id}")),
        )
        .unwrap();
        peer_vkeys.push(vk);
    }
    let v3_key = HashOtsValidatorKey::from_seed_with_height(3, [0x74u8; 32], 6);

    let mut pubkeys: Vec<HashOtsPublicKey> = peer_vkeys.iter().map(|k| k.public_key()).collect();
    pubkeys.push(v3_key.public_key());

    let seal_key = BlockSealKey::generate();
    let sender_seed = OtsSecretSeed::from_master_seed(&[0xB1u8; 32]);
    let sender_tree =
        OtsMerkleTree::from_seed(&sender_seed, sender_seed.derive_pub_seed(), 4).unwrap();
    let sender_addr = sender_tree.address();
    let recip_addr = VernamAddress::from_bytes([0xB2u8; 32]);

    let stx1 = make_signed_tx_hex(&sender_seed, &sender_tree, chain_id, recip_addr, 1_000, 10_000, 0, 1);
    let stx2 = make_signed_tx_hex(&sender_seed, &sender_tree, chain_id, recip_addr, 2_000, 10_000, 1, 2);

    let blk1 = P2pBlock::seal_with_signed_txs(1, 0, &[0u8; 16], now_secs(), vec![], vec![stx1], &seal_key);

    // Boot 3 live hardened validator peer nodes serving `POST /p2p/boot_ack`.
    let mut peer_nodes: Vec<P2pNode> = Vec::new();
    let mut peer_addrs: Vec<String> = Vec::new();
    for (idx, vk) in peer_vkeys.into_iter().enumerate() {
        let pnode = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: idx as u64,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            pubkeys.clone(),
        )
        .unwrap();
        pnode
            .enable_persistence(dir_peers.path().join(format!("peer_data_{idx}")))
            .unwrap();
        let cert_leaf = pnode.set_durable_local_validator_key(vk).unwrap();
        assert_eq!(cert_leaf, 0);
        pnode.start_server().unwrap();
        peer_addrs.push(pnode.local_addr().to_string());
        peer_nodes.push(pnode);
    }

    // Separate signing handles at fresh leaf indices for building block QCs (simulating committee consensus).
    let qc_signers: Vec<HashOtsValidatorKey> = (0..3u64)
        .map(|id| {
            let k = HashOtsValidatorKey::from_seed_with_height(
                id,
                [0x71u8.wrapping_add(id as u8); 32],
                6,
            );
            k.advance_next_leaf_to(32);
            k
        })
        .collect();

    // Commit block #1 on target node AND all 3 live validator peers.
    let hdr1;
    let qc1;
    {
        let target = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 40,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: peer_addrs.clone(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            pubkeys.clone(),
        )
        .unwrap();
        target
            .enable_persistence(dir_target.path().to_path_buf())
            .unwrap();

        {
            let st_arc = target.state();
            let mut st = st_arc.lock().unwrap();
            st.address_balances.insert(sender_addr, 100_000);
            let (sr1, nr1, cs1, tb1) = st.preview_qc_post_state_commitments(&blk1).unwrap();
            hdr1 = BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: 0,
                view: 1,
                proposer_id: 0,
                timestamp_secs: blk1.timestamp_secs,
                prev_header_hash: [0u8; 32],
                state_root: sr1,
                tx_root: blk1.compute_tx_root(),
                nullifier_root: nr1,
                validator_set_root: [0x33u8; 32],
                total_minted: cs1 + tb1,
                total_burned: tb1,
                circulating_supply: cs1,
            };
            qc1 = sign_qc(&hdr1, &qc_signers);
            assert!(
                st.certify_and_accept_qc_block(blk1.clone(), hdr1.clone(), qc1.clone())
                    .unwrap()
            );
        }
        target.stop();
    }

    for pnode in &peer_nodes {
        let st_arc = pnode.state();
        let mut st = st_arc.lock().unwrap();
        st.address_balances.insert(sender_addr, 100_000);
        assert!(
            st.certify_and_accept_qc_block(blk1.clone(), hdr1.clone(), qc1.clone())
                .unwrap()
        );
    }

    // Restart target node from disk: Boot Catch-Up Barrier MUST be active, then production
    // `run_authenticated_peer_catchup()` MUST clear it over live TCP `POST /p2p/boot_ack`!
    {
        let restarted = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 40,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: peer_addrs.clone(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            pubkeys.clone(),
        )
        .unwrap();
        restarted
            .enable_persistence(dir_target.path().to_path_buf())
            .unwrap();

        let blk2 = P2pBlock::seal_with_signed_txs(
            2,
            0,
            &restarted.state().lock().unwrap().tip_tag,
            now_secs(),
            vec![],
            vec![stx2.clone()],
            &seal_key,
        );
        let (sr2, nr2, cs2, tb2) = restarted
            .state()
            .lock()
            .unwrap()
            .preview_qc_post_state_commitments(&blk2)
            .unwrap();
        let hdr2 = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 0,
            view: 2,
            proposer_id: 0,
            timestamp_secs: blk2.timestamp_secs,
            prev_header_hash: hdr1.header_hash(),
            state_root: sr2,
            tx_root: blk2.compute_tx_root(),
            nullifier_root: nr2,
            validator_set_root: [0x33u8; 32],
            total_minted: cs2 + tb2,
            total_burned: tb2,
            circulating_supply: cs2,
        };
        let qc2 = sign_qc(&hdr2, &qc_signers);

        // Before catch-up: Boot Catch-Up Barrier MUST block block #2!
        {
            let st_arc = restarted.state();
            let mut st = st_arc.lock().unwrap();
            assert!(st.durable_kernel().unwrap().is_boot_sync_pending());
            let err = st
                .certify_and_accept_qc_block(blk2.clone(), hdr2.clone(), qc2.clone())
                .expect_err("restarted node must block commits until authenticated catch-up runs");
            assert!(
                err.contains("Boot Catch-Up Barrier"),
                "expected Boot Catch-Up Barrier error, got: {err}"
            );
        }

        // Run production authenticated peer catch-up over real TCP `POST /p2p/boot_ack`!
        let ack_count = restarted
            .run_authenticated_peer_catchup()
            .expect("production run_authenticated_peer_catchup must unlock barrier cleanly");
        assert!(ack_count >= 3, "must verify >= 2f+1 peer acks, got {ack_count}");

        {
            let st_arc = restarted.state();
            let mut st = st_arc.lock().unwrap();
            assert!(
                !st.durable_kernel().unwrap().is_boot_sync_pending(),
                "Boot Catch-Up Barrier must be cleared after authenticated peer catch-up"
            );
            assert!(
                st.certify_and_accept_qc_block(blk2, hdr2, qc2)
                    .expect("block #2 must commit cleanly after production catch-up")
            );
            assert_eq!(st.height, 2);
            assert_eq!(st.durable_kernel().unwrap().height(), 2);
        }
        restarted.stop();
    }

    for pnode in peer_nodes {
        pnode.stop();
    }

    // Part B: Simulated crash mismatch where outer `blocks.json` + `address_state.bin` are at
    // height 2 while authoritative `nest_durable_kernel` is at height 1 -> reopen MUST reconcile
    // cleanly back to authoritative kernel height 1 and matching state_root!
    let dir_crash = TempDirGuard::new("f4_crash_reconcile");
    let kernel_h1_backup = TempDirGuard::new("f4_kernel_h1_backup");
    let expected_h1_state_root;
    {
        let node = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 41,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            pubkeys.clone(),
        )
        .unwrap();
        node.enable_persistence(dir_crash.path().to_path_buf()).unwrap();

        let st_arc = node.state();
        let mut st = st_arc.lock().unwrap();
        st.address_balances.insert(sender_addr, 100_000);
        assert!(
            st.certify_and_accept_qc_block(blk1.clone(), hdr1.clone(), qc1.clone())
                .unwrap()
        );
        expected_h1_state_root = st.current_state_root();
        // Snapshot authoritative Ring 0 `nest_durable_kernel` at height 1.
        copy_dir_recursive(
            &dir_crash.path().join("nest_durable_kernel"),
            kernel_h1_backup.path(),
        );

        // Advance to height 2 so outer `blocks.json` & `address_state.bin` reach height 2
        // (and `address_state.prev.bin` retains height 1).
        let blk2_c = P2pBlock::seal_with_signed_txs(
            2,
            0,
            &st.tip_tag,
            now_secs(),
            vec![],
            vec![stx2],
            &seal_key,
        );
        let (sr2, nr2, cs2, tb2) = st.preview_qc_post_state_commitments(&blk2_c).unwrap();
        let hdr2_c = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 0,
            view: 2,
            proposer_id: 0,
            timestamp_secs: blk2_c.timestamp_secs,
            prev_header_hash: hdr1.header_hash(),
            state_root: sr2,
            tx_root: blk2_c.compute_tx_root(),
            nullifier_root: nr2,
            validator_set_root: [0x33u8; 32],
            total_minted: cs2 + tb2,
            total_burned: tb2,
            circulating_supply: cs2,
        };
        let qc2_c = sign_qc(&hdr2_c, &qc_signers);
        assert!(st.certify_and_accept_qc_block(blk2_c, hdr2_c, qc2_c).unwrap());
        assert_eq!(st.height, 2);
        drop(st);
        node.stop();
    }

    // Restore `nest_durable_kernel` back to height 1 while leaving outer files at height 2!
    fs::remove_dir_all(dir_crash.path().join("nest_durable_kernel")).unwrap();
    copy_dir_recursive(
        kernel_h1_backup.path(),
        &dir_crash.path().join("nest_durable_kernel"),
    );

    // Reopen MUST deterministically reconcile outer height, blocks, qc_headers, and state_root
    // to match authoritative Ring 0 DurableKernel height 1!
    {
        let recovered = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 41,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key),
            },
            pubkeys,
        )
        .unwrap();
        recovered
            .enable_persistence(dir_crash.path().to_path_buf())
            .expect("reopen must cleanly reconcile outer crash ahead-of-kernel mismatch");

        let st_arc = recovered.state();
        let st = st_arc.lock().unwrap();
        assert_eq!(st.durable_kernel().unwrap().height(), 1);
        assert_eq!(st.height, 1, "outer height must reconcile to authoritative kernel height 1");
        assert_eq!(st.blocks.len(), 1, "outer blocks.json must truncate uncommitted height 2");
        assert_eq!(st.qc_headers.len(), 1, "outer qc_headers must prune uncommitted height 2");
        assert_eq!(
            st.current_state_root(),
            expected_h1_state_root,
            "reconciled outer state_root must exactly match height-1 kernel commitment"
        );
        assert_eq!(
            st.durable_kernel().unwrap().last_qc_state_root(),
            Some(expected_h1_state_root)
        );
        drop(st);
        recovered.stop();
    }
}

// =============================================================================
// Finding 5: Validator Transport-Signing Key Durable WAL (No WOTS+ Leaf Reuse)
// =============================================================================

#[test]
fn test_f5_validator_transport_cert_durable_wal_no_leaf_reuse() {
    let dir = TempDirGuard::new("f5_validator_wal");
    let wal_dir = dir.path().join("validator_ots_wal");
    let chain_id = Network::Testnet.chain_id();
    let val_seed = [0x88u8; 32];

    let vkeys_pub: Vec<HashOtsPublicKey> = (0..4u64)
        .map(|id| {
            let s = if id == 0 {
                val_seed
            } else {
                [0x88u8.wrapping_add(id as u8); 32]
            };
            HashOtsValidatorKey::from_seed_with_height(id, s, 5).public_key()
        })
        .collect();
    let seal_key = BlockSealKey::generate();

    // 1. Ephemeral non-WAL key MUST be rejected on persistent hardened P2pNode!
    {
        let node = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 50,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            vkeys_pub.clone(),
        )
        .unwrap();
        node.enable_persistence(dir.path().to_path_buf()).unwrap();

        let ephemeral = HashOtsValidatorKey::from_seed_with_height(0, val_seed, 5);
        assert!(!ephemeral.is_durable_wal_backed());
        assert!(ephemeral.sign_durable(b"test").is_err());
        assert!(
            node.set_durable_local_validator_key(ephemeral).is_err(),
            "ephemeral non-WAL validator key must be rejected by set_durable_local_validator_key"
        );
        assert_eq!(node.transport_cert_leaf_index(), None);
        node.stop();
    }

    // 2. Boot #1 with durable WAL-backed key -> transport cert #1 MUST burn leaf 0.
    {
        let node1 = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 50,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            vkeys_pub.clone(),
        )
        .unwrap();
        node1.enable_persistence(dir.path().to_path_buf()).unwrap();

        let durable_k1 =
            HashOtsValidatorKey::open_durable_with_height(0, val_seed, 5, chain_id, &wal_dir)
                .unwrap();
        assert!(durable_k1.is_durable_wal_backed());
        assert_eq!(durable_k1.next_leaf_index(), 0);

        let leaf1 = node1
            .set_durable_local_validator_key(durable_k1)
            .expect("durable WAL key must certify transport identity cleanly");
        assert_eq!(leaf1, 0, "first boot transport cert must consume leaf 0");
        assert_eq!(node1.transport_cert_leaf_index(), Some(0));
        node1.stop();
    }

    // 3. Restart #2 with SAME seed and SAME WAL dir -> transport cert #2 MUST burn leaf 1!
    {
        let node2 = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 50,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            vkeys_pub.clone(),
        )
        .unwrap();
        node2.enable_persistence(dir.path().to_path_buf()).unwrap();

        let durable_k2 =
            HashOtsValidatorKey::open_durable_with_height(0, val_seed, 5, chain_id, &wal_dir)
                .unwrap();
        assert_eq!(
            durable_k2.next_leaf_index(),
            1,
            "reopened WAL key must resume at leaf 1 (never 0)"
        );

        let leaf2 = node2
            .set_durable_local_validator_key(durable_k2)
            .expect("restarted durable WAL key must certify transport identity cleanly");
        assert_eq!(
            leaf2, 1,
            "restarted boot transport cert must consume leaf 1 (never reusing leaf 0!)"
        );
        assert_eq!(node2.transport_cert_leaf_index(), Some(1));
        node2.stop();
    }

    // 4. Restart #3 -> MUST burn leaf 2 (strictly monotonic across every restart!).
    {
        let durable_k3 =
            HashOtsValidatorKey::open_durable_with_height(0, val_seed, 5, chain_id, &wal_dir)
                .unwrap();
        assert_eq!(durable_k3.next_leaf_index(), 2);
        let sig = durable_k3.sign_durable(b"post-restart-cert").unwrap();
        assert_eq!(
            HashOtsValidatorKey::parse_sig_leaf_index(&sig.ots_sig_bytes),
            Some(2)
        );
        assert_eq!(durable_k3.next_leaf_index(), 3);
    }
}
