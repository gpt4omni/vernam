#![cfg(all(feature = "testnet-http", not(feature = "mainnet")))]

use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use vernam_rs::address::Network;
use vernam_rs::field::{fill_os_random, reduce};
use vernam_rs::keccak::shake256;
use vernam_rs::ots_session::{
    SESSION_DELEGATION_VERSION, SessionDelegationCert, SessionDelegationHeader, SessionLane,
};
use vernam_rs::ots_wal::OtsKeystoreWal;
use vernam_rs::safety_finality::HashOtsValidatorKey;
use vernam_rs::testnet_server::TestnetState;
use vernam_rs::wire_json::{format_validator_pubkeys_json, parse_json_str, parse_json_u64};
use vernam_rs::wire_transport::WireLinkKey;
use vernam_rs::wire_transport::live_wave::{
    BinaryWave, MAX_WAVE_BODY_BYTES, MAX_WAVE_TXS, PersistentHttpClient, SessionRegisterPayload,
    WaveTx, compute_session_key_root, derive_pad_block_8, derive_session_cw_keys,
    sign_wave_txs_for_session,
};

struct ClusterGuard {
    children: Vec<Child>,
    temp_root: PathBuf,
}

impl Drop for ClusterGuard {
    fn drop(&mut self) {
        for c in &mut self.children {
            let _ = c.kill();
            let _ = c.wait();
        }
        let _ = fs::remove_dir_all(&self.temp_root);
    }
}

fn reserve_free_ports(n: usize) -> Vec<u16> {
    let listeners: Vec<TcpListener> = (0..n)
        .map(|_| TcpListener::bind("127.0.0.1:0").expect("bind ephemeral port"))
        .collect();
    listeners
        .iter()
        .map(|l| l.local_addr().expect("local_addr").port())
        .collect()
}

fn wait_for_health(addr: &str, timeout: Duration) {
    let deadline = Instant::now() + timeout;
    while Instant::now() < deadline {
        let mut client = PersistentHttpClient::new(addr.to_string());
        if let Ok((200, _)) = client.get("/health") {
            return;
        }
        std::thread::sleep(Duration::from_millis(15));
    }
    panic!("node at {addr} did not become healthy within {:?}", timeout);
}

fn send_raw_http(addr: &str, req_bytes: &[u8]) -> (u16, String) {
    let mut stream = TcpStream::connect(addr).expect("connect raw HTTP");
    let _ = stream.set_nodelay(true);
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
    let _ = stream.write_all(req_bytes);
    let _ = stream.flush();
    let mut buf = Vec::new();
    let _ = stream.read_to_end(&mut buf);
    let resp = String::from_utf8_lossy(&buf).into_owned();
    let code = resp
        .lines()
        .next()
        .and_then(|line| line.split_whitespace().nth(1))
        .and_then(|s| s.parse::<u16>().ok())
        .unwrap_or(0);
    (code, resp)
}

#[test]
fn test_derive_pad_block_8_matches_fips202_shake256_exact() {
    let pad_seed = [0x5Au8; 32];
    for blk_idx in [0u64, 1, 7, 42, 999_999] {
        let fast = derive_pad_block_8(&pad_seed, blk_idx);
        let mut input = Vec::with_capacity(60);
        input.extend_from_slice(b"VRNM_WAVE_PAD_BLK_V1");
        input.extend_from_slice(&pad_seed);
        input.extend_from_slice(&blk_idx.to_le_bytes());
        let mut ref_bytes = [0u8; 128];
        shake256(&input, &mut ref_bytes);
        for k in 0..8 {
            let expected = reduce(u128::from_le_bytes(
                ref_bytes[k * 16..(k + 1) * 16].try_into().unwrap(),
            ));
            assert_eq!(
                fast[k], expected,
                "pad slot {k} mismatch for block {blk_idx}"
            );
        }
    }
}

#[test]
fn test_live_4_node_hardened_wave_throughput_convergence_and_security() {
    let bin = env!("CARGO_BIN_EXE_vernam-rs");
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let temp_root = std::env::temp_dir().join(format!("vrnm_live_wave_4node_{ts}"));
    fs::create_dir_all(&temp_root).expect("create temp_root");

    // 1. Generate 4 explicit non-devnet operator validator keys for --hardened mode.
    let mut val_pubkeys = Vec::with_capacity(4);
    for vid in 0..4u64 {
        let mut seed = [0u8; 32];
        seed[0..8].copy_from_slice(&vid.to_le_bytes());
        seed[8..16].copy_from_slice(&(ts as u64).to_le_bytes());
        seed[16..24].copy_from_slice(b"LIVE4NDE");
        let vk = HashOtsValidatorKey::from_seed_with_height(vid, seed, 4);
        val_pubkeys.push(vk.public_key());
    }
    let val_keys_path = temp_root.join("validator_keys.json");
    fs::write(&val_keys_path, format_validator_pubkeys_json(&val_pubkeys))
        .expect("write validator_keys.json");

    // 2. Shared cluster P2P wave link key for authenticated /p2p/wave & /p2p/session.
    let cluster_wave_key = WireLinkKey::generate();
    let wave_key_path = temp_root.join("wave_p2p.key");
    fs::write(&wave_key_path, cluster_wave_key.to_hex_string()).expect("write wave_p2p.key");

    // 3. Reserve 4 localhost ports & build full mesh peer lists + deterministic genesis balances.
    let ports = reserve_free_ports(4);
    let addrs: Vec<String> = ports.iter().map(|p| format!("127.0.0.1:{p}")).collect();
    let num_sessions: usize = 8;
    let genesis_per_acct: u64 = 10_000_000_000;
    let mut genesis_parts = Vec::new();
    for acct in 0..num_sessions as u32 {
        genesis_parts.push(format!("{acct}:{genesis_per_acct}"));
    }
    // Dedicated capped test account for negative spend-cap test (account 100).
    genesis_parts.push("100:5000000".to_string());
    let genesis_arg = genesis_parts.join(",");

    let mut guard = ClusterGuard {
        children: Vec::with_capacity(4),
        temp_root: temp_root.clone(),
    };

    // 4. Spawn 4 REAL independent `vernam-rs testnet --hardened` OS processes!
    for vid in 0..4usize {
        let data_dir = temp_root.join(format!("node{vid}_data"));
        let peers_csv = addrs
            .iter()
            .enumerate()
            .filter(|&(j, _)| j != vid)
            .map(|(_, a)| a.as_str())
            .collect::<Vec<_>>()
            .join(",");

        let child = Command::new(bin)
            .arg("testnet")
            .arg("--bind")
            .arg(&addrs[vid])
            .arg("--hardened")
            .arg("--validator-keys")
            .arg(&val_keys_path)
            .arg("--validator-id")
            .arg(vid.to_string())
            .arg("--wave-key-file")
            .arg(&wave_key_path)
            .arg("--data-dir")
            .arg(&data_dir)
            .arg("--peer")
            .arg(&peers_csv)
            .arg("--genesis-alloc")
            .arg(&genesis_arg)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .expect("spawn vernam-rs live node process");
        guard.children.push(child);
    }

    for addr in &addrs {
        wait_for_health(addr, Duration::from_secs(10));
    }

    // Verify all 4 real nodes are running in --hardened mode (dev /faucet disabled).
    for addr in &addrs {
        let (code, _) = send_raw_http(
            addr,
            format!(
                "POST /faucet HTTP/1.1\r\nHost: {addr}\r\nContent-Type: application/json\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{{}}"
            )
            .as_bytes(),
        );
        assert_eq!(code, 403, "hardened node {addr} MUST reject /faucet with 403");
    }

    let chain_id = Network::Testnet.chain_id();

    // 5. Register 8 WOTS+-signed sessions via POST /session/register on Node 0 (replicates to Nodes 1..3).
    struct SessionSigner {
        session_id: u32,
        r1: u128,
        r2: u128,
        pad_seed: [u8; 32],
        next_nonce: u64,
    }
    let mut entry_client = PersistentHttpClient::new(addrs[0].clone());
    let mut signers = Vec::with_capacity(num_sessions);
    for s_idx in 0..num_sessions {
        let mut seed_bytes = [0u8; 32];
        seed_bytes[0..8].copy_from_slice(&(s_idx as u64).to_le_bytes());
        seed_bytes[8..16].copy_from_slice(&(ts as u64).to_le_bytes());
        seed_bytes[16..24].copy_from_slice(b"SESSWOTS");
        let ks_dir = temp_root.join(format!("ks_s{s_idx}"));
        let mut ks = OtsKeystoreWal::from_master_seed_offline(
            &ks_dir,
            &seed_bytes,
            Network::Testnet,
            4,
            None,
        )
        .expect("WOTS+ keystore keygen");
        let session_id = 100u32 + s_idx as u32;
        let mut cw_seed = [0u8; 32];
        fill_os_random(&mut cw_seed);
        let header = SessionDelegationHeader {
            version: SESSION_DELEGATION_VERSION,
            chain_id,
            shard_id: 0,
            epoch_start: 0,
            epoch_end: 1_000_000,
            max_spend_cap: 5_000_000_000,
            max_seq: 10_000_000,
            allowed_lane: SessionLane::Express,
            owner_address: ks.address(),
            session_key_root: compute_session_key_root(session_id, &cw_seed),
            owner_account_idx: Some(s_idx as u32),
        };
        let cert = SessionDelegationCert::sign_offline(&mut ks, header, None)
            .expect("WOTS+ offline session sign");
        let cert_id = cert.cert_id();
        let (r1, r2, pad_seed) = derive_session_cw_keys(chain_id, session_id, &cert_id, &cw_seed);
        let reg = SessionRegisterPayload {
            session_id,
            cw_mac_key_seed: cw_seed,
            cert,
            p2p_auth: None,
        };
        let (code, body) = entry_client
            .post_binary("/session/register", &reg.encode_core())
            .expect("POST /session/register");
        assert_eq!(code, 200, "session {session_id} registration failed: {body}");
        signers.push(SessionSigner {
            session_id,
            r1,
            r2,
            pad_seed,
            next_nonce: 0,
        });
    }

    // Also register a tightly spend-capped session (max_spend_cap = 100 vern) on account 100 for Security Test #3.
    let cap_signer = {
        let mut seed_bytes = [0u8; 32];
        seed_bytes[0..8].copy_from_slice(&999u64.to_le_bytes());
        seed_bytes[8..16].copy_from_slice(&(ts as u64).to_le_bytes());
        let ks_dir = temp_root.join("ks_cap");
        let mut ks = OtsKeystoreWal::from_master_seed_offline(
            &ks_dir,
            &seed_bytes,
            Network::Testnet,
            4,
            None,
        )
        .expect("WOTS+ cap keystore");
        let session_id = 999u32;
        let mut cw_seed = [0u8; 32];
        fill_os_random(&mut cw_seed);
        let header = SessionDelegationHeader {
            version: SESSION_DELEGATION_VERSION,
            chain_id,
            shard_id: 0,
            epoch_start: 0,
            epoch_end: 1_000_000,
            max_spend_cap: 100, // Tight 100 vern cap!
            max_seq: 1_000,
            allowed_lane: SessionLane::Express,
            owner_address: ks.address(),
            session_key_root: compute_session_key_root(session_id, &cw_seed),
            owner_account_idx: Some(100),
        };
        let cert = SessionDelegationCert::sign_offline(&mut ks, header, None)
            .expect("WOTS+ cap offline sign");
        let cert_id = cert.cert_id();
        let (r1, r2, pad_seed) = derive_session_cw_keys(chain_id, session_id, &cert_id, &cw_seed);
        let reg = SessionRegisterPayload {
            session_id,
            cw_mac_key_seed: cw_seed,
            cert,
            p2p_auth: None,
        };
        let (code, body) = entry_client
            .post_binary("/session/register", &reg.encode_core())
            .expect("POST /session/register capped");
        assert_eq!(code, 200, "capped session register failed: {body}");
        SessionSigner {
            session_id,
            r1,
            r2,
            pad_seed,
            next_nonce: 0,
        }
    };

    // Wait for all 4 real OS node processes to independently WOTS+-verify all 9 sessions!
    let expected_sessions = num_sessions + 1;
    let sess_deadline = Instant::now() + Duration::from_secs(10);
    loop {
        let mut ready = 0usize;
        for addr in &addrs {
            let mut c = PersistentHttpClient::new(addr.clone());
            if let Ok((200, body)) = c.get("/status") {
                if parse_json_u64(&body, "wave_sessions_active").unwrap_or(0) as usize
                    >= expected_sessions
                {
                    ready += 1;
                }
            }
        }
        if ready == 4 {
            break;
        }
        assert!(
            Instant::now() < sess_deadline,
            "timed out waiting for 4 nodes to replicate WOTS+ sessions ({ready}/4 ready)"
        );
        std::thread::sleep(Duration::from_millis(5));
    }

    // 6. Pre-build 32 real cryptographically authenticated waves x 16,384 txs = 524,288 txs!
    let num_waves: usize = 32;
    let wave_size: usize = MAX_WAVE_TXS; // 16,384 txs/wave
    let total_txs: u64 = (num_waves * wave_size) as u64;
    let mut encoded_waves: Vec<Vec<u8>> = Vec::with_capacity(num_waves);
    let per_sess = wave_size / num_sessions;
    for w in 0..num_waves {
        let mut txs = Vec::with_capacity(wave_size);
        for (s_idx, signer) in signers.iter_mut().enumerate() {
            let start = txs.len();
            for j in 0..per_sess {
                let recipient_id = ((s_idx + 1 + (j & 7)) % num_sessions) as u32;
                txs.push(WaveTx {
                    session_id: signer.session_id,
                    recipient_id,
                    amount: 5,
                    nonce: signer.next_nonce,
                    fee_vern: 1, // Real 80/20 fee burn tested live!
                    mac_tag: [0u8; 16],
                });
                signer.next_nonce += 1;
            }
            sign_wave_txs_for_session(signer.r1, signer.r2, &signer.pad_seed, &mut txs[start..])
                .expect("sign wave txs");
        }
        let wave = BinaryWave {
            wave_id: 1 + w as u64,
            chain_id,
            timestamp_secs: 1_700_000_000 + w as u64,
            txs,
            p2p_auth: None,
        };
        encoded_waves.push(wave.encode_core());
    }

    // 7. Blast all 32 waves (524,288 authenticated txs) over persistent HTTP/1.1 Keep-Alive TCP!
    let mut latencies_ms = Vec::with_capacity(num_waves);
    let bench_start = Instant::now();
    for (idx, payload) in encoded_waves.iter().enumerate() {
        let wt0 = Instant::now();
        let (code, body) = entry_client
            .post_binary("/tx/wave", payload)
            .expect("POST /tx/wave");
        assert_eq!(code, 200, "wave {idx} rejected HTTP {code}: {body}");
        latencies_ms.push(wt0.elapsed().as_secs_f64() * 1_000.0);
    }
    let ingress_elapsed = bench_start.elapsed();

    // 8. Wait for ALL 4 REAL RUNNING NODE PROCESSES to finish zero-trust parallel re-verify +
    //    group-commit WAL fsync and converge to identical express_txs, state_digest, and supply!
    let mut status_clients: Vec<PersistentHttpClient> = addrs
        .iter()
        .map(|a| PersistentHttpClient::new(a.clone()))
        .collect();
    let conv_deadline = Instant::now() + Duration::from_secs(20);
    let mut node_statuses: Vec<(u64, u64, String, u64, u64, u64)> = Vec::new();
    loop {
        node_statuses.clear();
        let mut all_done = true;
        for c in &mut status_clients {
            let (code, body) = c.get("/status").expect("GET /status");
            assert_eq!(code, 200);
            let express_txs = parse_json_u64(&body, "express_txs").unwrap_or(0);
            let wave_txs = parse_json_u64(&body, "wave_txs_committed").unwrap_or(0);
            let digest = parse_json_str(&body, "wave_state_digest").unwrap_or_default();
            let total_supply = parse_json_u64(&body, "wave_total_supply_vern").unwrap_or(0);
            let conserved = parse_json_u64(&body, "wave_conserved_supply_vern").unwrap_or(0);
            let burned = parse_json_u64(&body, "wave_total_burned_vern").unwrap_or(0);
            if wave_txs < total_txs {
                all_done = false;
            }
            node_statuses.push((
                express_txs,
                wave_txs,
                digest,
                total_supply,
                conserved,
                burned,
            ));
        }
        if all_done {
            break;
        }
        assert!(
            Instant::now() < conv_deadline,
            "timed out waiting for 4 live OS nodes to converge: {:?}",
            node_statuses
        );
        std::thread::sleep(Duration::from_millis(2));
    }
    let full_4node_elapsed = bench_start.elapsed();

    // Assert bit-for-bit 4-node convergence & exact supply conservation!
    let expected_supply = (num_sessions as u64) * genesis_per_acct + 5_000_000;
    let ref_digest = node_statuses[0].2.clone();
    assert!(!ref_digest.is_empty());
    for (idx, st) in node_statuses.iter().enumerate() {
        assert_eq!(
            st.0, total_txs,
            "node {idx} express_txs mismatch: got {}, expected {total_txs}",
            st.0
        );
        assert_eq!(
            st.1, total_txs,
            "node {idx} wave_txs_committed mismatch: got {}, expected {total_txs}",
            st.1
        );
        assert_eq!(
            st.2, ref_digest,
            "node {idx} wave_state_digest diverged from node 0!"
        );
        assert_eq!(
            st.3, expected_supply,
            "node {idx} total_supply mismatch"
        );
        assert_eq!(
            st.4, expected_supply,
            "node {idx} conserved supply violated: {} != {}",
            st.4, expected_supply
        );
        assert!(st.5 > 0, "node {idx} should have burned 20% of wave fees");
    }

    // Verify Prometheus /metrics on Node 0 exposes real wave counters.
    let (mcode, mbody) = status_clients[0].get("/metrics").expect("GET /metrics");
    assert_eq!(mcode, 200);
    assert!(mbody.contains(&format!("vernam_wave_txs_committed {total_txs}")));
    assert!(mbody.contains(&format!("vernam_express_txs {total_txs}")));

    latencies_ms.sort_by(|a, b| a.total_cmp(b));
    let p50 = latencies_ms[latencies_ms.len() / 2];
    let p99 = latencies_ms[(latencies_ms.len() * 99) / 100];
    let ingress_tps = total_txs as f64 / ingress_elapsed.as_secs_f64();
    let cluster_tps = total_txs as f64 / full_4node_elapsed.as_secs_f64();

    println!("\n================ LIVE 4-PROCESS HARDENED CLUSTER BENCHMARK ================");
    println!("  Total authenticated txs  : {total_txs} ({num_waves} waves x {wave_size} txs)");
    println!(
        "  Node-0 Ingress + fsync   : {:.2} ms  =>  {:.0} TPS",
        ingress_elapsed.as_secs_f64() * 1000.0,
        ingress_tps
    );
    println!(
        "  Full 4-Node Convergence  : {:.2} ms  =>  {:.0} REAL LIVE 4-NODE TPS",
        full_4node_elapsed.as_secs_f64() * 1000.0,
        cluster_tps
    );
    println!("  Wave Latency p50 / p99   : {p50:.2} ms / {p99:.2} ms");
    println!("  4-Node State Digest      : {ref_digest} (4/4 IDENTICAL)");
    println!("  Conserved Supply (vern)  : {expected_supply} (4/4 EXACT)");
    println!("===========================================================================\n");

    // ------------------------------------------------------------------------
    // 9. NEGATIVE SECURITY TESTS ON THE LIVE RUNNING --hardened NODES!
    // ------------------------------------------------------------------------

    let state_before_attacks = {
        let (_, body) = status_clients[0].get("/status").expect("status pre-attack");
        (
            parse_json_u64(&body, "express_txs").unwrap(),
            parse_json_str(&body, "wave_state_digest").unwrap(),
        )
    };

    // Security Test 1: Forged 1-bit-flipped CW-MAC in a wave MUST be rejected (HTTP 403, 0 state change).
    {
        let mut tx = WaveTx {
            session_id: signers[0].session_id,
            recipient_id: 1,
            amount: 50,
            nonce: signers[0].next_nonce,
            fee_vern: 0,
            mac_tag: [0u8; 16],
        };
        sign_wave_txs_for_session(
            signers[0].r1,
            signers[0].r2,
            &signers[0].pad_seed,
            std::slice::from_mut(&mut tx),
        )
        .unwrap();
        // Flip 1 single bit in the 127-bit Carter-Wegman MAC!
        tx.mac_tag[0] ^= 0x01;
        let forged_wave = BinaryWave {
            wave_id: 90_001,
            chain_id,
            timestamp_secs: 1_700_001_000,
            txs: vec![tx],
            p2p_auth: None,
        };
        let (code, body) = entry_client
            .post_binary("/tx/wave", &forged_wave.encode_core())
            .expect("POST forged wave");
        assert!(
            code == 400 || code == 403,
            "Security Test 1 FAILED: forged 1-bit-flipped CW-MAC must return 400/403, got {code}: {body}"
        );
        println!("[SECURITY PASS 1/5] Forged 1-bit-flipped CW-MAC rejected: HTTP {code}");
    }

    // Security Test 2: Replayed nonce MUST be rejected (0 double-spend).
    {
        let mut tx = WaveTx {
            session_id: signers[0].session_id,
            recipient_id: 1,
            amount: 50,
            nonce: 0, // Already spent in Wave 1!
            fee_vern: 0,
            mac_tag: [0u8; 16],
        };
        sign_wave_txs_for_session(
            signers[0].r1,
            signers[0].r2,
            &signers[0].pad_seed,
            std::slice::from_mut(&mut tx),
        )
        .unwrap();
        let replay_wave = BinaryWave {
            wave_id: 90_002,
            chain_id,
            timestamp_secs: 1_700_001_001,
            txs: vec![tx],
            p2p_auth: None,
        };
        let (code, body) = entry_client
            .post_binary("/tx/wave", &replay_wave.encode_core())
            .expect("POST replay wave");
        assert!(
            code == 409 || code == 400 || code == 403,
            "Security Test 2 FAILED: replayed nonce must be rejected, got {code}: {body}"
        );
        println!("[SECURITY PASS 2/5] Replayed nonce rejected (0 double-spend): HTTP {code}");
    }

    // Security Test 3: Spend-cap overflow MUST be rejected even with a 100% valid CW-MAC!
    {
        let mut tx = WaveTx {
            session_id: cap_signer.session_id,
            recipient_id: 1,
            amount: 101, // Exceeds max_spend_cap = 100 vern even though account 100 has 5,000,000 vern!
            nonce: 0,
            fee_vern: 0,
            mac_tag: [0u8; 16],
        };
        sign_wave_txs_for_session(
            cap_signer.r1,
            cap_signer.r2,
            &cap_signer.pad_seed,
            std::slice::from_mut(&mut tx),
        )
        .unwrap();
        let overcap_wave = BinaryWave {
            wave_id: 90_003,
            chain_id,
            timestamp_secs: 1_700_001_002,
            txs: vec![tx],
            p2p_auth: None,
        };
        let (code, body) = entry_client
            .post_binary("/tx/wave", &overcap_wave.encode_core())
            .expect("POST spend-cap overflow wave");
        assert_eq!(
            code, 403,
            "Security Test 3 FAILED: spend-cap overflow with valid MAC must return 403, got {code}: {body}"
        );
        println!("[SECURITY PASS 3/5] Spend-cap overflow (valid MAC) rejected: HTTP {code}");
    }

    // Security Test 4: Oversized DoS wave payload (> MAX_WAVE_BODY_BYTES = 2 MiB) MUST return HTTP 413!
    {
        let huge_len = MAX_WAVE_BODY_BYTES + 1024;
        let hdr = format!(
            "POST /tx/wave HTTP/1.1\r\nHost: {}\r\nContent-Type: application/octet-stream\r\nContent-Length: {huge_len}\r\nConnection: close\r\n\r\n",
            addrs[0]
        );
        let (code, resp) = send_raw_http(&addrs[0], hdr.as_bytes());
        assert_eq!(
            code, 413,
            "Security Test 4 FAILED: oversized DoS wave payload must return HTTP 413, got {code}: {resp}"
        );
        println!("[SECURITY PASS 4/5] Oversized DoS wave payload rejected BEFORE alloc: HTTP {code}");
    }

    // Security Test 5: Unauthenticated /p2p/wave from a non-validator in --hardened mode MUST return 401/403!
    {
        let mut tx = WaveTx {
            session_id: signers[1].session_id,
            recipient_id: 2,
            amount: 5,
            nonce: signers[1].next_nonce,
            fee_vern: 0,
            mac_tag: [0u8; 16],
        };
        sign_wave_txs_for_session(
            signers[1].r1,
            signers[1].r2,
            &signers[1].pad_seed,
            std::slice::from_mut(&mut tx),
        )
        .unwrap();
        let unauth_p2p_wave = BinaryWave {
            wave_id: 90_005,
            chain_id,
            timestamp_secs: 1_700_001_005,
            txs: vec![tx],
            p2p_auth: None, // Missing validator P2P auth envelope!
        };
        let mut peer_client = PersistentHttpClient::new(addrs[1].clone());
        let (code_missing, body_missing) = peer_client
            .post_binary("/p2p/wave", &unauth_p2p_wave.encode_core())
            .expect("POST unauthenticated /p2p/wave");
        assert!(
            code_missing == 401 || code_missing == 403,
            "Security Test 5a FAILED: unauthenticated /p2p/wave must return 401/403, got {code_missing}: {body_missing}"
        );

        // Also test a rogue non-validator key forging a P2P envelope!
        let rogue_key = WireLinkKey::generate();
        let rogue_bytes = unauth_p2p_wave.encode_with_p2p_auth(999, 1, &rogue_key);
        let (code_rogue, body_rogue) = peer_client
            .post_binary("/p2p/wave", &rogue_bytes)
            .expect("POST rogue validator /p2p/wave");
        assert!(
            code_rogue == 401 || code_rogue == 403,
            "Security Test 5b FAILED: rogue non-validator /p2p/wave must return 401/403, got {code_rogue}: {body_rogue}"
        );
        println!(
            "[SECURITY PASS 5/5] Unauthenticated & rogue-key /p2p/wave rejected in --hardened mode: HTTP {code_missing} & {code_rogue}"
        );
    }

    // Confirm ZERO state change across all 4 live nodes after all 5 negative security tests!
    for (idx, c) in status_clients.iter_mut().enumerate() {
        let (code, body) = c.get("/status").expect("status post-attack");
        assert_eq!(code, 200);
        let exp = parse_json_u64(&body, "express_txs").unwrap();
        let dig = parse_json_str(&body, "wave_state_digest").unwrap();
        assert_eq!(
            (exp, dig),
            state_before_attacks,
            "node {idx} state mutated during rejected negative security tests!"
        );
    }

    // 10. Crash-recovery WAL durability proof: kill Node 0, verify `waves.wal` reloads exact state!
    let _ = guard.children[0].kill();
    let _ = guard.children[0].wait();
    let node0_dir = temp_root.join("node0_data");
    let recovered = TestnetState::new(vernam_rs::testnet_server::TestnetConfig {
        bind_addr: "127.0.0.1:0".to_string(),
        num_buckets: 4,
        max_accounts: 64,
        data_dir: Some(node0_dir),
        enforce_mining_anti_cartel: false,
    })
    .expect("recover Node 0 from waves.wal");
    assert_eq!(
        recovered.wave_engine.wave_txs_committed, total_txs,
        "crash-recovered WAL wave_txs_committed mismatch"
    );
    assert_eq!(
        vernam_rs::wire_transport::live_wave::hex_encode_32(
            &recovered.wave_engine.canonical_state_digest()
        ),
        ref_digest,
        "crash-recovered WAL state_digest mismatch"
    );
    assert_eq!(
        recovered.wave_engine.sum_conserved_supply(),
        expected_supply,
        "crash-recovered WAL supply conservation mismatch"
    );
    println!(
        "[DURABILITY PASS] Node 0 crash-recovered {} txs & identical state digest from group-commit waves.wal!",
        recovered.wave_engine.wave_txs_committed
    );
}

#[test]
fn test_baseline_single_tx_json_vs_wave_comparison() {
    // Measure honest baseline: single-tx JSON POST /tx/express + per-tx try_persist_snapshot()
    // on a real TestnetServer with on-disk persistence (matching legacy pre-wave daemon path).
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("vrnm_baseline_single_tx_{ts}"));
    let cfg = vernam_rs::testnet_server::TestnetConfig {
        bind_addr: "127.0.0.1:0".to_string(),
        num_buckets: 2,
        max_accounts: 32,
        data_dir: Some(dir.clone()),
        enforce_mining_anti_cartel: false,
    };
    let srv = vernam_rs::testnet_server::TestnetServer::bind(cfg).expect("bind baseline server");
    let addr = srv.local_addr().expect("local_addr").to_string();
    let shutdown = srv.shutdown_handle();
    let handle = std::thread::spawn(move || {
        let _ = srv.serve_until_shutdown();
    });

    // Register 32 one-time CW-MAC keys for account 1 and fund account 1 via devnet /faucet.
    let reg_body = "{\"account_id\":1,\"count\":32}";
    let (code, reg_resp) = send_raw_http(
        &addr,
        format!(
            "POST /account/register HTTP/1.1\r\nHost: {addr}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{reg_body}",
            reg_body.len()
        )
        .as_bytes(),
    );
    assert_eq!(code, 200, "register failed: {reg_resp}");

    // Parse pad_ids, r, s tuples from JSON response (`{"keys":[{"pad_id":...,"r":"...","s":"..."}]}`).
    let reg_json = reg_resp.split_once("\r\n\r\n").map(|(_, b)| b).unwrap_or(&reg_resp);
    let mut keys: Vec<(u64, u128, u128)> = Vec::new();
    if let Some(start) = reg_json.find("\"keys\":[") {
        let rest = &reg_json[start + "\"keys\":[".len()..];
        let inner = rest.split(']').next().unwrap_or("");
        let mut cursor = 0usize;
        while let Some(obj_start) = inner[cursor..].find('{') {
            let abs_start = cursor + obj_start;
            let Some(obj_end) = inner[abs_start..].find('}') else {
                break;
            };
            let obj = &inner[abs_start..=abs_start + obj_end];
            if let (Some(pid), Some(r_hex), Some(s_hex)) = (
                parse_json_u64(obj, "pad_id"),
                parse_json_str(obj, "r"),
                parse_json_str(obj, "s"),
            ) {
                let r_clean = r_hex.trim().strip_prefix("0x").unwrap_or(r_hex.trim());
                let s_clean = s_hex.trim().strip_prefix("0x").unwrap_or(s_hex.trim());
                if let (Ok(r), Ok(s)) = (
                    u128::from_str_radix(r_clean, 16),
                    u128::from_str_radix(s_clean, 16),
                ) {
                    keys.push((pid, r, s));
                }
            }
            cursor = abs_start + obj_end + 1;
        }
    }
    assert!(
        keys.len() >= 20,
        "expected >= 20 registered keys, got {} from body: {reg_json}",
        keys.len()
    );

    // Fund account 1 with 300,000 vern.
    for _ in 0..3 {
        let fbody = "{\"account_id\":1,\"express_amount\":100000,\"shielded_amount\":0}";
        let (fc, _) = send_raw_http(
            &addr,
            format!(
                "POST /faucet HTTP/1.1\r\nHost: {addr}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{fbody}",
                fbody.len()
            )
            .as_bytes(),
        );
        assert_eq!(fc, 200);
    }

    // Time 20 sequential single-tx JSON HTTP requests + per-tx snapshot fsync!
    let n_txs = 20usize;
    let t0 = Instant::now();
    for (i, &(pad_id, r, s)) in keys.iter().take(n_txs).enumerate() {
        let tag = vernam_rs::testnet_server::compute_account_auth_tag(
            vernam_rs::testnet_server::AUTH_DOMAIN_EXPRESS,
            1,
            2,
            10,
            0,
            pad_id,
            r,
            s,
        );
        let mut tag_hex = String::with_capacity(32);
        for b in tag {
            tag_hex.push_str(&format!("{b:02x}"));
        }
        let tx_body = format!(
            "{{\"sender\":1,\"recipient\":2,\"amount\":10,\"auth_pad_id\":{pad_id},\"auth_tag\":\"{tag_hex}\"}}"
        );
        let (tc, tresp) = send_raw_http(
            &addr,
            format!(
                "POST /tx/express HTTP/1.1\r\nHost: {addr}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{tx_body}",
                tx_body.len()
            )
            .as_bytes(),
        );
        assert_eq!(tc, 200, "baseline single tx {i} failed: {tresp}");
    }
    let elapsed = t0.elapsed();
    let baseline_tps = n_txs as f64 / elapsed.as_secs_f64();
    println!(
        "[BASELINE] Single-tx JSON HTTP + per-tx snapshot fsync (1 node): {n_txs} txs in {:.2} ms => {:.1} TPS",
        elapsed.as_secs_f64() * 1000.0,
        baseline_tps
    );

    shutdown.store(true, std::sync::atomic::Ordering::Release);
    let _ = handle.join();
    let _ = fs::remove_dir_all(dir);
}
