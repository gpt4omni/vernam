//! Regression tests and before-and-after benchmarks for the bounded parallel HTTP fanout pool.
//!
//! Verifies all acceptance criteria:
//! 1. Gateway `POST /tx/signed` with 2 blackholed/stalled leading upstreams + 1 healthy trailing
//!    upstream returns HTTP 200 within 2.5s (and `GET /status` returns immediately).
//! 2. P2P block gossip with 1 stalled peer and 8 healthy peers delivers blocks to all 8 healthy
//!    peers without waiting on the 2s peer timeout.
//! 3. Testnet mined-block gossip with stalled peers completes within 1.5s and releases its
//!    `ACTIVE_MINED_BLOCK_GOSSIP_TASKS` slot promptly.
//! 4. Before-and-after latency scaling benchmark confirms fanout latency stays constant (~1 timeout)
//!    instead of scaling linearly with the number of stalled peers.

use std::io::{Read, Write};
use std::net::{IpAddr, Ipv4Addr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use vernam_rs::address::{Network, VernamAddress};
use vernam_rs::http_fanout::{FanoutLimiter, fanout_map};
use vernam_rs::ots_sig::{SignedTx, TxAuthProof, UnsignedTx};
use vernam_rs::p2p_node::{
    BlockSealKey, P2pNode, P2pNodeConfig, http_get, http_post_json, http_request,
};
use vernam_rs::rpc_gateway::{RpcGatewayConfig, StatelessRpcGateway};
use vernam_rs::safety_finality::HashOtsValidatorKey;
use vernam_rs::uss_it::UssSignature;

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Spawn a local TCP tarpit server that accepts connections and holds them open without replying
/// until `shutdown` is set, deterministically simulating a stalled/blackholed peer in offline tests.
fn spawn_stalled_peer(shutdown: Arc<AtomicBool>) -> (String, thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind stalled peer");
    let addr = listener.local_addr().unwrap().to_string();
    listener.set_nonblocking(true).unwrap();
    let handle = thread::spawn(move || {
        let mut held: Vec<TcpStream> = Vec::new();
        while !shutdown.load(Ordering::Acquire) {
            match listener.accept() {
                Ok((stream, _)) => {
                    let _ = stream.set_nonblocking(true);
                    held.push(stream);
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5));
                }
                Err(_) => break,
            }
        }
        drop(held);
    });
    (addr, handle)
}

/// Spawn a lightweight local HTTP/1.1 responder that replies 200 OK with `body` and counts hits.
fn spawn_fast_http_peer(
    body: &'static str,
    hits: Arc<AtomicUsize>,
    shutdown: Arc<AtomicBool>,
) -> (String, thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind fast peer");
    let addr = listener.local_addr().unwrap().to_string();
    listener.set_nonblocking(true).unwrap();
    let handle = thread::spawn(move || {
        while !shutdown.load(Ordering::Acquire) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let _ = stream.set_read_timeout(Some(Duration::from_millis(200)));
                    let mut buf = [0u8; 4096];
                    let _ = stream.read(&mut buf);
                    hits.fetch_add(1, Ordering::AcqRel);
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                        body.len(),
                        body
                    );
                    let _ = stream.write_all(resp.as_bytes());
                    let _ = stream.flush();
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(2));
                }
                Err(_) => break,
            }
        }
    });
    (addr, handle)
}

/// Build a structurally valid `SignedTx` binary payload for gateway `POST /tx/signed` relay tests.
fn sample_signed_tx_hex() -> String {
    let sender = VernamAddress::from_bytes([0x11; 32]);
    let recipient = VernamAddress::from_bytes([0x22; 32]);
    let tx = UnsignedTx::express(Network::Testnet, sender, recipient, 42, 1, 1, 1000);
    let signed = SignedTx {
        tx,
        auth: TxAuthProof::ItUss {
            sig: UssSignature {
                slot_id: 0,
                degree_k: 1,
                coeffs: vec![1, 2],
            },
        },
    };
    hex_encode(&signed.to_bytes())
}

#[test]
fn test_gateway_two_stalled_leading_upstreams_and_one_healthy_trailing_upstream() {
    let shutdown = Arc::new(AtomicBool::new(false));
    let (stalled_1, h1) = spawn_stalled_peer(Arc::clone(&shutdown));
    let (stalled_2, h2) = spawn_stalled_peer(Arc::clone(&shutdown));
    let healthy_hits = Arc::new(AtomicUsize::new(0));
    let (healthy_3, h3) = spawn_fast_http_peer(
        "{\"status\":\"accepted\",\"height\":1}",
        Arc::clone(&healthy_hits),
        Arc::clone(&shutdown),
    );

    let gw_keys = (0..4u64)
        .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x70 + vid as u8; 32], 2).public_key())
        .collect();
    let gw = StatelessRpcGateway::bind(
        RpcGatewayConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            upstream_nodes: vec![stalled_1, stalled_2, healthy_3],
            committee_size: 4,
            checkpoints: Vec::new(),
        },
        gw_keys,
    )
    .expect("bind gateway");
    let gw_addr = gw.local_addr().to_string();
    gw.start().expect("start gateway");

    // 1. POST /tx/signed must fan out in parallel and return HTTP 200 within 2.5s.
    let payload = format!("{{\"signed_tx_hex\":\"{}\"}}", sample_signed_tx_hex());
    let t0 = Instant::now();
    let (status, body) = http_request(
        &gw_addr,
        "POST",
        "/tx/signed",
        Some(payload.as_bytes()),
        Some("application/json"),
        Duration::from_secs(5),
    )
    .expect("POST /tx/signed");
    let post_elapsed = t0.elapsed();
    println!("gateway POST /tx/signed (2 stalled + 1 healthy): status={status} elapsed={post_elapsed:?}");
    assert_eq!(status, 200, "expected HTTP 200 from healthy trailing upstream, body={body}");
    assert!(
        body.contains("\"attempted_nodes\":3") && body.contains("\"accepted_nodes\":1"),
        "unexpected gateway broadcast receipt: {body}"
    );
    assert!(
        post_elapsed < Duration::from_millis(2500),
        "POST /tx/signed with 2 stalled leading upstreams took {post_elapsed:?} (limit 2.5s)"
    );
    assert!(healthy_hits.load(Ordering::Acquire) >= 1);

    // 2. Bounded parallel read failover (GET /p2p/peers -> query_first_healthy_nodes) must return
    //    immediately on the first HTTP 200 without waiting for the 2s stalled peers.
    let t1 = Instant::now();
    let (read_status, _read_body) = http_get(&gw_addr, "/p2p/peers").expect("GET /p2p/peers");
    let read_elapsed = t1.elapsed();
    println!("gateway GET /p2p/peers failover (2 stalled + 1 healthy): status={read_status} elapsed={read_elapsed:?}");
    assert_eq!(read_status, 200);
    assert!(
        read_elapsed < Duration::from_millis(800),
        "GET /p2p/peers read failover should return immediately on healthy upstream, got {read_elapsed:?}"
    );

    gw.stop();
    shutdown.store(true, Ordering::Release);
    let _ = h1.join();
    let _ = h2.join();
    let _ = h3.join();
}

#[test]
fn test_p2p_gossip_one_stalled_peer_and_eight_healthy_peers_no_hol_stall() {
    let shutdown = Arc::new(AtomicBool::new(false));
    let stall_blocks = Arc::new(AtomicBool::new(false));

    // Peer 0 responds to /p2p/announce so it is registered as healthy, then stalls on /p2p/block.
    let stalled_listener = TcpListener::bind("127.0.0.1:0").expect("bind peer 0");
    let stalled_addr = stalled_listener.local_addr().unwrap().to_string();
    stalled_listener.set_nonblocking(true).unwrap();
    let stalled_addr_c = stalled_addr.clone();
    let sd0 = Arc::clone(&shutdown);
    let stall_flag = Arc::clone(&stall_blocks);
    let h0 = thread::spawn(move || {
        let mut held: Vec<TcpStream> = Vec::new();
        while !sd0.load(Ordering::Acquire) {
            match stalled_listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let _ = stream.set_read_timeout(Some(Duration::from_millis(200)));
                    let mut buf = [0u8; 4096];
                    let n = stream.read(&mut buf).unwrap_or(0);
                    let req = String::from_utf8_lossy(&buf[..n]);
                    if req.starts_with("POST /p2p/block") && stall_flag.load(Ordering::Acquire) {
                        let _ = stream.set_nonblocking(true);
                        held.push(stream);
                    } else {
                        let body = format!(
                            "[{{\"node_id\":900,\"addr\":\"{stalled_addr_c}\",\"height\":0,\"pop_score\":1,\"qber\":0.01,\"last_seen_secs\":1,\"healthy\":true}}]"
                        );
                        let resp = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                            body.len(),
                            body
                        );
                        let _ = stream.write_all(resp.as_bytes());
                        let _ = stream.flush();
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(2));
                }
                Err(_) => break,
            }
        }
        drop(held);
    });

    // Spawn 8 healthy peers that answer /p2p/announce and record /p2p/block arrival timestamps.
    let delivered_count = Arc::new(AtomicUsize::new(0));
    let arrival_times: Arc<Mutex<Vec<Instant>>> = Arc::new(Mutex::new(Vec::new()));
    let mut healthy_addrs = Vec::with_capacity(8);
    let mut healthy_handles = Vec::with_capacity(8);

    for i in 0..8u64 {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind healthy peer");
        let addr = listener.local_addr().unwrap().to_string();
        listener.set_nonblocking(true).unwrap();
        healthy_addrs.push(addr.clone());

        let sd = Arc::clone(&shutdown);
        let cnt = Arc::clone(&delivered_count);
        let times = Arc::clone(&arrival_times);
        let node_id = 1000 + i;
        let h = thread::spawn(move || {
            while !sd.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_millis(200)));
                        let mut buf = [0u8; 8192];
                        let n = stream.read(&mut buf).unwrap_or(0);
                        let req = String::from_utf8_lossy(&buf[..n]);
                        let body = if req.starts_with("POST /p2p/block") {
                            times.lock().unwrap().push(Instant::now());
                            cnt.fetch_add(1, Ordering::AcqRel);
                            "{\"status\":\"accepted\"}".to_string()
                        } else {
                            format!(
                                "[{{\"node_id\":{node_id},\"addr\":\"{addr}\",\"height\":0,\"pop_score\":1,\"qber\":0.01,\"last_seen_secs\":1,\"healthy\":true}}]"
                            )
                        };
                        let resp = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                            body.len(),
                            body
                        );
                        let _ = stream.write_all(resp.as_bytes());
                        let _ = stream.flush();
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(2));
                    }
                    Err(_) => break,
                }
            }
        });
        healthy_handles.push(h);
    }

    let mut seeds = vec![stalled_addr];
    seeds.extend(healthy_addrs);

    let proposer = P2pNode::bind(P2pNodeConfig {
        node_id: 1,
        bind_addr: "127.0.0.1:0".to_string(),
        advertise_addr: "127.0.0.1:0".to_string(),
        seeds,
        gossip_interval_ms: 60_000,
        cluster_seal_key: Some(BlockSealKey::generate()),
    })
    .expect("bind proposer");
    proposer.start_server().expect("start proposer");

    // Pass 1 discovers all 9 peers (1 soon-to-be-stalled + 8 healthy) in parallel.
    let report = proposer.announce_to_seeds_and_peers();
    assert_eq!(report.seeds_contacted, 9, "all 9 seed peers should be contacted");

    // Flip Peer 0 into stalled/blackhole mode for POST /p2p/block.
    stall_blocks.store(true, Ordering::Release);

    // Produce a block via /faucet, which enqueues GossipJob::BroadcastBlock -> gossip_block_to_peers.
    let gossip_start = Instant::now();
    let (faucet_st, faucet_body) = http_post_json(
        &proposer.local_addr().to_string(),
        "/faucet",
        "{\"account_id\":42,\"amount\":1000}",
    )
    .expect("POST /faucet");
    assert_eq!(faucet_st, 200, "faucet failed: {faucet_body}");

    // Wait up to 1.5s for all 8 healthy peers to receive the gossiped block.
    // Must complete well before Peer 0's 2.0s timeout!
    while delivered_count.load(Ordering::Acquire) < 8
        && gossip_start.elapsed() < Duration::from_millis(1500)
    {
        thread::sleep(Duration::from_millis(5));
    }
    let all_healthy_delivered = gossip_start.elapsed();
    assert_eq!(
        delivered_count.load(Ordering::Acquire),
        8,
        "all 8 healthy peers must receive block without waiting on stalled peer"
    );
    assert!(
        all_healthy_delivered < Duration::from_millis(1000),
        "expected all 8 healthy peers to receive gossip well before 2s timeout, took {all_healthy_delivered:?}"
    );

    shutdown.store(true, Ordering::Release);
    proposer.stop();
    let _ = h0.join();
    for h in healthy_handles {
        let _ = h.join();
    }
}

#[cfg(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet")))]
#[test]
fn test_testnet_mined_block_gossip_with_stalled_peers_completes_under_1500ms() {
    use vernam_rs::testnet_server::{TestnetServer, active_mined_block_gossip_tasks};

    let shutdown = Arc::new(AtomicBool::new(false));
    let mut handles = Vec::new();
    let mut peers: Vec<(String, Option<IpAddr>)> = Vec::new();

    // 4 stalled peers (sequential would take 4 * 750ms = 3.0s).
    for _ in 0..4 {
        let (addr, h) = spawn_stalled_peer(Arc::clone(&shutdown));
        peers.push((addr, Some(IpAddr::V4(Ipv4Addr::LOCALHOST))));
        handles.push(h);
    }

    // 4 healthy peers.
    let healthy_hits = Arc::new(AtomicUsize::new(0));
    for _ in 0..4 {
        let (addr, h) = spawn_fast_http_peer(
            "{\"status\":\"accepted\"}",
            Arc::clone(&healthy_hits),
            Arc::clone(&shutdown),
        );
        peers.push((addr, Some(IpAddr::V4(Ipv4Addr::LOCALHOST))));
        handles.push(h);
    }

    let start = Instant::now();
    TestnetServer::spawn_mined_block_gossip(
        peers,
        false,
        "{\"height\":1,\"nonce\":7}".to_string(),
    );

    // Wait briefly for the spawned task to enter and then drain to 0 active tasks.
    while healthy_hits.load(Ordering::Acquire) < 4 && start.elapsed() < Duration::from_secs(2) {
        thread::sleep(Duration::from_millis(5));
    }
    while active_mined_block_gossip_tasks() > 0 && start.elapsed() < Duration::from_secs(3) {
        thread::sleep(Duration::from_millis(10));
    }
    let elapsed = start.elapsed();

    assert_eq!(healthy_hits.load(Ordering::Acquire), 4);
    assert_eq!(active_mined_block_gossip_tasks(), 0);
    assert!(
        elapsed < Duration::from_millis(1500),
        "testnet mined block gossip with 4 stalled peers took {elapsed:?} (limit 1.5s)"
    );

    shutdown.store(true, Ordering::Release);
    for h in handles {
        let _ = h.join();
    }
}

#[test]
fn test_before_and_after_stalled_peer_latency_scaling_benchmark() {
    static BENCH_LIMITER: FanoutLimiter = FanoutLimiter::new(16);
    let peer_timeout = Duration::from_millis(300);

    let shutdown = Arc::new(AtomicBool::new(false));
    let mut handles = Vec::new();
    let mut stalled_addrs = Vec::new();
    for _ in 0..3 {
        let (addr, h) = spawn_stalled_peer(Arc::clone(&shutdown));
        stalled_addrs.push(addr);
        handles.push(h);
    }

    let healthy_hits = Arc::new(AtomicUsize::new(0));
    let mut healthy_addrs = Vec::new();
    for _ in 0..4 {
        let (addr, h) = spawn_fast_http_peer(
            "{\"ok\":true}",
            Arc::clone(&healthy_hits),
            Arc::clone(&shutdown),
        );
        healthy_addrs.push(addr);
        handles.push(h);
    }

    let mut seq_times = Vec::new();
    let mut par_times = Vec::new();

    for stalled_count in [1usize, 2, 3] {
        let mut targets = stalled_addrs[..stalled_count].to_vec();
        targets.extend(healthy_addrs.iter().cloned());

        // Baseline (before): sequential blocking HTTP loop.
        let t_seq = Instant::now();
        for addr in &targets {
            let _ = http_request(addr, "GET", "/status", None, None, peer_timeout);
        }
        let seq_elapsed = t_seq.elapsed();
        seq_times.push(seq_elapsed);

        // New (after): bounded parallel HTTP fanout pool.
        let t_par = Instant::now();
        let results = fanout_map(
            &targets,
            8,
            &BENCH_LIMITER,
            None,
            None,
            "bench-fanout",
            |addr, _| http_request(addr, "GET", "/status", None, None, peer_timeout),
        );
        let par_elapsed = t_par.elapsed();
        par_times.push(par_elapsed);

        let ok_count = results
            .iter()
            .filter(|r| matches!(r, Some(Ok((200, _)))))
            .count();
        assert_eq!(ok_count, 4, "all 4 healthy peers must succeed");
    }

    println!("--- Bounded Parallel HTTP Fanout Scaling Benchmark (timeout=300ms, 4 healthy peers) ---");
    for (i, stalled_count) in [1usize, 2, 3].iter().enumerate() {
        println!(
            "stalled_peers={stalled_count}: sequential={:?} | parallel={:?}",
            seq_times[i], par_times[i]
        );
    }

    // Sequential latency scales linearly (~900ms for 3 stalled peers); parallel stays ~1 timeout (~300ms).
    assert!(
        seq_times[2] >= Duration::from_millis(800),
        "expected sequential 3-stalled baseline >= 800ms, got {:?}",
        seq_times[2]
    );
    assert!(
        par_times[2] < Duration::from_millis(600),
        "expected parallel 3-stalled fanout < 600ms (O(1) timeout), got {:?}",
        par_times[2]
    );
    assert!(
        par_times[2] * 2 < seq_times[2],
        "parallel ({:?}) should be >2x faster than sequential ({:?}) with 3 stalled peers",
        par_times[2],
        seq_times[2]
    );

    shutdown.store(true, Ordering::Release);
    for h in handles {
        let _ = h.join();
    }
}
