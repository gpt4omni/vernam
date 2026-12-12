//! Persistent operator roster and bounded catch-up for testnet public mining.
//! The roster is independent of untrusted announcements and the wave transport.
use super::*;
use crate::p2p_node::{fetch_mining_peer, is_ssrf_blocked_ip_with_policy};

const MAX_CATCHUP_PER_PROBE: u64 = 8;
// Leave capacity for checking the peers learned via public announcements.
const MAX_CONFIGURED: usize = PEER_HEALTH_MAX_PER_CYCLE - 1;

fn validate_roster(
    peers: &[(u64, SocketAddr)],
    local_id: u64,
    hardened: bool,
) -> Result<(), String> {
    if peers.len() > MAX_CONFIGURED {
        return Err(format!(
            "at most {MAX_CONFIGURED} static mining peers are allowed"
        ));
    }
    let mut ids = BTreeSet::from([local_id]);
    let mut addresses = BTreeSet::new();
    let mut subnets = Vec::new();
    for &(id, addr) in peers {
        if !ids.insert(id) || !addresses.insert(addr) {
            return Err(
                "mining peer IDs and addresses must be distinct from each other and this node"
                    .into(),
            );
        }
        if addr.port() == 0
            || addr.ip() != crate::p2p_mesh::canonicalize_ip(addr.ip())
            || is_ssrf_blocked_ip_with_policy(addr.ip(), hardened)
            || matches!(addr, SocketAddr::V6(a) if a.scope_id()!=0)
        {
            return Err(format!("invalid or disallowed mining peer address {addr}"));
        }
        if let Some(subnet) = peer_subnet_key_with_ip(&addr.to_string(), Some(addr.ip())) {
            if subnets.iter().filter(|k| **k == subnet).count() >= MAX_PEERS_PER_SUBNET {
                return Err("mining peer subnet cap exceeded".into());
            }
            subnets.push(subnet);
        }
    }
    Ok(())
}

impl TestnetState {
    /// Install once before starting the listener. Keep failed peers for retry,
    /// but never report them as healthy until a successful outbound probe.
    pub fn set_mining_peers(&mut self, peers: &[(u64, SocketAddr)]) -> Result<(), String> {
        if peers.is_empty() {
            return Ok(());
        }
        if !self.external_peers.is_empty() {
            return Err("install mining peers before accepting announcements".into());
        }
        let local_id = self.wave_engine.local_validator_id;
        validate_roster(peers, local_id, self.hardened_mode)?;
        let advertised = std::env::var("VRNM_ADVERTISE")
            .ok()
            .and_then(|s| s.parse::<SocketAddr>().ok());
        for &(id, addr) in peers {
            if Some(addr) == advertised || Some(addr) == self.config.bind_addr.parse().ok() {
                return Err("mining peer cannot be this node's own address".into());
            }
            if self.hardened_mode
                && (!self.validator_auth_registry.ots_keys.contains_key(&id)
                    || !self
                        .validator_auth_registry
                        .ots_keys
                        .contains_key(&local_id))
            {
                return Err("mining peer and local IDs must be registered validators".into());
            }
        }
        for &(node_id, addr) in peers {
            self.mining_peers.insert(addr.to_string());
            self.external_peers.insert(
                addr.to_string(),
                ExternalPeerRecord {
                    node_id,
                    height: 0,
                    pop_score: 100,
                    qber: 0.0,
                    verified_healthy: false,
                    resolved_ip: Some(addr.ip()),
                    announced_at_secs: now_unix_secs(),
                    last_probe_secs: 0,
                    consecutive_failures: 0,
                },
            );
        }
        Ok(())
    }

    pub(super) fn mining_tip_response(&self) -> HttpResponse {
        if self.is_safety_or_kernel_frozen() {
            return HttpResponse::err_json(503, "Service Unavailable", "node frozen");
        }
        HttpResponse::ok_json(format!(
            r#"{{"chain_id":{},"node_id":{},"blocks_finalized":{},"public_mining_height":{},"prev_work_hash":"{}"}}"#,
            self.chain_id,
            self.wave_engine.local_validator_id,
            self.blocks_finalized,
            self.public_mining_height,
            hex_encode(&self.prev_work_hash)
        ))
    }
}

impl TestnetServer {
    /// Parse repeated --mining-peer ID@IP:PORT arguments before binding or opening storage.
    pub fn parse_mining_peers(
        values: &[String],
        local_id: u64,
        hardened: bool,
    ) -> Result<Vec<(u64, SocketAddr)>, String> {
        let mut peers = Vec::new();
        for value in values {
            let (id, addr) = value
                .split_once('@')
                .ok_or("expected --mining-peer ID@IP:PORT")?;
            let id = id.parse::<u64>().map_err(|_| "invalid mining peer ID")?;
            let addr = addr
                .parse::<SocketAddr>()
                .map_err(|_| "mining peer must be a literal IP:port")?;
            peers.push((id, addr));
        }
        validate_roster(&peers, local_id, hardened)?;
        Ok(peers)
    }

    pub(super) fn probe_mining_peer(
        state: &Arc<Mutex<TestnetState>>,
        key: &str,
        addr: SocketAddr,
        hardened: bool,
    ) -> bool {
        let height = Self::sync_mining_peer(state, key, addr, hardened);
        let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
        let Some(rec) = guard.external_peers.get_mut(key) else {
            return false;
        };
        rec.last_probe_secs = now_unix_secs();
        rec.verified_healthy = height.is_some();
        if let Some(h) = height {
            rec.height = h;
            rec.consecutive_failures = 0;
        } else {
            rec.consecutive_failures = rec.consecutive_failures.saturating_add(1);
        }
        rec.verified_healthy
    }

    // No network operation runs while holding the ledger lock. A remote height
    // is only a hint: never copy state or install a peer's claimed tip.
    fn sync_mining_peer(
        state: &Arc<Mutex<TestnetState>>,
        key: &str,
        addr: SocketAddr,
        hardened: bool,
    ) -> Option<u64> {
        let body = fetch_mining_peer(addr, "/p2p/tip", hardened)?;
        let remote_next = parse_json_u64(&body, "public_mining_height")?;
        let remote_hash = parse_hex_32(&parse_json_str(&body, "prev_work_hash")?)?;
        let finalized = parse_json_u64(&body, "blocks_finalized")?;
        let next = {
            let g = state.lock().unwrap_or_else(|e| e.into_inner());
            if parse_json_u64(&body, "node_id")? != g.external_peers.get(key)?.node_id
                || parse_json_u64(&body, "chain_id")? != g.chain_id
                || finalized < remote_next
            {
                return None;
            }
            g.public_mining_height
        };
        for h in next..remote_next.min(next.saturating_add(MAX_CATCHUP_PER_PROBE)) {
            let proof = fetch_mining_peer(addr, &format!("/p2p/mined_block/{h}"), hardened)?;
            if parse_json_u64(&proof, "height")? != h {
                return None;
            }
            // Same parent, challenge, proof, difficulty, timestamp and persistence
            // checks as live gossip. A duplicate racing a push is idempotent.
            let req = HttpRequest::post_json("/p2p/mined_block", proof);
            if Self::route_request(state, &req).status_code != 200 {
                return None;
            }
        }
        let g = state.lock().unwrap_or_else(|e| e.into_inner());
        if g.public_mining_height == remote_next && g.prev_work_hash != remote_hash {
            return None;
        }
        Some(finalized)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roster_rejects_duplicate_self_and_ineligible_addresses() {
        for peers in [
            vec!["0@198.51.100.1:8080"],
            vec!["1@198.51.100.1:8080", "1@198.51.100.2:8080"],
            vec!["1@198.51.100.1:8080", "2@198.51.100.1:8080"],
            vec!["1@127.0.0.1:8080"],
            vec!["1@10.0.0.1:8080"],
            vec!["1@[::1]:8080"],
            vec!["1@198.51.100.1:0"],
            vec!["1@peer.example:8080"],
            vec!["198.51.100.1:8080"],
            vec![
                "1@198.51.100.1:8080",
                "2@198.51.100.2:8080",
                "3@198.51.100.3:8080",
                "4@198.51.100.4:8080",
                "5@198.51.100.5:8080",
            ],
        ] {
            let values = peers.into_iter().map(String::from).collect::<Vec<_>>();
            assert!(
                TestnetServer::parse_mining_peers(&values, 0, true).is_err(),
                "{values:?}"
            );
        }
        assert_eq!(
            TestnetServer::parse_mining_peers(
                &["1@198.51.100.1:8080".into(), "2@[2001:db8::1]:8080".into()],
                0,
                true
            )
            .unwrap()
            .len(),
            2
        );
    }

    fn node(id: u64) -> TestnetServer {
        let server = TestnetServer::bind(TestnetConfig {
            bind_addr: "127.0.0.1:0".into(),
            data_dir: None,
            ..Default::default()
        })
        .unwrap();
        server.state.lock().unwrap().wave_engine.local_validator_id = id;
        server
    }

    #[test]
    fn failed_probes_keep_roster_and_recover_missed_blocks_once() {
        let follower = node(1);
        let target = node(2);
        let addr = target.local_addr().unwrap();
        let key = addr.to_string();
        let source = target.state();
        let state = follower.state();
        {
            let mut g = state.lock().unwrap();
            g.set_mining_peers(&[(2, addr)]).unwrap();
            assert!(!g.external_peers[&key].verified_healthy);
            assert!(!TestnetServer::peers_json(&g).contains(&key));
        }
        let stop = target.shutdown_handle();
        let thread = thread::spawn(move || target.serve_until_shutdown().unwrap());
        source.lock().unwrap().wave_engine.local_validator_id = 3;
        assert!(!TestnetServer::probe_external_peer_health(&state, &key));
        {
            let g = state.lock().unwrap();
            assert!(!g.external_peers[&key].verified_healthy);
        }
        source.lock().unwrap().wave_engine.local_validator_id = 2;
        let payout = VernamAddress::from_bytes([31; 32]).to_bech32m(Network::Testnet);
        for height in 0..2 {
            let work = source.lock().unwrap().public_mining_work_json();
            let chal = parse_hex_32(&parse_json_str(&work, "challenge_hex").unwrap()).unwrap();
            let diff = parse_json_u64(&work, "network_difficulty").unwrap();
            let ts = parse_json_u64(&work, "solve_timestamp_secs").unwrap();
            let nonce = (0..100_000)
                .find(|&n| {
                    NetworkDifficultyController::meets_target(
                        &compute_public_mining_pow_digest(&chal, &payout, ts, n),
                        diff,
                    )
                })
                .unwrap();
            let body = format!(
                r#"{{"height":{},"challenge_hex":"{}","payout_address":"{}","nonce":{},"solve_timestamp_secs":{}}}"#,
                height,
                hex_encode(&chal),
                payout,
                nonce,
                ts
            );
            let result = TestnetServer::route_request(
                &source,
                &HttpRequest::post_json("/mine/submit", body),
            );
            assert_eq!(result.status_code, 200, "{}", result.body);
        }
        assert_eq!(state.lock().unwrap().public_mining_height, 0);
        for _ in 0..2 {
            assert!(TestnetServer::probe_external_peer_health(&state, &key));
            let remote = source.lock().unwrap();
            let g = state.lock().unwrap();
            assert_eq!(g.public_mining_height, 2);
            assert_eq!(g.prev_work_hash, remote.prev_work_hash);
            assert_eq!(
                g.tokenomics.total_minted(),
                remote.tokenomics.total_minted()
            );
            assert_eq!(g.external_peers[&key].height, 2);
            assert!(g.external_peers[&key].verified_healthy);
            assert!(g.mined_proof(1).is_some());
        }
        let hash = state.lock().unwrap().prev_work_hash;
        source.lock().unwrap().prev_work_hash = [1; 32];
        assert!(!TestnetServer::probe_external_peer_health(&state, &key));
        assert_eq!(state.lock().unwrap().prev_work_hash, hash);
        stop.store(true, Ordering::Release);
        thread.join().unwrap();
    }
}
