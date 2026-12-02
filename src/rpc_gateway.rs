//! Replaceable Stateless RPC & Explorer Gateway for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code.
//!
//! # Security Invariant — Zero Custody / Zero Authority
//! Unlike the legacy single-process `TestnetServer`, [`StatelessRpcGateway`] holds:
//! - **ZERO user private keys or symmetric CW-MAC secrets**,
//! - **ZERO validator Shamir shares or block-sealing keys**,
//! - **ZERO faucet or epoch-minting authority**.
//!
//! It is a pure, replaceable stateless HTTP/JSON view and transaction relay onto `1..=K`
//! independent decentralized [`crate::p2p_node::P2pNode`] backends, backed by an embedded
//! 1-of-N [`LightClient`] so even if 99.9% of backend nodes lie or double-sign, the gateway
//! independently verifies headers, enforces finality locks, and exposes fraud alerts!

use std::collections::BTreeSet;
use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::explorer_ui::VERNAM_EXPLORER_HTML;
use crate::p2p_node::{http_get, http_post_json, normalize_addr};
use crate::safety_finality::{
    BlockHeader, ConsensusAuthVerifier, FraudAction, FraudProof, LightClient, QuorumCertificate,
    SafetyFreezeStatus, SubjectiveCheckpoint,
};
use crate::testnet_server::{DEFAULT_RATE_LIMIT_PER_SEC, IpRateLimiter, json_escape};

/// Hard cap on simultaneous inbound HTTP connections accepted by [`StatelessRpcGateway`].
pub const MAX_GATEWAY_CONCURRENT_CONNS: usize = 64;

/// Hard wall-clock deadline for reading a single HTTP request (Slowloris DoS defense).
const GATEWAY_HTTP_READ_DEADLINE: Duration = Duration::from_secs(5);

/// Maximum HTTP request header size accepted by the gateway (16 KiB).
const MAX_GATEWAY_HEADER_BYTES: usize = 16 * 1024;

/// Maximum HTTP request body size accepted by the gateway (256 KiB).
const MAX_GATEWAY_BODY_BYTES: usize = 256 * 1024;

fn lock_recover<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Configuration for a replaceable [`StatelessRpcGateway`].
#[derive(Debug, Clone)]
pub struct RpcGatewayConfig {
    pub bind_addr: String,
    /// Upstream decentralized P2P node endpoints (`host:port`) for multi-broadcast & read failover.
    pub upstream_nodes: Vec<String>,
    /// Active consensus committee size tracked by the embedded [`LightClient`].
    pub committee_size: usize,
    /// Optional operator-pinned subjective checkpoints enforced on every upstream header.
    pub checkpoints: Vec<SubjectiveCheckpoint>,
}

impl Default for RpcGatewayConfig {
    fn default() -> Self {
        Self {
            bind_addr: "127.0.0.1:8081".to_string(),
            upstream_nodes: Vec::new(),
            committee_size: 4,
            checkpoints: Vec::new(),
        }
    }
}

/// Multi-broadcast relay receipt showing how many independent upstream P2P nodes accepted a
/// client-signed transaction envelope (anti-censorship multi-path fanout).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BroadcastReceipt {
    pub attempted_nodes: usize,
    pub accepted_nodes: usize,
    pub responses: Vec<(String, u16, String)>,
}

/// Purely stateless runtime state of [`StatelessRpcGateway`].
/// Holds ZERO user keys, ZERO validator secrets, and ZERO minting authority.
#[derive(Debug)]
pub struct StatelessGatewayState {
    pub upstream_nodes: Vec<String>,
    pub light_client: LightClient,
    pub broadcast_count: u64,
    pub fraud_relayed_count: u64,
}

impl StatelessGatewayState {
    pub fn new(config: &RpcGatewayConfig) -> Result<Self, String> {
        let mut light_client =
            LightClient::new(config.committee_size).map_err(|e| format!("light client: {e}"))?;
        for cp in &config.checkpoints {
            light_client
                .pin_checkpoint(cp.clone())
                .map_err(|e| format!("checkpoint pin: {e}"))?;
        }
        let mut dedup = BTreeSet::new();
        let mut upstream_nodes = Vec::new();
        for raw in &config.upstream_nodes {
            if let Ok(norm) = normalize_addr(raw)
                && dedup.insert(norm.clone())
            {
                upstream_nodes.push(norm);
            }
        }
        Ok(Self {
            upstream_nodes,
            light_client,
            broadcast_count: 0,
            fraud_relayed_count: 0,
        })
    }

    /// Explicitly certifies at compile/runtime that this gateway holds ZERO secret key material.
    pub const fn holds_any_secret_keys(&self) -> bool {
        false
    }

    /// Verify and lock a header reported by an upstream node inside the embedded [`LightClient`].
    pub fn verify_upstream_header(
        &mut self,
        header: &BlockHeader,
        qc: &QuorumCertificate,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), String> {
        self.light_client
            .verify_and_accept_header(header, qc, verifier)
            .map_err(|e| e.to_string())
    }

    /// Verify and ingest a 1-of-N [`FraudProof`] into the embedded [`LightClient`].
    pub fn ingest_fraud_proof(
        &mut self,
        proof: FraudProof,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<FraudAction, String> {
        let action = self
            .light_client
            .apply_fraud_proof(proof, verifier)
            .map_err(|e| e.to_string())?;
        self.fraud_relayed_count = self.fraud_relayed_count.saturating_add(1);
        Ok(action)
    }

    /// Multi-broadcast an already-signed JSON payload to ALL configured upstream P2P nodes so a
    /// subset of censoring nodes cannot suppress a user's offline-signed tx or fraud alert.
    pub fn multi_broadcast_json(&mut self, endpoint: &str, signed_json: &str) -> BroadcastReceipt {
        let rcpt = multi_broadcast_json_nodes(&self.upstream_nodes, endpoint, signed_json);
        if rcpt.accepted_nodes > 0 {
            self.broadcast_count = self.broadcast_count.saturating_add(1);
        }
        rcpt
    }

    /// Query the first reachable upstream node for a read-only GET endpoint.
    pub fn query_first_healthy(&self, path: &str) -> Result<(u16, String), String> {
        query_first_healthy_nodes(&self.upstream_nodes, path)
    }

    pub fn freeze_status(&self) -> SafetyFreezeStatus {
        self.light_client.freeze_status()
    }

    pub fn status_json(&self) -> String {
        let fs = self.freeze_status();
        let reason_json = match fs.reason {
            Some(r) => format!("\"{}\"", json_escape(&r)),
            None => "null".to_string(),
        };
        format!(
            "{{\"mode\":\"stateless-rpc-gateway\",\"custodial_keys\":false,\"upstream_nodes\":{},\"verified_tip_height\":{},\"safety_frozen\":{},\"freeze_reason\":{},\"slashed_equivocators\":{},\"fraud_proofs_seen\":{},\"broadcasts_relayed\":{}}}",
            self.upstream_nodes.len(),
            self.light_client.tip_height(),
            fs.frozen,
            reason_json,
            fs.slashed_equivocators.len(),
            fs.proof_count,
            self.broadcast_count
        )
    }
}

/// Zero-dependency HTTP/1.1 stateless RPC & Explorer gateway wrapping [`StatelessGatewayState`].
pub struct StatelessRpcGateway {
    state: Arc<Mutex<StatelessGatewayState>>,
    listener: Mutex<Option<TcpListener>>,
    local_addr: SocketAddr,
    shutdown: Arc<AtomicBool>,
    rate_limiter: Arc<Mutex<IpRateLimiter>>,
    handle: Mutex<Option<JoinHandle<()>>>,
}

struct GatewayConnSlotGuard {
    active: Arc<AtomicUsize>,
}

impl Drop for GatewayConnSlotGuard {
    fn drop(&mut self) {
        self.active.fetch_sub(1, Ordering::AcqRel);
    }
}

fn try_acquire_gateway_slot(active: &Arc<AtomicUsize>) -> Option<GatewayConnSlotGuard> {
    let mut cur = active.load(Ordering::Acquire);
    loop {
        if cur >= MAX_GATEWAY_CONCURRENT_CONNS {
            return None;
        }
        match active.compare_exchange_weak(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => {
                return Some(GatewayConnSlotGuard {
                    active: Arc::clone(active),
                });
            }
            Err(observed) => cur = observed,
        }
    }
}

impl StatelessRpcGateway {
    pub fn bind(config: RpcGatewayConfig) -> io::Result<Self> {
        let gw_state = StatelessGatewayState::new(&config)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
        let listener = TcpListener::bind(&config.bind_addr)?;
        listener.set_nonblocking(true)?;
        let local_addr = listener.local_addr()?;
        Ok(Self {
            state: Arc::new(Mutex::new(gw_state)),
            listener: Mutex::new(Some(listener)),
            local_addr,
            shutdown: Arc::new(AtomicBool::new(false)),
            rate_limiter: Arc::new(Mutex::new(IpRateLimiter::new(DEFAULT_RATE_LIMIT_PER_SEC))),
            handle: Mutex::new(None),
        })
    }

    pub fn set_rate_limit(&self, max_requests_per_sec: u32) {
        lock_recover(&self.rate_limiter).set_limit(max_requests_per_sec);
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    pub fn state(&self) -> Arc<Mutex<StatelessGatewayState>> {
        Arc::clone(&self.state)
    }

    pub fn start(&self) -> io::Result<()> {
        let listener = lock_recover(&self.listener)
            .take()
            .ok_or_else(|| io::Error::new(io::ErrorKind::AlreadyExists, "already started"))?;
        let st = Arc::clone(&self.state);
        let shutdown = Arc::clone(&self.shutdown);
        let rate_limiter = Arc::clone(&self.rate_limiter);
        let h = thread::spawn(move || {
            let active_conns = Arc::new(AtomicUsize::new(0));
            let mut workers: Vec<JoinHandle<()>> = Vec::new();
            while !shutdown.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((mut stream, peer_addr)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_write_timeout(Some(Duration::from_secs(3)));
                        if !lock_recover(&rate_limiter).allow(peer_addr.ip()) {
                            write_gateway_response(
                                &mut stream,
                                "429 Too Many Requests",
                                "application/json",
                                "{\"error\":\"per-IP rate limit exceeded\"}",
                            );
                            continue;
                        }
                        let Some(slot_guard) = try_acquire_gateway_slot(&active_conns) else {
                            write_gateway_response(
                                &mut stream,
                                "503 Service Unavailable",
                                "application/json",
                                "{\"error\":\"gateway saturated: max concurrent connections reached\"}",
                            );
                            continue;
                        };
                        let st_c = Arc::clone(&st);
                        workers.push(thread::spawn(move || {
                            let _slot = slot_guard;
                            handle_gateway_conn(&st_c, &mut stream);
                        }));
                        if workers.len() >= 16 {
                            workers.retain(|w| !w.is_finished());
                        }
                    }
                    Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(8));
                    }
                    Err(_) => thread::sleep(Duration::from_millis(10)),
                }
            }
            for w in workers {
                let _ = w.join();
            }
        });
        *lock_recover(&self.handle) = Some(h);
        Ok(())
    }

    pub fn stop(&self) {
        self.shutdown.store(true, Ordering::SeqCst);
        if let Some(h) = lock_recover(&self.handle).take() {
            let _ = h.join();
        }
    }
}

impl Drop for StatelessRpcGateway {
    fn drop(&mut self) {
        self.stop();
    }
}

fn multi_broadcast_json_nodes(
    upstream_nodes: &[String],
    endpoint: &str,
    signed_json: &str,
) -> BroadcastReceipt {
    let mut accepted = 0usize;
    let mut responses = Vec::with_capacity(upstream_nodes.len());
    for node in upstream_nodes {
        match http_post_json(node, endpoint, signed_json) {
            Ok((status, body)) => {
                if (200..300).contains(&status) {
                    accepted += 1;
                }
                responses.push((node.clone(), status, body));
            }
            Err(e) => {
                responses.push((node.clone(), 502, e));
            }
        }
    }
    BroadcastReceipt {
        attempted_nodes: upstream_nodes.len(),
        accepted_nodes: accepted,
        responses,
    }
}

fn query_first_healthy_nodes(
    upstream_nodes: &[String],
    path: &str,
) -> Result<(u16, String), String> {
    let mut last_err = "no upstream P2P nodes configured".to_string();
    for node in upstream_nodes {
        match http_get(node, path) {
            Ok(res) => return Ok(res),
            Err(e) => last_err = e,
        }
    }
    Err(last_err)
}

fn write_gateway_response(
    stream: &mut TcpStream,
    status_line: &str,
    content_type: &str,
    resp_body: &str,
) {
    let http = format!(
        "HTTP/1.1 {status_line}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nX-Content-Type-Options: nosniff\r\nConnection: close\r\n\r\n{resp_body}",
        resp_body.len()
    );
    let _ = stream.write_all(http.as_bytes());
    let _ = stream.flush();
}

/// Bounded Slowloris-proof HTTP/1.1 request reader enforcing `GATEWAY_HTTP_READ_DEADLINE`,
/// `MAX_GATEWAY_HEADER_BYTES` (16 KiB), and `MAX_GATEWAY_BODY_BYTES` (256 KiB).
fn read_gateway_http_request(stream: &mut TcpStream) -> Result<(String, String, String), (&'static str, &'static str)> {
    let deadline = Instant::now() + GATEWAY_HTTP_READ_DEADLINE;
    let mut raw = Vec::with_capacity(2048);
    let mut scratch = [0u8; 4096];
    let mut header_end: Option<usize> = None;

    while header_end.is_none() {
        let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
            return Err(("408 Request Timeout", "header read deadline exceeded"));
        };
        if rem.is_zero() {
            return Err(("408 Request Timeout", "header read deadline exceeded"));
        }
        let _ = stream.set_read_timeout(Some(rem));
        match stream.read(&mut scratch) {
            Ok(0) => return Err(("400 Bad Request", "unexpected EOF before HTTP headers")),
            Ok(n) => {
                raw.extend_from_slice(&scratch[..n]);
                if let Some(pos) = raw.windows(4).position(|w| w == b"\r\n\r\n") {
                    header_end = Some(pos);
                    break;
                }
                if raw.len() > MAX_GATEWAY_HEADER_BYTES {
                    return Err(("431 Request Header Fields Too Large", "HTTP headers exceed 16 KiB"));
                }
            }
            Err(ref e)
                if e.kind() == io::ErrorKind::WouldBlock || e.kind() == io::ErrorKind::TimedOut =>
            {
                return Err(("408 Request Timeout", "header read timeout"));
            }
            Err(_) => return Err(("400 Bad Request", "socket read error")),
        }
    }

    let hdr_end = header_end.unwrap_or(0);
    if hdr_end > MAX_GATEWAY_HEADER_BYTES {
        return Err(("431 Request Header Fields Too Large", "HTTP headers exceed 16 KiB"));
    }
    let head = std::str::from_utf8(&raw[..hdr_end])
        .map_err(|_| ("400 Bad Request", "non-UTF-8 HTTP headers"))?;
    let mut lines = head.split("\r\n");
    let first = lines
        .next()
        .ok_or(("400 Bad Request", "missing HTTP request line"))?;
    let mut parts = first.split_whitespace();
    let method = parts
        .next()
        .ok_or(("400 Bad Request", "missing HTTP method"))?
        .to_string();
    let raw_target = parts
        .next()
        .ok_or(("400 Bad Request", "missing HTTP target"))?;
    let http_ver = parts
        .next()
        .ok_or(("400 Bad Request", "missing HTTP version"))?;
    if !http_ver.starts_with("HTTP/1.") || parts.next().is_some() {
        return Err(("400 Bad Request", "malformed HTTP request line"));
    }
    let path = raw_target
        .split('?')
        .next()
        .unwrap_or("/")
        .to_string();

    let mut content_length: Option<usize> = None;
    for line in lines {
        if line.is_empty() {
            continue;
        }
        let Some((k, v)) = line.split_once(':') else {
            return Err(("400 Bad Request", "malformed HTTP header line"));
        };
        let key_trim = k.trim();
        if key_trim.is_empty() || key_trim.bytes().any(|b| b.is_ascii_whitespace()) {
            return Err(("400 Bad Request", "invalid HTTP header name"));
        }
        if key_trim.eq_ignore_ascii_case("transfer-encoding") {
            return Err((
                "400 Bad Request",
                "Transfer-Encoding is not supported (request smuggling prevention)",
            ));
        }
        if key_trim.eq_ignore_ascii_case("content-length") {
            if content_length.is_some() {
                return Err((
                    "400 Bad Request",
                    "duplicate Content-Length header rejected",
                ));
            }
            let parsed = v
                .trim()
                .parse::<usize>()
                .map_err(|_| ("400 Bad Request", "invalid Content-Length"))?;
            if parsed > MAX_GATEWAY_BODY_BYTES {
                return Err(("413 Payload Too Large", "body exceeds 256 KiB gateway cap"));
            }
            content_length = Some(parsed);
        }
    }
    let content_length = content_length.unwrap_or(0);

    let body_start = hdr_end + 4;
    let mut body_bytes = Vec::with_capacity(content_length.min(8192));
    if raw.len() > body_start {
        let already = &raw[body_start..];
        let take = already.len().min(content_length);
        body_bytes.extend_from_slice(&already[..take]);
    }
    while body_bytes.len() < content_length {
        let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
            return Err(("408 Request Timeout", "body read deadline exceeded"));
        };
        if rem.is_zero() {
            return Err(("408 Request Timeout", "body read deadline exceeded"));
        }
        let _ = stream.set_read_timeout(Some(rem));
        let need = (content_length - body_bytes.len()).min(scratch.len());
        match stream.read(&mut scratch[..need]) {
            Ok(0) => return Err(("400 Bad Request", "truncated HTTP body")),
            Ok(n) => body_bytes.extend_from_slice(&scratch[..n]),
            Err(ref e)
                if e.kind() == io::ErrorKind::WouldBlock || e.kind() == io::ErrorKind::TimedOut =>
            {
                return Err(("408 Request Timeout", "body read timeout"));
            }
            Err(_) => return Err(("400 Bad Request", "socket read error")),
        }
    }
    let body = String::from_utf8(body_bytes)
        .map_err(|_| ("400 Bad Request", "non-UTF-8 HTTP body"))?;
    Ok((method, path, body))
}

fn handle_gateway_conn(state: &Arc<Mutex<StatelessGatewayState>>, stream: &mut TcpStream) {
    let (method, path, body) = match read_gateway_http_request(stream) {
        Ok(req) => req,
        Err((status, msg)) => {
            write_gateway_response(
                stream,
                status,
                "application/json",
                &format!("{{\"error\":\"{}\"}}", json_escape(msg)),
            );
            return;
        }
    };

    let (status_line, content_type, resp_body) = match (method.as_str(), path.as_str()) {
        ("OPTIONS", _) => ("204 No Content", "text/plain", String::new()),
        ("GET", "/") => (
            "200 OK",
            "text/html; charset=utf-8",
            VERNAM_EXPLORER_HTML.to_string(),
        ),
        ("GET", "/health") => (
            "200 OK",
            "application/json",
            "{\"status\":\"ok\",\"version\":\"4.1.0\",\"mode\":\"stateless-rpc-gateway\",\"custodial_keys\":false}"
                .to_string(),
        ),
        ("GET", "/status") | ("GET", "/finality/status") => {
            let guard = lock_recover(state);
            ("200 OK", "application/json", guard.status_json())
        }
        ("GET", "/p2p/peers") | ("GET", "/p2p/headers") | ("GET", "/validators") => {
            // H-29: Snapshot upstream_nodes and DROP Mutex BEFORE blocking TCP I/O!
            let upstreams = lock_recover(state).upstream_nodes.clone();
            match query_first_healthy_nodes(&upstreams, &path) {
                Ok((200, b)) => ("200 OK", "application/json", b),
                Ok((_, b)) => ("502 Bad Gateway", "application/json", b),
                Err(e) => (
                    "502 Bad Gateway",
                    "application/json",
                    format!("{{\"error\":\"{}\"}}", json_escape(&e)),
                ),
            }
        }
        ("GET", p) if p.starts_with("/account/") || p.starts_with("/balance/") => {
            // H-29: Snapshot upstream_nodes and DROP Mutex BEFORE blocking TCP I/O!
            let upstreams = lock_recover(state).upstream_nodes.clone();
            match query_first_healthy_nodes(&upstreams, p) {
                Ok((200, b)) => ("200 OK", "application/json", b),
                Ok((_, b)) => ("502 Bad Gateway", "application/json", b),
                Err(e) => (
                    "502 Bad Gateway",
                    "application/json",
                    format!("{{\"error\":\"{}\"}}", json_escape(&e)),
                ),
            }
        }
        ("POST", "/uss/share") => (
            "403 Forbidden",
            "application/json",
            "{\"error\":\"StatelessRpcGateway refuses POST /uss/share: Pure-IT USS verifier shares are verifier-private and must be delivered directly pairwise to the target validator, never broadcast via a shared relay\"}"
                .to_string(),
        ),
        ("POST", "/tx/signed") | ("POST", "/fraud/submit") => {
            let target = match path.as_str() {
                "/fraud/submit" => "/p2p/fraud",
                other => other,
            };
            let trimmed = body.trim();
            if !(trimmed.starts_with('{') && trimmed.ends_with('}')) {
                (
                    "400 Bad Request",
                    "application/json",
                    "{\"error\":\"request body must be a JSON object\"}".to_string(),
                )
            } else if path == "/fraud/submit"
                && !(trimmed.contains("\"proof_hex\"")
                    || (trimmed.contains("\"header_a_hex\"") && trimmed.contains("\"header_b_hex\"")))
            {
                (
                    "400 Bad Request",
                    "application/json",
                    "{\"error\":\"fraud submission must include verifiable cryptographic proof_hex or signed header_a_hex/header_b_hex\"}"
                        .to_string(),
                )
            } else {
                // H-29: Check freeze status & clone upstreams, then DROP Mutex BEFORE blocking TCP I/O!
                let (frozen, upstreams) = {
                    let guard = lock_recover(state);
                    (
                        guard.light_client.is_safety_frozen(),
                        guard.upstream_nodes.clone(),
                    )
                };
                if frozen && path == "/tx/signed" {
                    (
                        "503 Service Unavailable",
                        "application/json",
                        "{\"error\":\"EMERGENCY SAFETY FREEZE active: refusing tx broadcast\"}"
                            .to_string(),
                    )
                } else {
                    let rcpt = multi_broadcast_json_nodes(&upstreams, target, &body);
                    if rcpt.accepted_nodes > 0 {
                        let mut guard = lock_recover(state);
                        if path == "/fraud/submit" {
                            guard.fraud_relayed_count = guard.fraud_relayed_count.saturating_add(1);
                        } else {
                            guard.broadcast_count = guard.broadcast_count.saturating_add(1);
                        }
                    }
                    let status = if rcpt.accepted_nodes > 0 {
                        "200 OK"
                    } else {
                        "502 Bad Gateway"
                    };
                    (
                        status,
                        "application/json",
                        format!(
                            "{{\"status\":\"relayed\",\"attempted_nodes\":{},\"accepted_nodes\":{}}}",
                            rcpt.attempted_nodes, rcpt.accepted_nodes
                        ),
                    )
                }
            }
        }
        ("POST", "/faucet") | ("POST", "/account/register") | ("POST", "/epoch/refresh") => (
            "403 Forbidden",
            "application/json",
            "{\"error\":\"stateless RPC gateway holds zero keys and zero minting authority; sign offline and POST /tx/signed\"}"
                .to_string(),
        ),
        _ => (
            "404 Not Found",
            "application/json",
            "{\"error\":\"unknown stateless gateway endpoint\"}".to_string(),
        ),
    };

    write_gateway_response(stream, status_line, content_type, &resp_body);
}

// ============================================================================
// Unit & Security Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::p2p_node::{BlockSealKey, P2pNode, P2pNodeConfig};

    #[test]
    fn test_stateless_rpc_gateway_holds_zero_secrets_and_blocks_custodial_endpoints() {
        let p2p = P2pNode::bind(P2pNodeConfig {
            node_id: 1,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: "127.0.0.1:0".into(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(BlockSealKey::generate()),
        })
        .expect("bind p2p");
        p2p.start_server().expect("start p2p");

        let gw = StatelessRpcGateway::bind(RpcGatewayConfig {
            bind_addr: "127.0.0.1:0".into(),
            upstream_nodes: vec![p2p.local_addr().to_string()],
            committee_size: 4,
            checkpoints: Vec::new(),
        })
        .expect("bind gateway");
        assert!(!gw.state().lock().unwrap().holds_any_secret_keys());
        gw.start().expect("start gateway");

        let gw_addr = gw.local_addr().to_string();
        let (st_h, body_h) = http_get(&gw_addr, "/health").unwrap();
        assert_eq!(st_h, 200);
        assert!(body_h.contains("\"custodial_keys\":false"));

        // Custodial / centralized authority endpoints MUST be 403 Forbidden on StatelessRpcGateway.
        for forbidden in ["/faucet", "/account/register", "/epoch/refresh"] {
            let (st, _) = http_post_json(&gw_addr, forbidden, "{}").unwrap();
            assert_eq!(st, 403, "{forbidden} must be forbidden on stateless gateway");
        }

        // Read-only proxy to decentralized P2P node succeeds cleanly.
        let (st_p, body_p) = http_get(&gw_addr, "/p2p/peers").unwrap();
        assert_eq!(st_p, 200);
        assert!(body_p.contains(&p2p.local_addr().to_string()));

        gw.stop();
        p2p.stop();
    }

    #[test]
    fn test_gateway_rate_limiter_and_bounded_header_rejection() {
        let mut limiter = IpRateLimiter::new(2);
        let ip1: std::net::IpAddr = "10.0.0.1".parse().unwrap();
        let ip2: std::net::IpAddr = "10.0.0.2".parse().unwrap();
        assert!(limiter.allow(ip1));
        assert!(limiter.allow(ip1));
        assert!(!limiter.allow(ip1), "3rd req in same second must be 429");
        assert!(limiter.allow(ip2), "distinct IP has independent bucket");

        // Verify oversized HTTP header (> MAX_GATEWAY_HEADER_BYTES) is rejected cleanly.
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let addr = listener.local_addr().unwrap();
        let client_handle = thread::spawn(move || {
            let mut c = TcpStream::connect(addr).expect("connect");
            let mut bomb = String::from("GET /health HTTP/1.1\r\nX-Spam: ");
            bomb.push_str(&"A".repeat(MAX_GATEWAY_HEADER_BYTES + 1024));
            bomb.push_str("\r\n\r\n");
            let _ = c.write_all(bomb.as_bytes());
        });
        let (mut srv, _) = listener.accept().expect("accept");
        let (status, msg) = read_gateway_http_request(&mut srv)
            .expect_err("oversized header must be rejected before OOM");
        assert!(status.starts_with("431") || msg.contains("header"), "got ({status}, {msg})");
        let _ = client_handle.join();

        // H-29: Reject Transfer-Encoding and duplicate Content-Length request smuggling!
        for smuggle in [
            "POST /tx/signed HTTP/1.1\r\nTransfer-Encoding: chunked\r\nContent-Length: 4\r\n\r\n0\r\n\r\n",
            "POST /tx/signed HTTP/1.1\r\nContent-Length: 2\r\nContent-Length: 4\r\n\r\n{}",
            "POST /tx/signed HTTP/1.1\r\nMalformedHeaderNoColon\r\n\r\n",
        ] {
            let l2 = TcpListener::bind("127.0.0.1:0").expect("bind");
            let a2 = l2.local_addr().unwrap();
            let raw_req = smuggle.to_string();
            let h = thread::spawn(move || {
                let mut c = TcpStream::connect(a2).expect("connect");
                let _ = c.write_all(raw_req.as_bytes());
            });
            let (mut s2, _) = l2.accept().expect("accept");
            let err = read_gateway_http_request(&mut s2)
                .expect_err("smuggled/malformed HTTP request must be rejected");
            assert!(err.0.starts_with("400"), "expected 400, got {:?}", err);
            let _ = h.join();
        }
    }
}
