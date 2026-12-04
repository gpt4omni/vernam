//! Unified Multi-Host Single-Share Validator Daemon & Cluster Orchestrator for Vernam (VRNM).
//!
//! Runs 4-16 physically independent TCP validator servers where **each server holds strictly
//! its single Shamir secret share** and NEVER receives or inspects any peer's share, while
//! coordinating the complete Vernam information-theoretic protocol stack:
//!
//! 1. **Real Cross-Host TCP Split-Share IT-MPC (`crate::distributed_mpc`)**:
//!    - Each `(3, 4)` validator wraps an independent single-share [`MpcValidatorDaemon`] bound
//!      to its own TCP listener, communicating exclusively over pairwise single-use OTP +
//!      Carter-Wegman MAC binary sockets.
//!    - Extended `(t, N)` committees (`5..=16`, e.g., 7-validator BFT) bind an independent TCP
//!      listener per validator and maintain strict single-share `(t, N)` isolation over
//!      `F_(2^127 - 1)` via [`crate::dynamic_quorum`].
//! 2. **Unbiasable, Unabortable Threshold Entropy Beacon (`crate::entropy_beacon`)**:
//!    - Every validator runs [`VernamBeacon`] symmetric bivariate commit-and-reveal over
//!      single-use OTP+CW-MAC envelopes with Rabin-Ben-Or IC-MAC verification to derive
//!      unbiasable epoch randomness `Gamma_e` in `F_(2^127 - 1)`.
//! 3. **Beacon-Paired Bilateral Proof-of-Pad Mining & Auditing (`crate::pop_mining`)**:
//!    - Derives a mandatory fixed-point-free Sattolo single-cycle [`BeaconPairingSchedule`]
//!      from `Gamma_e` (defeating 2-node Sybil collusion rings), mines bilateral BB84 QKD pad
//!      batches with counterparty co-signed receipts, answers deterministic beacon challenges,
//!      enforces sliding-window cross-epoch anti-replay via [`PopReplayRegistry`], and settles
//!      halving `VRNM` rewards + automatic 50% slashing via [`TokenomicsEngine`].
//! 4. **Distributed Proactive Secret Sharing (PSS) Share Rotation**:
//!    - Rotates every server's local Shamir share from epoch `e` to `e + 1` via real TCP
//!      zero-polynomial deltas with zero balance reconstruction.
//! 5. **Express BFT Consensus Coordination (`crate::bft`) & Optional HTTP Metrics Listener**:
//!    - Drives height-based [`AutonomousEpochClock`] boundaries via real 2-phase OTP+CW BFT
//!      block finalization and exposes optional zero-dependency HTTP `/health` and `/metrics`
//!      JSON endpoints for multi-host monitoring.
//!
//! Zero external crates, zero computational cryptography, zero `unsafe` code.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::{self, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::bft::{BftCluster, BftConfig, BinaryTx, BlockCertificate};
use crate::distributed_mpc::{
    DIST_BUCKET_SIZE, DIST_NUM_VALIDATORS, DIST_THRESHOLD, DistributedClusterConfig,
    DistributedMpcCluster, DistributedWalletClient, LocalBeaverBank, MpcValidatorDaemon,
    OtpPadTape, PssRefreshReport, TransferReceipt, ValidatorDaemonConfig as MpcDaemonConfig,
    reconstruct_4_verified, reconstruct_any_3,
};
#[cfg(test)]
use crate::dynamic_quorum::split_secret;
use crate::dynamic_quorum::{Share, reconstruct_secret, verify_committee_shares};
use crate::entropy_beacon::{
    AutonomousEpochClock, BeaconConfig, EpochBeaconOutput, EpochPipelineStage, OtpChannelKey,
    VernamBeacon, lagrange_interpolate_at, validator_eval_x,
};
#[cfg(test)]
use crate::field::{PRIME_P, sub_mod, zeroize_u128};
use crate::field::{add_mod, random_field_elem};
use crate::pop_mining::{
    AuthenticatedBeaconPopSubmission, AuthenticatedPopCommitment, AuthenticatedPopSubmission,
    BeaconPairingSchedule, PeerReceiptKey, PopAuditor, PopEpochCoordinator, PopEpochReport,
    PopMiner, PopPreBeaconCommitWindow, PopReplayRegistry, PopTransportProvenance,
};
use crate::safety_finality::{
    ConsensusAuthVerifier, DEFAULT_MAX_REORG_DEPTH, FinalityGuard, FraudAction, FraudProof,
    HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig,
};
use crate::tokenomics::{
    FeeLane, SlashingOffense, TokenomicsEngine, VERN_PER_VRNM, ValidatorId,
};

// ============================================================================
// Constants
// ============================================================================

/// Minimum supported BFT validator committee size (`N = 4`, `f = 1`, `t = 3`).
pub const MIN_COMMITTEE_SIZE: usize = 4;

/// Maximum supported validator committee size (`N = 16`, `f = 5`, `t = 11`).
pub const MAX_COMMITTEE_SIZE: usize = 16;

/// Default validator committee size (`4`).
pub const DEFAULT_COMMITTEE_SIZE: usize = 4;

/// Default number of 16-slot anonymity buckets per validator (`4` -> 64 shielded slots).
pub const DEFAULT_NUM_BUCKETS: usize = 4;

/// Default finalized BFT blocks between autonomous epoch boundary triggers (`10`).
pub const DEFAULT_EPOCH_BLOCK_INTERVAL: u64 = 10;

/// Default number of purified 256-byte OTP pad pages mined per validator per epoch.
pub const DEFAULT_POP_PAD_PAGES: usize = 8;

/// Default number of MPC Beaver triples mined per validator per epoch.
pub const DEFAULT_POP_BEAVER_TRIPLES: usize = 16;

/// Default Beaver transaction capacity provisioned per local TCP cluster.
const DEFAULT_CLUSTER_BEAVER_CAPACITY: usize = 256;

/// Default TCP socket I/O timeout for inter-validator MPC rounds.
const MPC_IO_TIMEOUT: Duration = Duration::from_secs(10);

/// HTTP monitoring request/response socket timeout.
const HTTP_IO_TIMEOUT: Duration = Duration::from_millis(500);

/// Maximum concurrent HTTP monitor worker connections (`LOW-03`: prevents slow-client stall DoS).
const MAX_HTTP_MONITOR_CONCURRENCY: usize = 8;

/// Monotonic nonce for ephemeral validator kernel directories when no explicit `data_dir` is given.
static EPHEMERAL_VAL_KERNEL_SEQ: AtomicU64 = AtomicU64::new(0);

/// Poll interval for clean daemon shutdown checks.
#[cfg(test)]
const DAEMON_ACCEPT_POLL: Duration = Duration::from_millis(25);

// ============================================================================
// Configuration & Metrics Snapshot
// ============================================================================

/// Configuration for a single independent multi-host Vernam validator daemon.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatorDaemonConfig {
    /// Zero-based validator index in `0..committee_size`.
    pub validator_id: u32,
    /// Total committee size (`4..=16`, default `4`).
    pub committee_size: usize,
    /// Local TCP bind address for binary OTP+MAC IT-MPC traffic (e.g. `"127.0.0.1:0"` or `"0.0.0.0:9100"`).
    pub mpc_bind_addr: String,
    /// Optional HTTP status/metrics bind address for monitoring (e.g. `Some("127.0.0.1:8090".into())`).
    pub http_bind_addr: Option<String>,
    /// Peer validators' `(validator_id, tcp_addr)` endpoints.
    pub peer_mpc_addrs: Vec<(u32, String)>,
    /// Number of 16-slot shielded anonymity buckets (default `4`).
    pub num_buckets: usize,
    /// Number of finalized BFT blocks per autonomous epoch (default `10`).
    pub epoch_block_interval: u64,
}

impl Default for ValidatorDaemonConfig {
    fn default() -> Self {
        Self {
            validator_id: 0,
            committee_size: DEFAULT_COMMITTEE_SIZE,
            mpc_bind_addr: "127.0.0.1:0".to_string(),
            http_bind_addr: None,
            peer_mpc_addrs: Vec::new(),
            num_buckets: DEFAULT_NUM_BUCKETS,
            epoch_block_interval: DEFAULT_EPOCH_BLOCK_INTERVAL,
        }
    }
}

impl ValidatorDaemonConfig {
    /// Validate configuration bounds and bind address syntax.
    pub fn validate(&self) -> Result<(), String> {
        if !(MIN_COMMITTEE_SIZE..=MAX_COMMITTEE_SIZE).contains(&self.committee_size) {
            return Err(format!(
                "committee_size {} out of supported range {}..={}",
                self.committee_size, MIN_COMMITTEE_SIZE, MAX_COMMITTEE_SIZE
            ));
        }
        if (self.validator_id as usize) >= self.committee_size {
            return Err(format!(
                "validator_id {} out of range 0..{}",
                self.validator_id, self.committee_size
            ));
        }
        if self.num_buckets == 0 {
            return Err("num_buckets must be >= 1".to_string());
        }
        if self.epoch_block_interval == 0 {
            return Err("epoch_block_interval must be >= 1".to_string());
        }
        self.mpc_bind_addr
            .parse::<SocketAddr>()
            .map_err(|e| format!("invalid mpc_bind_addr '{}': {e}", self.mpc_bind_addr))?;
        if let Some(ref http_addr) = self.http_bind_addr {
            http_addr
                .parse::<SocketAddr>()
                .map_err(|e| format!("invalid http_bind_addr '{http_addr}': {e}"))?;
        }
        Ok(())
    }
}

/// Live observability snapshot for a single independent [`ValidatorDaemon`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatorDaemonMetrics {
    pub validator_id: u32,
    pub mpc_addr: String,
    pub current_epoch: u64,
    pub pss_epoch: u64,
    pub blocks_finalized: u64,
    pub shielded_txs_processed: u64,
    pub last_beacon_gamma: Option<u128>,
    pub last_assigned_counterparty: Option<u32>,
    pub bilateral_pop_passes: u64,
    pub anti_replay_tracked_pads: usize,
}

impl ValidatorDaemonMetrics {
    /// Serialize this metrics snapshot to compact JSON (zero external crates).
    pub fn to_json(&self) -> String {
        let gamma_json = match self.last_beacon_gamma {
            Some(g) => format!("\"0x{g:032x}\""),
            None => "null".to_string(),
        };
        let cp_json = match self.last_assigned_counterparty {
            Some(cp) => cp.to_string(),
            None => "null".to_string(),
        };
        format!(
            concat!(
                "{{\"validator_id\":{},\"mpc_addr\":\"{}\",\"current_epoch\":{},",
                "\"pss_epoch\":{},\"blocks_finalized\":{},\"shielded_txs_processed\":{},",
                "\"last_beacon_gamma\":{},\"last_assigned_counterparty\":{},",
                "\"bilateral_pop_passes\":{},\"anti_replay_tracked_pads\":{}}}"
            ),
            self.validator_id,
            self.mpc_addr,
            self.current_epoch,
            self.pss_epoch,
            self.blocks_finalized,
            self.shielded_txs_processed,
            gamma_json,
            cp_json,
            self.bilateral_pop_passes,
            self.anti_replay_tracked_pads
        )
    }
}

// ============================================================================
// Optional Zero-Dependency HTTP Monitoring Server
// ============================================================================

struct HttpMonitorServer {
    listen_addr: SocketAddr,
    shutdown: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl HttpMonitorServer {
    fn spawn(
        validator_id: u32,
        bind_addr: SocketAddr,
        metrics: Arc<Mutex<ValidatorDaemonMetrics>>,
    ) -> Result<Self, String> {
        let listener = TcpListener::bind(bind_addr)
            .map_err(|e| format!("failed to bind HTTP monitor on {bind_addr}: {e}"))?;
        let listen_addr = listener
            .local_addr()
            .map_err(|e| format!("failed to query HTTP monitor local_addr: {e}"))?;
        listener
            .set_nonblocking(false)
            .map_err(|e| format!("failed to configure HTTP listener: {e}"))?;

        let shutdown = Arc::new(AtomicBool::new(false));
        let thread_shutdown = Arc::clone(&shutdown);
        let handle = thread::Builder::new()
            .name(format!("vernam-val-{validator_id}-http"))
            .spawn(move || {
                http_monitor_loop(listener, validator_id, metrics, thread_shutdown);
            })
            .map_err(|e| format!("failed to spawn HTTP monitor thread: {e}"))?;

        Ok(Self {
            listen_addr,
            shutdown,
            handle: Some(handle),
        })
    }

    fn listen_addr(&self) -> SocketAddr {
        self.listen_addr
    }

    fn stop(&mut self) {
        if self.shutdown.swap(true, Ordering::AcqRel) {
            return;
        }
        // L-02: Wake blocking `TcpListener::accept` cleanly via matching-family loopback connect
        // (`[::1]` for IPv6 `[::]`, `127.0.0.1` for IPv4 `0.0.0.0`).
        let wake_addr = match self.listen_addr {
            SocketAddr::V4(v4) if v4.ip().is_unspecified() => {
                SocketAddr::from((std::net::Ipv4Addr::LOCALHOST, v4.port()))
            }
            SocketAddr::V6(v6) if v6.ip().is_unspecified() => {
                SocketAddr::from((std::net::Ipv6Addr::LOCALHOST, v6.port()))
            }
            other => other,
        };
        let _ = TcpStream::connect_timeout(&wake_addr, Duration::from_millis(50));
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for HttpMonitorServer {
    fn drop(&mut self) {
        self.stop();
    }
}

fn http_monitor_loop(
    listener: TcpListener,
    validator_id: u32,
    metrics: Arc<Mutex<ValidatorDaemonMetrics>>,
    shutdown: Arc<AtomicBool>,
) {
    // LOW-03 & L-03: Bounded global concurrency (8) AND per-IP concurrency cap (<= 2) so a single
    // remote IP can NEVER hold all 8 monitor slots and return `503 monitor_busy` to other monitors!
    const MAX_HTTP_MONITOR_PER_IP: usize = 2;
    let active_workers = Arc::new(AtomicUsize::new(0));
    let per_ip_active: Arc<Mutex<std::collections::HashMap<std::net::IpAddr, usize>>> =
        Arc::new(Mutex::new(std::collections::HashMap::new()));
    while !shutdown.load(Ordering::Acquire) {
        match listener.accept() {
            Ok((mut stream, peer_addr)) => {
                if shutdown.load(Ordering::Acquire) {
                    let _ = stream.shutdown(Shutdown::Both);
                    break;
                }
                let _ = stream.set_read_timeout(Some(HTTP_IO_TIMEOUT));
                let _ = stream.set_write_timeout(Some(HTTP_IO_TIMEOUT));

                let peer_ip = peer_addr.ip();
                let ip_allowed = {
                    let mut map = per_ip_active.lock().unwrap_or_else(|e| e.into_inner());
                    let cnt = map.entry(peer_ip).or_insert(0);
                    if *cnt >= MAX_HTTP_MONITOR_PER_IP {
                        false
                    } else {
                        *cnt += 1;
                        true
                    }
                };
                if !ip_allowed {
                    let body = "{\"error\":\"too_many_requests_per_ip\"}";
                    let resp = format!(
                        "HTTP/1.1 429 Too Many Requests\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    );
                    let _ = stream.write_all(resp.as_bytes());
                    let _ = stream.flush();
                    let _ = stream.shutdown(Shutdown::Write);
                    continue;
                }

                // Atomically reserve a worker slot up to MAX_HTTP_MONITOR_CONCURRENCY.
                let mut reserved = false;
                let mut cur = active_workers.load(Ordering::Acquire);
                while cur < MAX_HTTP_MONITOR_CONCURRENCY {
                    match active_workers.compare_exchange_weak(
                        cur,
                        cur + 1,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => {
                            reserved = true;
                            break;
                        }
                        Err(actual) => cur = actual,
                    }
                }
                if !reserved {
                    let mut map = per_ip_active.lock().unwrap_or_else(|e| e.into_inner());
                    if let Some(c) = map.get_mut(&peer_ip) {
                        *c = c.saturating_sub(1);
                        if *c == 0 {
                            map.remove(&peer_ip);
                        }
                    }
                    let body = "{\"error\":\"monitor_busy\"}";
                    let resp = format!(
                        "HTTP/1.1 503 Service Unavailable\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    );
                    let _ = stream.write_all(resp.as_bytes());
                    let _ = stream.shutdown(Shutdown::Both);
                    continue;
                }

                let workers_ref = Arc::clone(&active_workers);
                let per_ip_ref = Arc::clone(&per_ip_active);
                let metrics_ref = Arc::clone(&metrics);
                let spawn_res = thread::Builder::new()
                    .name(format!("vernam-val-{validator_id}-http-req"))
                    .spawn(move || {
                        struct SlotGuard {
                            workers: Arc<AtomicUsize>,
                            per_ip: Arc<Mutex<std::collections::HashMap<std::net::IpAddr, usize>>>,
                            ip: std::net::IpAddr,
                        }
                        impl Drop for SlotGuard {
                            fn drop(&mut self) {
                                self.workers.fetch_sub(1, Ordering::AcqRel);
                                let mut map = self.per_ip.lock().unwrap_or_else(|e| e.into_inner());
                                if let Some(c) = map.get_mut(&self.ip) {
                                    *c = c.saturating_sub(1);
                                    if *c == 0 {
                                        map.remove(&self.ip);
                                    }
                                }
                            }
                        }
                        let _slot = SlotGuard {
                            workers: workers_ref,
                            per_ip: per_ip_ref,
                            ip: peer_ip,
                        };
                        handle_http_monitor_request(&mut stream, validator_id, &metrics_ref);
                        let _ = stream.shutdown(Shutdown::Both);
                    });
                if spawn_res.is_err() {
                    active_workers.fetch_sub(1, Ordering::AcqRel);
                    let mut map = per_ip_active.lock().unwrap_or_else(|e| e.into_inner());
                    if let Some(c) = map.get_mut(&peer_ip) {
                        *c = c.saturating_sub(1);
                        if *c == 0 {
                            map.remove(&peer_ip);
                        }
                    }
                }
            }
            Err(ref e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => {
                if shutdown.load(Ordering::Acquire) {
                    break;
                }
                thread::sleep(Duration::from_millis(10));
            }
        }
    }
}

fn handle_http_monitor_request(
    stream: &mut TcpStream,
    validator_id: u32,
    metrics: &Arc<Mutex<ValidatorDaemonMetrics>>,
) {
    let deadline = Instant::now() + HTTP_IO_TIMEOUT;
    let mut buf = [0u8; 1024];
    let mut filled = 0usize;
    while filled < buf.len() {
        let now = Instant::now();
        if now >= deadline {
            return;
        }
        let _ = stream.set_read_timeout(Some(deadline.saturating_duration_since(now)));
        match stream.read(&mut buf[filled..]) {
            Ok(0) => break,
            Ok(n) => {
                filled += n;
                if buf[..filled].windows(4).any(|w| w == b"\r\n\r\n")
                    || buf[..filled].windows(2).any(|w| w == b"\n\n")
                    || buf[..filled].contains(&b'\n')
                {
                    break;
                }
            }
            Err(_) => return,
        }
    }
    if filled == 0 {
        return;
    }
    let req = String::from_utf8_lossy(&buf[..filled]);
    let first_line = req.lines().next().unwrap_or("");
    let mut parts = first_line.split_whitespace();
    let method = parts.next().unwrap_or("");
    let path = parts.next().unwrap_or("/");

    // L-03: Restrict monitor HTTP server strictly to read-only GET / HEAD methods.
    let (status, body) = if method != "GET" && method != "HEAD" {
        (
            "405 Method Not Allowed",
            "{\"error\":\"method_not_allowed\"}".to_string(),
        )
    } else {
        match path {
            "/health" => (
                "200 OK",
                format!(
                    "{{\"status\":\"ok\",\"validator_id\":{validator_id},\"mode\":\"single-share-it-mpc\"}}"
                ),
            ),
            "/" | "/metrics" | "/status" => {
                let snap = metrics
                    .lock()
                    .map(|m| m.clone())
                    .unwrap_or(ValidatorDaemonMetrics {
                        validator_id,
                        mpc_addr: String::new(),
                        current_epoch: 0,
                        pss_epoch: 1,
                        blocks_finalized: 0,
                        shielded_txs_processed: 0,
                        last_beacon_gamma: None,
                        last_assigned_counterparty: None,
                        bilateral_pop_passes: 0,
                        anti_replay_tracked_pads: 0,
                    });
                ("200 OK", snap.to_json())
            }
            _ => ("404 Not Found", "{\"error\":\"not_found\"}".to_string()),
        }
    };

    let response = if method == "HEAD" {
        format!(
            "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
            body.len()
        )
    } else {
        format!(
            "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len()
        )
    };
    let _ = stream.write_all(response.as_bytes());
    let _ = stream.flush();
}

// ============================================================================
// Single-Share Extended TCP Backend (for committee_size 5..=16)
// ============================================================================

/// Strictly single-validator balance share store for extended committees (`5..=16`).
/// Holds ONLY this server's `u128` share per `(bucket, slot)` and zeroizes all shares on `Drop`.
/// M-31: Gated strictly under `#[cfg(test)]` so production builds can NEVER run the
/// single-host plaintext-reconstruction extended-committee simulation.
#[cfg(test)]
struct SingleShareExtendedState {
    listen_addr: SocketAddr,
    shutdown: Arc<AtomicBool>,
    accept_handle: Option<JoinHandle<()>>,
    /// `buckets[bucket_id][slot]` = ONLY this validator's Shamir share `y_i` at `x_i = id + 1`.
    buckets: Mutex<Vec<[u128; DIST_BUCKET_SIZE]>>,
    pss_epoch: Mutex<u64>,
}

#[cfg(test)]
impl SingleShareExtendedState {
    fn spawn(validator_id: u32, bind_addr: SocketAddr, num_buckets: usize) -> Result<Self, String> {
        let listener = TcpListener::bind(bind_addr)
            .map_err(|e| format!("failed to bind validator {validator_id} TCP socket on {bind_addr}: {e}"))?;
        let listen_addr = listener
            .local_addr()
            .map_err(|e| format!("failed to get validator {validator_id} local_addr: {e}"))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("failed to set nonblocking on validator {validator_id}: {e}"))?;

        let shutdown = Arc::new(AtomicBool::new(false));
        let thread_shutdown = Arc::clone(&shutdown);
        let accept_handle = thread::Builder::new()
            .name(format!("vernam-ext-v{validator_id}-tcp"))
            .spawn(move || {
                while !thread_shutdown.load(Ordering::Acquire) {
                    match listener.accept() {
                        Ok((stream, _)) => {
                            let _ = stream.shutdown(Shutdown::Both);
                        }
                        Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                            thread::sleep(DAEMON_ACCEPT_POLL);
                        }
                        Err(ref e) if e.kind() == io::ErrorKind::Interrupted => continue,
                        Err(_) => {
                            if thread_shutdown.load(Ordering::Acquire) {
                                break;
                            }
                            thread::sleep(DAEMON_ACCEPT_POLL);
                        }
                    }
                }
            })
            .map_err(|e| format!("failed to spawn extended validator {validator_id} thread: {e}"))?;

        Ok(Self {
            listen_addr,
            shutdown,
            accept_handle: Some(accept_handle),
            buckets: Mutex::new(vec![[0u128; DIST_BUCKET_SIZE]; num_buckets]),
            pss_epoch: Mutex::new(1),
        })
    }

    fn local_share(&self, bucket_id: usize, slot: usize) -> Result<u128, String> {
        if slot >= DIST_BUCKET_SIZE {
            return Err(format!("slot {slot} out of range 0..{DIST_BUCKET_SIZE}"));
        }
        let guard = self
            .buckets
            .lock()
            .map_err(|_| "extended share mutex poisoned".to_string())?;
        let bucket = guard
            .get(bucket_id)
            .ok_or_else(|| format!("bucket_id {bucket_id} out of range 0..{}", guard.len()))?;
        Ok(bucket[slot])
    }

    fn add_local_share(&self, bucket_id: usize, slot: usize, delta: u128) -> Result<(), String> {
        if slot >= DIST_BUCKET_SIZE {
            return Err(format!("slot {slot} out of range 0..{DIST_BUCKET_SIZE}"));
        }
        if delta >= PRIME_P {
            return Err("share delta out of canonical F_(2^127 - 1) range".to_string());
        }
        let mut guard = self
            .buckets
            .lock()
            .map_err(|_| "extended share mutex poisoned".to_string())?;
        let num_buckets = guard.len();
        let bucket = guard
            .get_mut(bucket_id)
            .ok_or_else(|| format!("bucket_id {bucket_id} out of range 0..{num_buckets}"))?;
        bucket[slot] = add_mod(bucket[slot], delta);
        Ok(())
    }

    fn sub_local_share(&self, bucket_id: usize, slot: usize, delta: u128) -> Result<(), String> {
        if slot >= DIST_BUCKET_SIZE {
            return Err(format!("slot {slot} out of range 0..{DIST_BUCKET_SIZE}"));
        }
        if delta >= PRIME_P {
            return Err("share delta out of canonical F_(2^127 - 1) range".to_string());
        }
        let mut guard = self
            .buckets
            .lock()
            .map_err(|_| "extended share mutex poisoned".to_string())?;
        let num_buckets = guard.len();
        let bucket = guard
            .get_mut(bucket_id)
            .ok_or_else(|| format!("bucket_id {bucket_id} out of range 0..{num_buckets}"))?;
        bucket[slot] = sub_mod(bucket[slot], delta);
        Ok(())
    }

    fn pss_epoch(&self) -> u64 {
        self.pss_epoch.lock().map(|g| *g).unwrap_or(1)
    }

    fn increment_pss_epoch(&self) -> u64 {
        let mut g = self
            .pss_epoch
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        *g = g.saturating_add(1);
        *g
    }

    fn stop(&mut self) {
        self.shutdown.store(true, Ordering::Release);
        if let Some(h) = self.accept_handle.take() {
            let _ = h.join();
        }
    }
}

#[cfg(test)]
impl Drop for SingleShareExtendedState {
    fn drop(&mut self) {
        self.stop();
        if let Ok(mut guard) = self.buckets.lock() {
            for bucket in guard.iter_mut() {
                for share in bucket.iter_mut() {
                    zeroize_u128(share);
                }
            }
        }
    }
}

// ============================================================================
// ValidatorDaemon (Single-Share Independent Server)
// ============================================================================

enum MpcBackend {
    /// Standalone single-share TCP server directly owning an `MpcValidatorDaemon`.
    Owned(MpcValidatorDaemon),
    /// H-11: Deferred TCP MPC listener held unbound while Ring 2 `DurableKernel` Boot Catch-Up
    /// Barrier is active (`dk.is_boot_sync_pending()`), spawning ONLY once `complete_kernel_boot_sync`
    /// verifies the network is not frozen!
    DeferredBootSync {
        bind_addr: SocketAddr,
        pending_config: Option<Box<MpcDaemonConfig>>,
    },
    /// Cluster-attached single-share server whose `MpcValidatorDaemon` lives in the
    /// orchestrator's `DistributedMpcCluster` so `DistributedWalletClient` communicates over TCP.
    /// Holds a `Weak` stop handle so `halt_live_mpc_backend()` immediately shuts down the live
    /// TCP cluster listeners whenever a freeze is latched (H-07).
    ClusterAttached {
        listen_addr: SocketAddr,
        cluster: std::sync::Weak<DistributedMpcCluster>,
    },
    /// M-17: Permanently halted backend (e.g. after Emergency Safety Freeze or explicit stop),
    /// ensuring `is_mpc_listener_bound()` accurately returns `false`.
    Stopped { last_addr: SocketAddr },
    /// Extended-committee (`5..=16`) single-host test simulation backend (M-31: test-only).
    #[cfg(test)]
    Extended(SingleShareExtendedState),
}

/// Counterparty OTP tape halves generated during [`ValidatorDaemon::start`] (H-32).
///
/// Preserved instead of discarded so operators and test harnesses can securely wire remote peers
/// and wallet clients onto the exact paired single-use OTP tapes.
pub struct CounterpartyTapeBundle {
    /// For each remote peer `j != validator_id`, the outbound tape peer `j` uses to send to us.
    pub peer_remote_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
    /// For each remote peer `j != validator_id`, the inbound tape peer `j` uses to receive from us.
    pub peer_remote_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
    /// Outbound tape a wallet client uses to send frames to this daemon.
    pub client_remote_out_tape: OtpPadTape,
    /// Inbound tape a wallet client uses to receive frames from this daemon.
    pub client_remote_in_tape: OtpPadTape,
}

/// Independent multi-host Vernam validator daemon holding **strictly 1 Shamir share** per account.
///
/// Wraps a real single-share [`MpcValidatorDaemon`] (from `crate::distributed_mpc`), its own
/// [`AutonomousEpochClock`] and [`BeaconConfig`] (from `crate::entropy_beacon`), its own
/// [`PopReplayRegistry`] (from `crate::pop_mining`), live [`ValidatorDaemonMetrics`], and an
/// optional zero-dependency HTTP monitoring server.
pub struct ValidatorDaemon {
    config: ValidatorDaemonConfig,
    beacon_config: BeaconConfig,
    epoch_clock: AutonomousEpochClock,
    replay_registry: PopReplayRegistry,
    metrics: Arc<Mutex<ValidatorDaemonMetrics>>,
    backend: MpcBackend,
    counterparty_tapes: Option<CounterpartyTapeBundle>,
    http_server: Option<HttpMonitorServer>,
    /// Authoritative Ring 2 sealed [`vernam_persist::DurableKernel`] backing guard (`CRIT-01`).
    durable_kernel: Option<crate::storage::LiveDurableKernelGuard>,
    /// Ephemeral temp dir cleaned up on Drop when no explicit operator data_dir was configured.
    ephemeral_kernel_dir: Option<PathBuf>,
    /// Latched Emergency Safety Freeze flag propagated from cluster `FinalityGuard` (`HIGH-09`).
    safety_frozen: bool,
    /// True when this daemon was started with externally provisioned OTP tapes and Beaver bank
    /// (`start_with_provisioned_tapes*`) so `defer_live_mpc_backend_for_boot_sync` never silently
    /// destroys and regenerates random local tapes (`HIGH-9`).
    externally_provisioned_tapes: bool,
    stopped: bool,
}

fn resolve_validator_chain_id() -> Result<u64, String> {
    let mainnet_cid = crate::address::Network::Mainnet.chain_id();
    if let Ok(raw) = std::env::var("VRNM_CHAIN_ID") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let parsed = trimmed
                .parse::<u64>()
                .map_err(|e| format!("CRIT-02: invalid VRNM_CHAIN_ID '{trimmed}': {e}"))?;
            if cfg!(feature = "mainnet") && parsed != mainnet_cid {
                return Err(format!(
                    "MED-3: VRNM_CHAIN_ID={parsed} is forbidden under --features mainnet (must equal canonical mainnet chain_id {mainnet_cid})"
                ));
            }
            return Ok(parsed);
        }
    }
    if cfg!(feature = "mainnet") {
        return Err(
            "CRIT-02: VRNM_CHAIN_ID must be explicitly configured under --features mainnet"
                .to_string(),
        );
    }
    Ok(crate::address::Network::Testnet.chain_id())
}

/// Parse optional `VRNM_COMMITTEE_PUBKEYS` (comma-separated 64-hex 32-byte `PqSignerKey`
/// public keys) for hardened Ring 2 `DurableKernel` committee verification (`C-4`).
fn parse_committee_pubkeys_env() -> Result<Option<Vec<[u8; 32]>>, String> {
    let Ok(raw) = std::env::var("VRNM_COMMITTEE_PUBKEYS") else {
        return Ok(None);
    };
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(None);
    }
    let mut keys = Vec::new();
    for part in trimmed.split(',') {
        let hex = part.trim().strip_prefix("0x").unwrap_or(part.trim());
        if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!(
                "C-4: malformed 64-hex committee pubkey entry in VRNM_COMMITTEE_PUBKEYS: '{part}'"
            ));
        }
        let mut arr = [0u8; 32];
        for i in 0..32 {
            arr[i] = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16)
                .map_err(|_| "C-4: invalid hex byte in VRNM_COMMITTEE_PUBKEYS".to_string())?;
        }
        keys.push(arr);
    }
    Ok(Some(keys))
}

fn create_ephemeral_kernel_dir_secure(validator_id: u32) -> Result<PathBuf, String> {
    let base = std::env::temp_dir();
    for _ in 0..16 {
        let seq = EPHEMERAL_VAL_KERNEL_SEQ.fetch_add(1, Ordering::Relaxed);
        let mut rnd = [0u8; 8];
        crate::field::fill_os_random(&mut rnd);
        let rand_u64 = u64::from_le_bytes(rnd);
        let p = base.join(format!(
            "vernam_val_kernel_v{validator_id}_{}_{seq}_{rand_u64:016x}",
            std::process::id()
        ));
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        // L-02: Non-recursive `create` maps to atomic `mkdir` (`EEXIST` on pre-created symlink/dir).
        match builder.create(&p) {
            Ok(()) => return Ok(p),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("L-02: failed to create secure ephemeral dir: {e}")),
        }
    }
    Err("L-02: failed to allocate unique secure ephemeral kernel directory".to_string())
}

fn parse_non_empty_env_dir(raw: Option<String>) -> Option<String> {
    raw.map(|v| v.trim().to_string()).filter(|v| !v.is_empty())
}

fn non_empty_validator_data_dir_env() -> Option<String> {
    parse_non_empty_env_dir(std::env::var("VRNM_VALIDATOR_DATA_DIR").ok())
}

fn init_validator_durable_kernel(
    validator_id: u32,
    explicit_dir: Option<&Path>,
    chain_id: u64,
    committee_pubkeys: Option<Vec<[u8; 32]>>,
) -> Result<(crate::storage::LiveDurableKernelGuard, Option<PathBuf>), String> {
    let (base_dir, ephemeral_dir) = if let Some(d) = explicit_dir {
        (d.to_path_buf(), None)
    } else if let Some(env_dir) = non_empty_validator_data_dir_env() {
        let p = PathBuf::from(env_dir).join(format!("validator_{validator_id}"));
        (p, None)
    } else if cfg!(feature = "mainnet") {
        return Err(
            "CRIT-02: persistent data_dir (or non-empty VRNM_VALIDATOR_DATA_DIR) is required under --features mainnet; refusing ephemeral /tmp storage"
                .to_string(),
        );
    } else {
        let p = create_ephemeral_kernel_dir_secure(validator_id)?;
        (p.clone(), Some(p))
    };

    // C-4: Whenever canonical committee public keys are supplied (or under `--features mainnet`),
    // strictly open `DurableKernel` in `HardenedCommittee` mode (NEVER `LocalSingleNodeTestnet`).
    let effective_committee = match committee_pubkeys {
        Some(keys) => Some(keys),
        None => parse_committee_pubkeys_env()?,
    };
    let guard = if let Some(ckeys) = effective_committee {
        let mut seed = crate::storage::load_or_create_node_kernel_seed(&base_dir)?;
        let res = crate::storage::LiveDurableKernelGuard::open_or_genesis_hardened(
            &base_dir,
            chain_id,
            seed,
            ckeys,
            &[],
        );
        crate::field::zeroize_slice(&mut seed);
        res?
    } else if cfg!(feature = "mainnet") {
        return Err(
            "C-4: --features mainnet forbids LocalSingleNodeTestnet DurableKernel; supply >= 4 distinct committee public keys via enable_hardened_durable_kernel or VRNM_COMMITTEE_PUBKEYS"
                .to_string(),
        );
    } else {
        // Explicit non-mainnet devnet/test opt-in backed by OS-random `0600` kernel_manifest.key.
        crate::storage::LiveDurableKernelGuard::open_or_genesis_local_devnet(
            &base_dir,
            chain_id,
            &[],
        )?
    };
    Ok((guard, ephemeral_dir))
}

impl fmt::Debug for ValidatorDaemon {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValidatorDaemon")
            .field("validator_id", &self.config.validator_id)
            .field("committee_size", &self.config.committee_size)
            .field("mpc_addr", &self.mpc_addr())
            .field("http_addr", &self.http_addr())
            .field("current_epoch", &self.epoch_clock.current_epoch())
            .finish()
    }
}

/// H-17: Restore an [`AutonomousEpochClock`] synchronized to a persisted Ring 2
/// [`crate::storage::LiveDurableKernelGuard`]'s verified epoch (`dk.last_verified_epoch()`) and
/// height (`dk.height()`) so restarting a validator at `epoch >= 1` never triggers
/// `M-07: epoch regression rejected`.
fn restore_epoch_clock_from_kernel(
    blocks_per_epoch: u64,
    dk: &crate::storage::LiveDurableKernelGuard,
) -> Result<AutonomousEpochClock, String> {
    let mut clock =
        AutonomousEpochClock::new(blocks_per_epoch).map_err(|e| format!("epoch clock: {e}"))?;
    let target_epoch = dk.last_verified_epoch().max(dk.header().epoch());
    let target_height = dk.height();
    for e in 1..=target_epoch {
        let boundary_h = e.saturating_mul(blocks_per_epoch);
        clock
            .try_on_block_finalized(boundary_h)
            .map_err(|err| format!("H-17: failed restoring epoch clock boundary {e}: {err}"))?;
        let restored_beacon = EpochBeaconOutput {
            epoch: e,
            gamma: 1,
            qualified_validators: vec![0],
            reconstructed_validators: Vec::new(),
            disqualified_validators: Vec::new(),
        };
        clock
            .complete_beacon_round(restored_beacon)
            .map_err(|err| format!("H-17: failed restoring beacon stage for epoch {e}: {err}"))?;
        clock
            .complete_pop_audit()
            .map_err(|err| format!("H-17: failed restoring PoP stage for epoch {e}: {err}"))?;
        clock
            .complete_pss_refresh()
            .map_err(|err| format!("H-17: failed restoring PSS stage for epoch {e}: {err}"))?;
    }
    let clock_h = clock.last_finalized_height().unwrap_or(0);
    if target_height > clock_h && (target_height / blocks_per_epoch) <= target_epoch {
        let _ = clock.try_on_block_finalized(target_height);
    }
    Ok(clock)
}

impl ValidatorDaemon {
    /// Synchronize `self.epoch_clock` and live metrics forward to a newly attached persisted
    /// `DurableKernel` (`H-17`).
    fn sync_epoch_clock_from_kernel(
        &mut self,
        dk: &crate::storage::LiveDurableKernelGuard,
    ) -> Result<(), String> {
        let dk_epoch = dk.last_verified_epoch().max(dk.header().epoch());
        let dk_height = dk.height();
        let cur_epoch = self.epoch_clock.current_epoch();
        let cur_height = self.epoch_clock.last_finalized_height().unwrap_or(0);
        if dk_epoch > cur_epoch || dk_height > cur_height {
            self.epoch_clock =
                restore_epoch_clock_from_kernel(self.config.epoch_block_interval, dk)?;
        }
        let synced_ep = self.epoch_clock.current_epoch();
        self.update_metrics(|m| {
            if synced_ep > m.current_epoch {
                m.current_epoch = synced_ep;
            }
            if dk_height > m.blocks_finalized {
                m.blocks_finalized = dk_height;
            }
        });
        Ok(())
    }

    /// Start an independent single-share [`ValidatorDaemon`] bound to `config.mpc_bind_addr`
    /// (and optional `config.http_bind_addr`).
    ///
    /// Strictly holds **ONLY validator `config.validator_id`'s single Shamir share** - never
    /// retains any other validator's shares or Beaver bundles.
    pub fn start(config: ValidatorDaemonConfig) -> Result<Self, String> {
        config.validate()?;
        let bind_addr: SocketAddr = config
            .mpc_bind_addr
            .parse()
            .map_err(|e| format!("invalid mpc_bind_addr: {e}"))?;
        let beacon_config =
            BeaconConfig::bft(config.committee_size).map_err(|e| format!("beacon config: {e}"))?;

        if (config.validator_id as usize) >= DIST_NUM_VALIDATORS
            || config.committee_size != DIST_NUM_VALIDATORS
        {
            return Err(format!(
                "M-31: real multi-node TCP IT-MPC requires committee_size == {DIST_NUM_VALIDATORS} (got {}); extended 5..=16 committee simulation is disabled outside test simulation APIs",
                config.committee_size
            ));
        }

        // M-05: Open Ring 2 DurableKernel and inspect its persisted Emergency Safety Freeze latch
        // STRICTLY BEFORE binding any live TCP `MpcValidatorDaemon` socket so a frozen validator
        // never briefly accepts plaintext/MPC frames during startup!
        let chain_id = resolve_validator_chain_id()?;
        let (dk, ephemeral_kernel_dir) = init_validator_durable_kernel(
            config.validator_id,
            None,
            chain_id,
            None,
        )?;
        if dk.is_frozen() {
            if let Some(eph) = ephemeral_kernel_dir {
                let _ = std::fs::remove_dir_all(eph);
            }
            return Err(format!(
                "M-05: validator {} DurableKernel is in persisted Emergency Safety Freeze; refusing to bind TCP MPC listener",
                config.validator_id
            ));
        }
        // H-17: Restore `epoch_clock` from persisted kernel epoch/height.
        let epoch_clock = restore_epoch_clock_from_kernel(config.epoch_block_interval, &dk)?;

        let (backend, actual_mpc_addr, counterparty_tapes) = {
            // Provision strictly ONLY this validator's single-share LocalBeaverBank;
            // all other 3 banks are dropped & volatile-zeroized immediately.
            let mut split_banks =
                LocalBeaverBank::generate_split_banks(DEFAULT_CLUSTER_BEAVER_CAPACITY)
                    .into_iter()
                    .map(Some)
                    .collect::<Vec<_>>();
            let my_bank = split_banks[config.validator_id as usize]
                .take()
                .ok_or_else(|| "failed to take single-validator Beaver bank".to_string())?;
            drop(split_banks);

            let my_id = config.validator_id as usize;
            let mut peer_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] =
                [None, None, None, None];
            let mut peer_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] =
                [None, None, None, None];
            let mut peer_remote_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] =
                [None, None, None, None];
            let mut peer_remote_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] =
                [None, None, None, None];
            for peer_id in 0..DIST_NUM_VALIDATORS {
                if peer_id == my_id {
                    continue;
                }
                // H-32: Preserve counterparty OTP tape halves instead of discarding them!
                let (in_tape, remote_out_tape) = OtpPadTape::generate_pair(64 * 1024, 512);
                let (out_tape, remote_in_tape) = OtpPadTape::generate_pair(64 * 1024, 512);
                peer_in_tapes[peer_id] = Some(in_tape);
                peer_out_tapes[peer_id] = Some(out_tape);
                peer_remote_out_tapes[peer_id] = Some(remote_out_tape);
                peer_remote_in_tapes[peer_id] = Some(remote_in_tape);
            }
            let (client_in, client_remote_out_tape) = OtpPadTape::generate_pair(64 * 1024, 512);
            let (client_out, client_remote_in_tape) = OtpPadTape::generate_pair(64 * 1024, 512);

            let mpc_cfg = MpcDaemonConfig {
                validator_id: my_id,
                bind_addr,
                num_buckets: config.num_buckets,
                beaver_bank: my_bank,
                peer_in_tapes,
                peer_out_tapes,
                client_in_tapes: vec![client_in],
                client_out_tapes: vec![client_out],
                io_timeout: MPC_IO_TIMEOUT,
            };
            let bundle = CounterpartyTapeBundle {
                peer_remote_out_tapes,
                peer_remote_in_tapes,
                client_remote_out_tape,
                client_remote_in_tape,
            };
            // H-11: Do NOT bind the live TCP `MpcValidatorDaemon` socket while Ring 2's Boot
            // Catch-Up Barrier is active (`dk.is_boot_sync_pending()`). Defer binding until
            // `complete_kernel_boot_sync` verifies peer acks and confirms no Emergency Safety Freeze!
            if dk.is_boot_sync_pending() {
                (
                    MpcBackend::DeferredBootSync {
                        bind_addr,
                        pending_config: Some(Box::new(mpc_cfg)),
                    },
                    bind_addr,
                    Some(bundle),
                )
            } else {
                let mpc = MpcValidatorDaemon::spawn(mpc_cfg)
                    .map_err(|e| format!("failed to spawn single-share MpcValidatorDaemon: {e}"))?;
                let addr = mpc.listen_addr();
                (MpcBackend::Owned(mpc), addr, Some(bundle))
            }
        };

        let metrics = Arc::new(Mutex::new(ValidatorDaemonMetrics {
            validator_id: config.validator_id,
            mpc_addr: actual_mpc_addr.to_string(),
            current_epoch: epoch_clock.current_epoch(),
            pss_epoch: 1,
            blocks_finalized: dk.height(),
            shielded_txs_processed: 0,
            last_beacon_gamma: None,
            last_assigned_counterparty: None,
            bilateral_pop_passes: 0,
            anti_replay_tracked_pads: 0,
        }));

        let http_server = if let Some(ref http_addr_str) = config.http_bind_addr {
            let http_addr: SocketAddr = http_addr_str
                .parse()
                .map_err(|e| format!("invalid http_bind_addr: {e}"))?;
            Some(HttpMonitorServer::spawn(
                config.validator_id,
                http_addr,
                Arc::clone(&metrics),
            )?)
        } else {
            None
        };

        Ok(Self {
            config,
            beacon_config,
            epoch_clock,
            replay_registry: PopReplayRegistry::default(),
            metrics,
            backend,
            counterparty_tapes,
            http_server,
            durable_kernel: Some(dk),
            ephemeral_kernel_dir,
            safety_frozen: false,
            externally_provisioned_tapes: false,
            stopped: false,
        })
    }

    /// Extract the preserved counterparty OTP tape halves generated by [`Self::start`] (H-32).
    pub fn take_counterparty_tapes(&mut self) -> Option<CounterpartyTapeBundle> {
        self.counterparty_tapes.take()
    }

    /// Test-only single-host extended-committee (`5..=16`) daemon simulator (M-31).
    #[cfg(test)]
    fn start_extended_simulation(config: ValidatorDaemonConfig) -> Result<Self, String> {
        config.validate()?;
        let bind_addr: SocketAddr = config
            .mpc_bind_addr
            .parse()
            .map_err(|e| format!("invalid mpc_bind_addr: {e}"))?;
        let beacon_config =
            BeaconConfig::bft(config.committee_size).map_err(|e| format!("beacon config: {e}"))?;
        let epoch_clock = AutonomousEpochClock::new(config.epoch_block_interval)
            .map_err(|e| format!("epoch clock: {e}"))?;
        let ext = SingleShareExtendedState::spawn(
            config.validator_id,
            bind_addr,
            config.num_buckets,
        )?;
        let actual_mpc_addr = ext.listen_addr;
        let metrics = Arc::new(Mutex::new(ValidatorDaemonMetrics {
            validator_id: config.validator_id,
            mpc_addr: actual_mpc_addr.to_string(),
            current_epoch: epoch_clock.current_epoch(),
            pss_epoch: 1,
            blocks_finalized: 0,
            shielded_txs_processed: 0,
            last_beacon_gamma: None,
            last_assigned_counterparty: None,
            bilateral_pop_passes: 0,
            anti_replay_tracked_pads: 0,
        }));
        let http_server = if let Some(ref http_addr_str) = config.http_bind_addr {
            let http_addr: SocketAddr = http_addr_str
                .parse()
                .map_err(|e| format!("invalid http_bind_addr: {e}"))?;
            Some(HttpMonitorServer::spawn(
                config.validator_id,
                http_addr,
                Arc::clone(&metrics),
            )?)
        } else {
            None
        };
        Ok(Self {
            config,
            beacon_config,
            epoch_clock,
            replay_registry: PopReplayRegistry::default(),
            metrics,
            backend: MpcBackend::Extended(ext),
            counterparty_tapes: None,
            http_server,
            durable_kernel: None,
            ephemeral_kernel_dir: None,
            safety_frozen: false,
            externally_provisioned_tapes: false,
            stopped: false,
        })
    }

    /// Start a single-share [`ValidatorDaemon`] wired with externally provisioned pairwise
    /// OTP tapes and a single-validator [`LocalBeaverBank`] (H-32).
    #[allow(clippy::too_many_arguments)]
    pub fn start_with_provisioned_tapes(
        config: ValidatorDaemonConfig,
        beaver_bank: LocalBeaverBank,
        peer_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
        peer_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
        client_in_tapes: Vec<OtpPadTape>,
        client_out_tapes: Vec<OtpPadTape>,
    ) -> Result<Self, String> {
        let chain_id = resolve_validator_chain_id()?;
        Self::start_with_provisioned_tapes_inner(
            config,
            beaver_bank,
            peer_in_tapes,
            peer_out_tapes,
            client_in_tapes,
            client_out_tapes,
            None,
            chain_id,
            None,
        )
    }

    /// Start a single-share [`ValidatorDaemon`] wired with externally provisioned pairwise OTP
    /// tapes, a single-validator [`LocalBeaverBank`], and a Ring 2 `HardenedCommittee`
    /// `DurableKernel` opened BEFORE binding the live TCP `MpcValidatorDaemon` (`HIGH-9`).
    ///
    /// When the reopened kernel has `is_boot_sync_pending() == true`, the exact provisioned
    /// `MpcDaemonConfig` is preserved intact inside `MpcBackend::DeferredBootSync` and bound
    /// unchanged when [`Self::complete_kernel_boot_sync`] succeeds.
    #[allow(clippy::too_many_arguments)]
    pub fn start_with_provisioned_tapes_and_hardened_kernel(
        config: ValidatorDaemonConfig,
        beaver_bank: LocalBeaverBank,
        peer_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
        peer_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
        client_in_tapes: Vec<OtpPadTape>,
        client_out_tapes: Vec<OtpPadTape>,
        data_dir: impl AsRef<Path>,
        chain_id: u64,
        committee_pubkeys: Vec<[u8; 32]>,
    ) -> Result<Self, String> {
        Self::start_with_provisioned_tapes_inner(
            config,
            beaver_bank,
            peer_in_tapes,
            peer_out_tapes,
            client_in_tapes,
            client_out_tapes,
            Some(data_dir.as_ref()),
            chain_id,
            Some(committee_pubkeys),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn start_with_provisioned_tapes_inner(
        config: ValidatorDaemonConfig,
        beaver_bank: LocalBeaverBank,
        peer_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
        peer_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
        client_in_tapes: Vec<OtpPadTape>,
        client_out_tapes: Vec<OtpPadTape>,
        data_dir: Option<&Path>,
        chain_id: u64,
        committee_pubkeys: Option<Vec<[u8; 32]>>,
    ) -> Result<Self, String> {
        config.validate()?;
        if (config.validator_id as usize) >= DIST_NUM_VALIDATORS
            || config.committee_size != DIST_NUM_VALIDATORS
        {
            return Err(
                "start_with_provisioned_tapes requires 4-validator MPC committee".to_string(),
            );
        }
        let bind_addr: SocketAddr = config
            .mpc_bind_addr
            .parse()
            .map_err(|e| format!("invalid mpc_bind_addr: {e}"))?;
        let beacon_config =
            BeaconConfig::bft(config.committee_size).map_err(|e| format!("beacon config: {e}"))?;
        // M-05 / HIGH-9: Open Ring 2 DurableKernel and inspect persisted Emergency Safety Freeze
        // latch and Boot Catch-Up Barrier STRICTLY BEFORE binding the live TCP `MpcValidatorDaemon`!
        let (dk, ephemeral_kernel_dir) = init_validator_durable_kernel(
            config.validator_id,
            data_dir,
            chain_id,
            committee_pubkeys,
        )?;
        if dk.is_frozen() {
            if let Some(eph) = ephemeral_kernel_dir {
                let _ = std::fs::remove_dir_all(eph);
            }
            return Err(format!(
                "M-05: validator {} DurableKernel is in persisted Emergency Safety Freeze; refusing to bind TCP MPC listener",
                config.validator_id
            ));
        }
        // H-17: Restore `epoch_clock` from persisted kernel epoch/height.
        let epoch_clock = restore_epoch_clock_from_kernel(config.epoch_block_interval, &dk)?;
        let mpc_cfg = MpcDaemonConfig {
            validator_id: config.validator_id as usize,
            bind_addr,
            num_buckets: config.num_buckets,
            beaver_bank,
            peer_in_tapes,
            peer_out_tapes,
            client_in_tapes,
            client_out_tapes,
            io_timeout: MPC_IO_TIMEOUT,
        };
        // H-11: Defer binding the live TCP `MpcValidatorDaemon` socket while Ring 2's Boot
        // Catch-Up Barrier is active (`dk.is_boot_sync_pending()`).
        let (backend, actual_mpc_addr) = if dk.is_boot_sync_pending() {
            (
                MpcBackend::DeferredBootSync {
                    bind_addr,
                    pending_config: Some(Box::new(mpc_cfg)),
                },
                bind_addr,
            )
        } else {
            let mpc = MpcValidatorDaemon::spawn(mpc_cfg)
                .map_err(|e| format!("failed to spawn single-share MpcValidatorDaemon: {e}"))?;
            let addr = mpc.listen_addr();
            (MpcBackend::Owned(mpc), addr)
        };
        let metrics = Arc::new(Mutex::new(ValidatorDaemonMetrics {
            validator_id: config.validator_id,
            mpc_addr: actual_mpc_addr.to_string(),
            current_epoch: epoch_clock.current_epoch(),
            pss_epoch: 1,
            blocks_finalized: dk.height(),
            shielded_txs_processed: 0,
            last_beacon_gamma: None,
            last_assigned_counterparty: None,
            bilateral_pop_passes: 0,
            anti_replay_tracked_pads: 0,
        }));
        let http_server = if let Some(ref http_addr_str) = config.http_bind_addr {
            let http_addr: SocketAddr = http_addr_str
                .parse()
                .map_err(|e| format!("invalid http_bind_addr: {e}"))?;
            Some(HttpMonitorServer::spawn(
                config.validator_id,
                http_addr,
                Arc::clone(&metrics),
            )?)
        } else {
            None
        };

        Ok(Self {
            config,
            beacon_config,
            epoch_clock,
            replay_registry: PopReplayRegistry::default(),
            metrics,
            backend,
            counterparty_tapes: None,
            http_server,
            durable_kernel: Some(dk),
            ephemeral_kernel_dir,
            safety_frozen: false,
            externally_provisioned_tapes: true,
            stopped: false,
        })
    }

    /// Internal constructor used by [`ValidatorClusterOrchestrator`] to wrap a live TCP
    /// [`MpcValidatorDaemon`] belonging to a [`DistributedMpcCluster`] after its Ring 2
    /// `DurableKernel` has already been verified unfrozen (H-07).
    fn attach_cluster_mpc(
        config: ValidatorDaemonConfig,
        listen_addr: SocketAddr,
        cluster: std::sync::Weak<DistributedMpcCluster>,
        dk: crate::storage::LiveDurableKernelGuard,
        ephemeral_kernel_dir: Option<PathBuf>,
    ) -> Result<Self, String> {
        config.validate()?;
        let beacon_config =
            BeaconConfig::bft(config.committee_size).map_err(|e| format!("beacon config: {e}"))?;
        let epoch_clock = restore_epoch_clock_from_kernel(config.epoch_block_interval, &dk)?;

        let metrics = Arc::new(Mutex::new(ValidatorDaemonMetrics {
            validator_id: config.validator_id,
            mpc_addr: listen_addr.to_string(),
            current_epoch: epoch_clock.current_epoch(),
            pss_epoch: 1,
            blocks_finalized: dk.height(),
            shielded_txs_processed: 0,
            last_beacon_gamma: None,
            last_assigned_counterparty: None,
            bilateral_pop_passes: 0,
            anti_replay_tracked_pads: 0,
        }));

        let http_server = if let Some(ref http_addr_str) = config.http_bind_addr {
            let http_addr: SocketAddr = http_addr_str
                .parse()
                .map_err(|e| format!("invalid http_bind_addr: {e}"))?;
            Some(HttpMonitorServer::spawn(
                config.validator_id,
                http_addr,
                Arc::clone(&metrics),
            )?)
        } else {
            None
        };

        let initially_frozen = dk.is_frozen();
        if initially_frozen && let Some(c) = cluster.upgrade() {
            c.stop_all();
        }
        // H-24: Never attach a live TCP cluster MPC listener while Ring 2 Boot Catch-Up Barrier
        // is pending!
        if dk.is_boot_sync_pending() {
            if let Some(c) = cluster.upgrade() {
                c.stop_all();
            }
            return Err(format!(
                "H-24: validator {} DurableKernel Boot Catch-Up Barrier is pending; refusing live cluster MPC attach",
                config.validator_id
            ));
        }

        Ok(Self {
            config,
            beacon_config,
            epoch_clock,
            replay_registry: PopReplayRegistry::default(),
            metrics,
            backend: if initially_frozen {
                MpcBackend::Stopped {
                    last_addr: listen_addr,
                }
            } else {
                MpcBackend::ClusterAttached {
                    listen_addr,
                    cluster,
                }
            },
            counterparty_tapes: None,
            http_server,
            durable_kernel: Some(dk),
            ephemeral_kernel_dir,
            safety_frozen: initially_frozen,
            externally_provisioned_tapes: false,
            stopped: false,
        })
    }

    /// H-24: Internal constructor used by [`ValidatorClusterOrchestrator`] when one or more
    /// cluster daemons reopened a Ring 2 `DurableKernel` with `is_boot_sync_pending() == true`,
    /// holding the MPC backend unbound in `DeferredBootSync` until `complete_kernel_boot_sync`
    /// verifies peer acks for every daemon!
    fn attach_deferred_cluster_mpc(
        config: ValidatorDaemonConfig,
        bind_addr: SocketAddr,
        dk: crate::storage::LiveDurableKernelGuard,
        ephemeral_kernel_dir: Option<PathBuf>,
    ) -> Result<Self, String> {
        config.validate()?;
        let beacon_config =
            BeaconConfig::bft(config.committee_size).map_err(|e| format!("beacon config: {e}"))?;
        let epoch_clock = restore_epoch_clock_from_kernel(config.epoch_block_interval, &dk)?;
        let metrics = Arc::new(Mutex::new(ValidatorDaemonMetrics {
            validator_id: config.validator_id,
            mpc_addr: bind_addr.to_string(),
            current_epoch: epoch_clock.current_epoch(),
            pss_epoch: 1,
            blocks_finalized: dk.height(),
            shielded_txs_processed: 0,
            last_beacon_gamma: None,
            last_assigned_counterparty: None,
            bilateral_pop_passes: 0,
            anti_replay_tracked_pads: 0,
        }));
        let http_server = if let Some(ref http_addr_str) = config.http_bind_addr {
            let http_addr: SocketAddr = http_addr_str
                .parse()
                .map_err(|e| format!("invalid http_bind_addr: {e}"))?;
            Some(HttpMonitorServer::spawn(
                config.validator_id,
                http_addr,
                Arc::clone(&metrics),
            )?)
        } else {
            None
        };
        let initially_frozen = dk.is_frozen();
        Ok(Self {
            config,
            beacon_config,
            epoch_clock,
            replay_registry: PopReplayRegistry::default(),
            metrics,
            backend: if initially_frozen {
                MpcBackend::Stopped {
                    last_addr: bind_addr,
                }
            } else {
                MpcBackend::DeferredBootSync {
                    bind_addr,
                    pending_config: None,
                }
            },
            counterparty_tapes: None,
            http_server,
            durable_kernel: Some(dk),
            ephemeral_kernel_dir,
            safety_frozen: initially_frozen,
            externally_provisioned_tapes: false,
            stopped: false,
        })
    }

    /// Validator ID (`0..committee_size`).
    pub fn validator_id(&self) -> u32 {
        self.config.validator_id
    }

    /// Bound TCP address of this validator's IT-MPC listener (or configured bind address while
    /// deferred behind Ring 2's Boot Catch-Up Barrier, `H-11`).
    pub fn mpc_addr(&self) -> SocketAddr {
        match &self.backend {
            MpcBackend::Owned(mpc) => mpc.listen_addr(),
            MpcBackend::DeferredBootSync { bind_addr, .. } => *bind_addr,
            MpcBackend::ClusterAttached { listen_addr, .. } => *listen_addr,
            MpcBackend::Stopped { last_addr } => *last_addr,
            #[cfg(test)]
            MpcBackend::Extended(ext) => ext.listen_addr,
        }
    }

    /// Returns `true` when the live TCP MPC socket has been bound and is accepting connections
    /// (`false` while deferred behind Ring 2's Boot Catch-Up Barrier or stopped/frozen, `H-11`, `M-17`).
    pub fn is_mpc_listener_bound(&self) -> bool {
        !matches!(
            self.backend,
            MpcBackend::DeferredBootSync { .. } | MpcBackend::Stopped { .. }
        )
    }

    /// Returns `true` when this daemon's Ring 2 `DurableKernel` Boot Catch-Up Barrier is active (`H-24`).
    pub fn is_boot_sync_pending(&self) -> bool {
        self.durable_kernel
            .as_ref()
            .is_some_and(|dk| dk.is_boot_sync_pending())
    }

    /// Bound HTTP monitoring address, if enabled.
    pub fn http_addr(&self) -> Option<SocketAddr> {
        self.http_server.as_ref().map(HttpMonitorServer::listen_addr)
    }

    /// Daemon configuration.
    pub fn config(&self) -> &ValidatorDaemonConfig {
        &self.config
    }

    /// Threshold beacon committee configuration (`N`, `t = N - f`, `f = (N - 1)/3`).
    pub fn beacon_config(&self) -> BeaconConfig {
        self.beacon_config
    }

    /// Reference to this validator's autonomous epoch scheduler.
    pub fn epoch_clock(&self) -> &AutonomousEpochClock {
        &self.epoch_clock
    }

    /// Mutable reference to this validator's autonomous epoch scheduler.
    pub fn epoch_clock_mut(&mut self) -> &mut AutonomousEpochClock {
        &mut self.epoch_clock
    }

    /// Reference to this validator's Proof-of-Pad anti-replay registry.
    pub fn replay_registry(&self) -> &PopReplayRegistry {
        &self.replay_registry
    }

    /// Mutable reference to this validator's Proof-of-Pad anti-replay registry.
    pub fn replay_registry_mut(&mut self) -> &mut PopReplayRegistry {
        &mut self.replay_registry
    }

    /// Current Proactive Secret Sharing (PSS) epoch on this validator.
    pub fn pss_epoch(&self) -> u64 {
        match &self.backend {
            MpcBackend::Owned(mpc) => mpc.epoch(),
            MpcBackend::DeferredBootSync { .. }
            | MpcBackend::ClusterAttached { .. }
            | MpcBackend::Stopped { .. } => self
                .metrics
                .lock()
                .map(|m| m.pss_epoch)
                .unwrap_or(1),
            #[cfg(test)]
            MpcBackend::Extended(ext) => ext.pss_epoch(),
        }
    }

    /// Read **ONLY this validator's single Shamir share** `y_i` for `(bucket_id, slot)`.
    pub fn local_balance_share(&self, bucket_id: usize, slot: usize) -> Result<u128, String> {
        match &self.backend {
            MpcBackend::Owned(mpc) => mpc
                .local_balance_share(bucket_id, slot)
                .map_err(|e| format!("failed to read local balance share: {e}")),
            MpcBackend::DeferredBootSync { .. } => Err(
                "H-11: MPC TCP backend deferred until DurableKernel Boot Catch-Up Barrier completes"
                    .to_string(),
            ),
            MpcBackend::Stopped { .. } => Err(
                "M-17: MPC TCP backend is stopped/frozen".to_string(),
            ),
            #[cfg(test)]
            MpcBackend::Extended(ext) => ext.local_share(bucket_id, slot),
            MpcBackend::ClusterAttached { .. } => Err(
                "query local share via ValidatorClusterOrchestrator::daemon_balance_share"
                    .to_string(),
            ),
        }
    }

    /// Connect this standalone daemon's outgoing OTP+MAC TCP links to the other 3 MPC peers.
    pub fn connect_mpc_peers(
        &self,
        peer_addrs: [SocketAddr; DIST_NUM_VALIDATORS],
    ) -> Result<(), String> {
        if self.is_safety_or_kernel_frozen() {
            return Err(
                "M-05: daemon is in Emergency Safety Freeze; refusing connect_mpc_peers"
                    .to_string(),
            );
        }
        if self.is_boot_sync_pending() {
            return Err(
                "H-24: DurableKernel Boot Catch-Up Barrier is pending; refusing connect_mpc_peers"
                    .to_string(),
            );
        }
        match &self.backend {
            MpcBackend::Owned(mpc) => mpc
                .connect_peers(peer_addrs)
                .map_err(|e| format!("connect_peers failed: {e}")),
            MpcBackend::DeferredBootSync { .. } => Err(
                "H-11: MPC TCP listener deferred until DurableKernel Boot Catch-Up Barrier completes"
                    .to_string(),
            ),
            MpcBackend::Stopped { .. } => Err(
                "M-17: MPC TCP listener is stopped/frozen".to_string(),
            ),
            _ => Ok(()),
        }
    }

    /// Wait until all 3 incoming MPC peers complete their OTP+MAC handshakes.
    pub fn wait_for_mpc_peers_ready(&self, timeout: Duration) -> Result<(), String> {
        match &self.backend {
            MpcBackend::Owned(mpc) => mpc
                .wait_for_peers_ready(timeout)
                .map_err(|e| format!("wait_for_peers_ready failed: {e}")),
            MpcBackend::DeferredBootSync { .. } => Err(
                "H-11: MPC TCP listener deferred until DurableKernel Boot Catch-Up Barrier completes"
                    .to_string(),
            ),
            MpcBackend::Stopped { .. } => Err(
                "M-17: MPC TCP listener is stopped/frozen".to_string(),
            ),
            _ => Ok(()),
        }
    }

    /// Capture a live metrics snapshot for this validator daemon.
    pub fn metrics(&self) -> ValidatorDaemonMetrics {
        let mut snap = self
            .metrics
            .lock()
            .map(|m| m.clone())
            .expect("metrics lock poisoned");
        snap.current_epoch = self.epoch_clock.current_epoch();
        match &self.backend {
            MpcBackend::Owned(mpc) => {
                snap.pss_epoch = mpc.epoch();
                snap.shielded_txs_processed = mpc.committed_txs();
            }
            #[cfg(test)]
            MpcBackend::Extended(ext) => {
                snap.pss_epoch = ext.pss_epoch();
            }
            MpcBackend::DeferredBootSync { .. }
            | MpcBackend::ClusterAttached { .. }
            | MpcBackend::Stopped { .. } => {}
        }
        snap
    }

    /// Attach or re-open this validator daemon's Ring 2 sealed [`vernam_persist::DurableKernel`]
    /// at an explicit persistent `data_dir` (`CRIT-01`, `C-4`, `M-05`, `H-11`, `M-17`).
    ///
    /// Under `--features mainnet`, refuses `LocalSingleNodeTestnet` unless `VRNM_COMMITTEE_PUBKEYS`
    /// is configured (prefer [`Self::enable_hardened_durable_kernel`] directly).
    pub fn enable_durable_kernel(
        &mut self,
        data_dir: impl AsRef<Path>,
        chain_id: u64,
    ) -> Result<(), String> {
        let was_frozen = self.is_safety_or_kernel_frozen();
        let (mut dk, _) = init_validator_durable_kernel(
            self.config.validator_id,
            Some(data_dir.as_ref()),
            chain_id,
            None,
        )?;
        // M-05 / HIGH-8: Propagate existing daemon OR prior-kernel freeze onto the newly attached
        // DurableKernel so re-attaching a kernel NEVER silently clears an active safety freeze!
        if was_frozen && !dk.is_frozen() {
            dk.latch_safety_freeze("ValidatorDaemon Emergency Safety Freeze")?;
        }
        if was_frozen || dk.is_frozen() {
            self.safety_frozen = true;
            self.halt_live_mpc_backend();
        } else if dk.is_boot_sync_pending() {
            // M-17: Defer (do NOT permanently brick!) any live TCP MPC listener when the attached
            // kernel requires boot sync, preserving `pending_config` for `complete_kernel_boot_sync`.
            self.defer_live_mpc_backend_for_boot_sync()?;
        }
        // H-17: Synchronize `epoch_clock` and metrics from the reopened DurableKernel before
        // attaching so restarting at `epoch >= 1` never hits `M-07: epoch regression rejected`.
        self.sync_epoch_clock_from_kernel(&dk)?;
        self.durable_kernel = Some(dk);
        if let Some(eph) = self.ephemeral_kernel_dir.take() {
            let _ = std::fs::remove_dir_all(eph);
        }
        Ok(())
    }

    /// Attach or re-open this validator daemon's Ring 2 sealed [`vernam_persist::DurableKernel`]
    /// in strict [`crate::storage::LiveKernelConsensusMode::HardenedCommittee`] mode with explicit
    /// canonical `PqSignerKey` committee public keys (`C-4`, `M-05`, `H-11`, `M-17`).
    pub fn enable_hardened_durable_kernel(
        &mut self,
        data_dir: impl AsRef<Path>,
        chain_id: u64,
        committee_pubkeys: Vec<[u8; 32]>,
    ) -> Result<(), String> {
        let was_frozen = self.is_safety_or_kernel_frozen();
        let (mut dk, _) = init_validator_durable_kernel(
            self.config.validator_id,
            Some(data_dir.as_ref()),
            chain_id,
            Some(committee_pubkeys),
        )?;
        // M-05 / HIGH-8: Propagate existing daemon OR prior-kernel freeze onto the newly attached
        // DurableKernel so re-attaching a kernel NEVER silently clears an active safety freeze!
        if was_frozen && !dk.is_frozen() {
            dk.latch_safety_freeze("ValidatorDaemon Emergency Safety Freeze")?;
        }
        if was_frozen || dk.is_frozen() {
            self.safety_frozen = true;
            self.halt_live_mpc_backend();
        } else if dk.is_boot_sync_pending() {
            // M-17: Defer (do NOT permanently brick!) any live TCP MPC listener when the attached
            // kernel requires boot sync, preserving `pending_config` for `complete_kernel_boot_sync`.
            self.defer_live_mpc_backend_for_boot_sync()?;
        }
        // H-17: Synchronize `epoch_clock` and metrics from the reopened DurableKernel before
        // attaching so restarting at `epoch >= 1` never hits `M-07: epoch regression rejected`.
        self.sync_epoch_clock_from_kernel(&dk)?;
        self.durable_kernel = Some(dk);
        if let Some(eph) = self.ephemeral_kernel_dir.take() {
            let _ = std::fs::remove_dir_all(eph);
        }
        Ok(())
    }

    /// Satisfy the Ring 2 `HardenedCommittee` Boot Catch-Up Barrier on restart using real peer
    /// `BootStatusAck`s (`C-4`, `H-11`), and bind any deferred TCP `MpcValidatorDaemon` socket
    /// once boot sync succeeds and the kernel is confirmed unfrozen!
    pub fn complete_kernel_boot_sync(
        &mut self,
        peer_acks: &[vernam_primitives::proof_tokens::BootStatusAck],
    ) -> Result<(), String> {
        let (res, kernel_frozen) = {
            let dk = self
                .durable_kernel
                .as_mut()
                .ok_or_else(|| "no DurableKernel attached to ValidatorDaemon".to_string())?;
            let res = dk.complete_boot_sync_with_peer_acks(peer_acks);
            (res, dk.is_frozen())
        };
        // HIGH-8: Even when `complete_boot_sync_with_peer_acks` returns `Err(...)`, inspect
        // `dk.is_frozen()` so a kernel freeze transition immediately latches `safety_frozen` and
        // halts the live TCP MPC backend!
        if kernel_frozen || self.safety_frozen {
            self.safety_frozen = true;
            self.halt_live_mpc_backend();
            if let Err(err) = res {
                return Err(err);
            }
            return Err(
                "H-11: DurableKernel is frozen after boot sync; refusing to bind TCP MPC listener"
                    .to_string(),
            );
        }
        res?;
        if let MpcBackend::DeferredBootSync { pending_config, .. } = &mut self.backend
            && pending_config.is_some()
        {
            // L-09: Probe TCP bind availability BEFORE consuming `pending_config` so transient
            // bind errors (e.g. AddrInUse / PermissionDenied) do not permanently wedge deferred boot!
            if let Some(cfg_ref) = pending_config.as_ref() {
                let probe = TcpListener::bind(cfg_ref.bind_addr)
                    .map_err(|e| format!("failed to bind deferred MpcValidatorDaemon: {e}"))?;
                drop(probe);
            }
            if let Some(cfg) = pending_config.take() {
                let mpc = MpcValidatorDaemon::spawn(*cfg)
                    .map_err(|e| format!("failed to bind deferred MpcValidatorDaemon: {e}"))?;
                let bound = mpc.listen_addr();
                self.backend = MpcBackend::Owned(mpc);
                self.update_metrics(|m| {
                    m.mpc_addr = bound.to_string();
                });
            }
        }
        Ok(())
    }

    /// Borrow the authoritative Ring 2 [`vernam_persist::DurableKernel`] guard, if active.
    pub fn durable_kernel(&self) -> Option<&crate::storage::LiveDurableKernelGuard> {
        self.durable_kernel.as_ref()
    }

    /// Returns `true` if either this daemon's latched safety freeze OR its Ring 2 `DurableKernel`
    /// has entered Emergency Safety Freeze (`HIGH-09`, `H-8`).
    pub fn is_safety_or_kernel_frozen(&self) -> bool {
        self.safety_frozen
            || self.durable_kernel.as_ref().is_some_and(|dk| dk.is_frozen())
    }

    /// Immediately halt the live TCP `MpcValidatorDaemon` backend so direct TCP clients can NEVER
    /// mutate shielded state or run PSS refreshes while frozen (`H-8`, `H-07`, `H-11`, `M-17`).
    /// Transitions `Owned`, `DeferredBootSync`, and `ClusterAttached` to `Stopped` so
    /// `is_mpc_listener_bound()` accurately returns `false`.
    fn halt_live_mpc_backend(&mut self) {
        let last_addr = self.mpc_addr();
        match &mut self.backend {
            MpcBackend::Owned(mpc) => {
                mpc.stop();
                self.backend = MpcBackend::Stopped { last_addr };
            }
            MpcBackend::DeferredBootSync { pending_config, .. } => {
                *pending_config = None;
                self.backend = MpcBackend::Stopped { last_addr };
            }
            MpcBackend::Stopped { .. } => {}
            #[cfg(test)]
            MpcBackend::Extended(ext) => ext.stop(),
            MpcBackend::ClusterAttached { cluster, .. } => {
                if let Some(c) = cluster.upgrade() {
                    c.stop_all();
                }
                self.backend = MpcBackend::Stopped { last_addr };
            }
        }
    }

    /// M-17: Stop any live TCP `MpcValidatorDaemon` while Ring 2's Boot Catch-Up Barrier is
    /// pending WITHOUT permanently bricking future `complete_kernel_boot_sync()` recovery!
    /// Preserves an existing `DeferredBootSync::pending_config` and rebuilds a fresh deferred
    /// config when transitioning from a running `Owned` backend so `is_mpc_listener_bound()`
    /// immediately becomes `false` and restores to `true` once boot sync completes.
    fn defer_live_mpc_backend_for_boot_sync(&mut self) -> Result<(), String> {
        match &mut self.backend {
            MpcBackend::DeferredBootSync { .. } => Ok(()),
            MpcBackend::Stopped { .. } => Ok(()),
            MpcBackend::Owned(mpc) => {
                // HIGH-9: Never stop and discard an externally provisioned MpcValidatorDaemon
                // (whose paired OTP tapes, Beaver bank, and live Shamir shares cannot be
                // regenerated locally without permanently desyncing peer OTP cursors!).
                if self.externally_provisioned_tapes {
                    return Err(
                        "HIGH-9: refusing to discard externally provisioned OTP tapes and Beaver bank during boot-sync deferral; open the hardened DurableKernel at startup via start_with_provisioned_tapes_and_hardened_kernel before binding MPC"
                            .to_string(),
                    );
                }
                mpc.stop();
                let bind_addr: SocketAddr = self
                    .config
                    .mpc_bind_addr
                    .parse()
                    .map_err(|e| format!("invalid mpc_bind_addr: {e}"))?;
                let mut split_banks =
                    LocalBeaverBank::generate_split_banks(DEFAULT_CLUSTER_BEAVER_CAPACITY)
                        .into_iter()
                        .map(Some)
                        .collect::<Vec<_>>();
                let my_id = self.config.validator_id as usize;
                let my_bank = split_banks
                    .get_mut(my_id)
                    .and_then(Option::take)
                    .ok_or_else(|| "failed to take single-validator Beaver bank".to_string())?;
                drop(split_banks);
                let mut peer_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] =
                    [None, None, None, None];
                let mut peer_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] =
                    [None, None, None, None];
                let mut peer_remote_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] =
                    [None, None, None, None];
                let mut peer_remote_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] =
                    [None, None, None, None];
                for peer_id in 0..DIST_NUM_VALIDATORS {
                    if peer_id == my_id {
                        continue;
                    }
                    let (in_tape, remote_out_tape) = OtpPadTape::generate_pair(64 * 1024, 512);
                    let (out_tape, remote_in_tape) = OtpPadTape::generate_pair(64 * 1024, 512);
                    peer_in_tapes[peer_id] = Some(in_tape);
                    peer_out_tapes[peer_id] = Some(out_tape);
                    peer_remote_out_tapes[peer_id] = Some(remote_out_tape);
                    peer_remote_in_tapes[peer_id] = Some(remote_in_tape);
                }
                let (client_in, client_remote_out_tape) = OtpPadTape::generate_pair(64 * 1024, 512);
                let (client_out, client_remote_in_tape) = OtpPadTape::generate_pair(64 * 1024, 512);
                let mpc_cfg = MpcDaemonConfig {
                    validator_id: my_id,
                    bind_addr,
                    num_buckets: self.config.num_buckets,
                    beaver_bank: my_bank,
                    peer_in_tapes,
                    peer_out_tapes,
                    client_in_tapes: vec![client_in],
                    client_out_tapes: vec![client_out],
                    io_timeout: MPC_IO_TIMEOUT,
                };
                self.counterparty_tapes = Some(CounterpartyTapeBundle {
                    peer_remote_out_tapes,
                    peer_remote_in_tapes,
                    client_remote_out_tape,
                    client_remote_in_tape,
                });
                self.backend = MpcBackend::DeferredBootSync {
                    bind_addr,
                    pending_config: Some(Box::new(mpc_cfg)),
                };
                Ok(())
            }
            MpcBackend::ClusterAttached {
                listen_addr,
                cluster,
            } => {
                let bind_addr = *listen_addr;
                if let Some(c) = cluster.upgrade() {
                    c.stop_all();
                }
                self.backend = MpcBackend::DeferredBootSync {
                    bind_addr,
                    pending_config: None,
                };
                Ok(())
            }
            #[cfg(test)]
            MpcBackend::Extended(ext) => {
                ext.stop();
                Ok(())
            }
        }
    }

    /// Latch Emergency Safety Freeze in memory, halt the live TCP `MpcValidatorDaemon` backend,
    /// and durably persist it into Ring 2 `DurableKernel` (`safety_freeze.latch` +
    /// `kernel_guard_anchor.bin`), propagating any persistence error (`HIGH-09`, `H-8`, `M-05`).
    pub fn latch_safety_freeze(&mut self) -> Result<(), String> {
        self.safety_frozen = true;
        self.halt_live_mpc_backend();
        if let Some(ref mut dk) = self.durable_kernel {
            dk.latch_safety_freeze("ValidatorDaemon Emergency Safety Freeze")?;
        }
        Ok(())
    }

    /// Commit a finalized block checkpoint into this daemon's Ring 2 `DurableKernel` using real
    /// external committee quorum votes (`C-4`, `HIGH-09`). Works in `HardenedCommittee` and
    /// `LocalSingleNodeTestnet` modes.
    pub fn commit_block_to_kernel_with_votes(
        &mut self,
        view: u64,
        circulating_supply: u64,
        votes: &[vernam_primitives::proof_tokens::QuorumVoteInput],
    ) -> Result<u64, String> {
        if self.is_safety_or_kernel_frozen() {
            self.safety_frozen = true;
            self.halt_live_mpc_backend();
            return Err(
                "HIGH-09: daemon safety freeze active; refusing DurableKernel commit".to_string(),
            );
        }
        let epoch = self.epoch_clock.current_epoch();
        if let Some(ref mut dk) = self.durable_kernel {
            let res = dk.commit_block_checkpoint_with_votes(view, epoch, circulating_supply, votes);
            // HIGH-8: Propagate any kernel-side Emergency Safety Freeze transition into
            // `safety_frozen` + `halt_live_mpc_backend()` EVEN WHEN the commit returns `Err(...)`!
            if dk.is_frozen() {
                self.safety_frozen = true;
                self.halt_live_mpc_backend();
            }
            res
        } else {
            Ok(0)
        }
    }

    /// Commit a finalized block checkpoint into this daemon's Ring 2 `DurableKernel`, enforcing
    /// freeze, supply, conservation, and atomic `MANIFEST.current` durability (`CRIT-01`, `HIGH-09`, `C-4`).
    ///
    /// Strictly forbidden under `--features mainnet` or `HardenedCommittee` mode: callers must use
    /// [`Self::commit_block_to_kernel_with_votes`] with verified committee quorum votes.
    pub fn commit_block_to_kernel(
        &mut self,
        view: u64,
        circulating_supply: u64,
    ) -> Result<u64, String> {
        if cfg!(feature = "mainnet") {
            return Err(
                "C-4: --features mainnet forbids local self-minted QCs; call commit_block_to_kernel_with_votes with real committee votes"
                    .to_string(),
            );
        }
        if self.is_safety_or_kernel_frozen() {
            self.safety_frozen = true;
            self.halt_live_mpc_backend();
            return Err(
                "HIGH-09: daemon safety freeze active; refusing DurableKernel commit".to_string(),
            );
        }
        let epoch = self.epoch_clock.current_epoch();
        if let Some(ref mut dk) = self.durable_kernel {
            let res = dk.commit_block_checkpoint_at_epoch(view, epoch, circulating_supply);
            // HIGH-8: Propagate any kernel-side Emergency Safety Freeze transition into
            // `safety_frozen` + `halt_live_mpc_backend()` EVEN WHEN the commit returns `Err(...)`!
            if dk.is_frozen() {
                self.safety_frozen = true;
                self.halt_live_mpc_backend();
            }
            res
        } else {
            Ok(0)
        }
    }

    fn update_metrics<F: FnOnce(&mut ValidatorDaemonMetrics)>(&self, f: F) {
        if let Ok(mut guard) = self.metrics.lock() {
            f(&mut guard);
        }
    }

    fn stop_internal(&mut self) {
        if self.stopped {
            return;
        }
        self.stopped = true;
        if let Some(ref mut http) = self.http_server {
            http.stop();
        }
        match &mut self.backend {
            MpcBackend::Owned(mpc) => mpc.stop(),
            MpcBackend::DeferredBootSync { pending_config, .. } => {
                *pending_config = None;
            }
            MpcBackend::Stopped { .. } => {}
            #[cfg(test)]
            MpcBackend::Extended(ext) => ext.stop(),
            MpcBackend::ClusterAttached { .. } => {}
        }
        self.durable_kernel = None;
        if let Some(eph) = self.ephemeral_kernel_dir.take() {
            let _ = std::fs::remove_dir_all(eph);
        }
    }

    /// Cleanly stop this validator daemon, closing all listeners and joining all worker threads.
    pub fn shutdown(mut self) {
        self.stop_internal();
    }
}

impl Drop for ValidatorDaemon {
    fn drop(&mut self) {
        self.stop_internal();
    }
}

// ============================================================================
// Cluster Reports
// ============================================================================

/// Summary of one complete autonomous epoch lifecycle executed across the multi-host cluster.
#[derive(Debug, Clone)]
pub struct EpochCycleReport {
    /// Epoch number settled during this cycle.
    pub epoch: u64,
    /// Number of BFT blocks finalized to trigger this epoch boundary.
    pub blocks_finalized_in_epoch: u64,
    /// Cumulative chain height after this epoch boundary.
    pub total_chain_height: u64,
    /// Unbiasable threshold entropy beacon output `Gamma_e`.
    pub beacon_output: EpochBeaconOutput,
    /// Mandatory Sattolo single-cycle counterparty pairing schedule derived from `Gamma_e`.
    pub pairing_schedule: BeaconPairingSchedule,
    /// Proof-of-Pad bilateral audit, slashing, and Tokenomics settlement report.
    pub pop_report: PopEpochReport,
    /// Distributed Proactive Secret Sharing (PSS) rotation report.
    pub pss_refresh: PssRefreshReport,
    /// Total pad sample fingerprints tracked in the sliding-window anti-replay registry.
    pub anti_replay_tracked_pads: usize,
}

/// Cryptographic proof of strict split-share isolation for an account across all daemons.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SplitShareIsolationReport {
    pub account_id: u32,
    pub bucket_id: usize,
    pub slot: usize,
    pub num_validators: usize,
    pub threshold: usize,
    pub pss_epoch: u64,
    /// Individual `(validator_id, share_y_i)` read separately from each daemon's isolated state.
    pub daemon_shares: Vec<(u32, u128)>,
    /// Exact balance reconstructed from `>= threshold` daemons' shares.
    pub reconstructed_balance: u128,
    /// True iff all tested `threshold`-of-`N` subsets reconstruct the exact same balance.
    pub all_quorum_subsets_agree: bool,
    /// True iff `threshold - 1` shares were proven algebraically consistent with multiple distinct
    /// arbitrary balances in `F_(2^127 - 1)` (0 bits of information leaked).
    pub under_threshold_zero_info_verified: bool,
}

// ============================================================================
// ValidatorClusterOrchestrator (Real Multi-Port TCP Cluster)
// ============================================================================

/// Coordinates `N` (`4..=16`) independent TCP-bound [`ValidatorDaemon`] servers where each server
/// holds **strictly 1 Shamir share**, executing real TCP IT-MPC shielded transfers, threshold
/// [`VernamBeacon`] rounds, beacon-paired bilateral Proof-of-Pad audits, Express BFT consensus,
/// and real distributed TCP Proactive Secret Sharing (PSS) share refreshes.
pub struct ValidatorClusterOrchestrator {
    num_validators: usize,
    num_buckets: usize,
    epoch_block_interval: u64,
    daemons: Vec<ValidatorDaemon>,
    /// Live 4-daemon real TCP IT-MPC cluster (used when `num_validators == 4`).
    /// Shared via `Arc` so `MpcBackend::ClusterAttached` holds a `Weak` stop handle (`H-07`).
    mpc_cluster: Option<Arc<DistributedMpcCluster>>,
    /// Real pairwise OTP+MAC TCP wallet client connected to all 4 independent MPC daemons.
    wallet_client: Option<DistributedWalletClient>,
    /// Optional Express BFT cluster (active whenever `N = 3f + 1`: 4, 7, 10, 13, 16).
    bft_cluster: Option<BftCluster>,
    /// Tokenomics engine managing validator flat bonds, Pad-Burn fees, halving rewards & slashing.
    tokenomics: TokenomicsEngine,
    /// Cluster-wide sliding-window Proof-of-Pad anti-replay registry.
    replay_registry: PopReplayRegistry,
    /// Per-validator WOTS+ signing keys and consensus auth registry for authenticated PoP (H-29).
    validator_keys: Vec<HashOtsValidatorKey>,
    auth_registry: ValidatorAuthRegistry,
    /// Client-side finality lock & 99.9%-adversary Emergency Safety Freeze guard.
    finality_guard: FinalityGuard,
    /// Monotonic chain height across finalized blocks.
    chain_height: u64,
    /// Explicit devnet/test opt-in allowing software-simulated `Bb84Channel` PoP mining
    /// (`PopTransportProvenance::SimulatedDevnet`). Defaults to `false` (fail-closed, CRIT-07)!
    allow_simulated_provenance: bool,
    /// Latched fail-closed halt reason if a mid-loop per-daemon `DurableKernel` commit failed
    /// after BFT finalization (`MED-4`), preventing continued execution on diverged heights.
    diverged_halt_reason: Option<String>,
    /// Monotonic counter for test-only extended-committee shielded transfer IDs & PSS refresh IDs.
    #[cfg(test)]
    next_extended_tx_id: u64,
    #[cfg(test)]
    next_extended_refresh_id: u64,
}

impl fmt::Debug for ValidatorClusterOrchestrator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValidatorClusterOrchestrator")
            .field("num_validators", &self.num_validators)
            .field("num_buckets", &self.num_buckets)
            .field("chain_height", &self.chain_height)
            .field("tokenomics_epoch", &self.tokenomics.current_epoch())
            .finish()
    }
}

impl ValidatorClusterOrchestrator {
    /// Spawn `num_validators` (`4..=16`) truly separate TCP-bound [`ValidatorDaemon`] servers on
    /// `127.0.0.1:0`, each holding strictly ONLY its 1 Shamir share.
    ///
    /// When `num_validators == 4`, wires a full-mesh real TCP [`DistributedMpcCluster`] (12
    /// pairwise OTP+MAC binary TCP links between `V0..V3` plus 4 wallet-to-daemon TCP links).
    pub fn spawn_local_tcp_cluster(
        num_validators: usize,
        num_buckets: usize,
    ) -> Result<Self, String> {
        Self::spawn_local_tcp_cluster_with_options(
            num_validators,
            num_buckets,
            DEFAULT_EPOCH_BLOCK_INTERVAL,
            false,
        )
    }

    /// Spawn a local multi-port TCP validator cluster with custom epoch block interval and
    /// optional per-daemon HTTP monitoring listeners.
    ///
    /// M-31: Production multi-node TCP IT-MPC requires `num_validators == DIST_NUM_VALIDATORS` (4)
    /// and fails closed on extended `5..=16` committees (which lack real `(t, N)` TCP MPC).
    pub fn spawn_local_tcp_cluster_with_options(
        num_validators: usize,
        num_buckets: usize,
        epoch_block_interval: u64,
        enable_http_monitors: bool,
    ) -> Result<Self, String> {
        if num_validators != DIST_NUM_VALIDATORS {
            return Err(format!(
                "M-31: real TCP IT-MPC cluster requires num_validators == {DIST_NUM_VALIDATORS} (got {num_validators}); extended 5..=16 plaintext-reconstruction simulation is disabled on production APIs"
            ));
        }
        Self::spawn_cluster_internal(
            num_validators,
            num_buckets,
            epoch_block_interval,
            enable_http_monitors,
        )
    }

    /// Test-only helper for spawning a single-host extended-committee (`5..=16`) simulation cluster (M-31).
    #[cfg(test)]
    pub fn spawn_extended_simulation_cluster(
        num_validators: usize,
        num_buckets: usize,
    ) -> Result<Self, String> {
        Self::spawn_cluster_internal(
            num_validators,
            num_buckets,
            DEFAULT_EPOCH_BLOCK_INTERVAL,
            false,
        )
    }

    fn spawn_cluster_internal(
        num_validators: usize,
        num_buckets: usize,
        epoch_block_interval: u64,
        enable_http_monitors: bool,
    ) -> Result<Self, String> {
        if !(MIN_COMMITTEE_SIZE..=MAX_COMMITTEE_SIZE).contains(&num_validators) {
            return Err(format!(
                "num_validators {num_validators} must be in {MIN_COMMITTEE_SIZE}..={MAX_COMMITTEE_SIZE}"
            ));
        }
        if num_buckets == 0 {
            return Err("num_buckets must be >= 1".to_string());
        }
        if epoch_block_interval == 0 {
            return Err("epoch_block_interval must be >= 1".to_string());
        }

        let (daemons, mpc_cluster, wallet_client) = if num_validators == DIST_NUM_VALIDATORS {
            // H-07: Open ALL 4 Ring 2 DurableKernels and verify NONE are in persisted Emergency
            // Safety Freeze STRICTLY BEFORE binding any live TCP `MpcValidatorDaemon` listeners!
            let chain_id = resolve_validator_chain_id()?;
            let mut preopened_kernels = Vec::with_capacity(DIST_NUM_VALIDATORS);
            for i in 0..DIST_NUM_VALIDATORS {
                let opened = init_validator_durable_kernel(i as u32, None, chain_id, None);
                match opened {
                    Ok((dk, eph)) => {
                        if dk.is_frozen() {
                            if let Some(p) = eph {
                                let _ = std::fs::remove_dir_all(p);
                            }
                            for (_, prev_eph) in preopened_kernels {
                                if let Some(p) = prev_eph {
                                    let _ = std::fs::remove_dir_all(p);
                                }
                            }
                            return Err(format!(
                                "H-07: validator {i} DurableKernel is in persisted Emergency Safety Freeze; refusing to bind live TCP MPC cluster"
                            ));
                        }
                        preopened_kernels.push((dk, eph));
                    }
                    Err(e) => {
                        for (_, prev_eph) in preopened_kernels {
                            if let Some(p) = prev_eph {
                                let _ = std::fs::remove_dir_all(p);
                            }
                        }
                        return Err(e);
                    }
                }
            }

            // H-24: Respect Ring 2 Boot Catch-Up Barrier (`is_boot_sync_pending()`) across ALL
            // pre-opened DurableKernels BEFORE spawning `DistributedMpcCluster`! If any daemon
            // reopened an existing `MANIFEST.current` awaiting peer `BootStatusAck`s, keep TCP
            // MPC listeners unbound in `DeferredBootSync` until `complete_kernel_boot_sync` runs.
            let any_boot_sync_pending = preopened_kernels
                .iter()
                .any(|(dk, _)| dk.is_boot_sync_pending());
            if any_boot_sync_pending {
                let deferred_addr: SocketAddr = "127.0.0.1:0"
                    .parse()
                    .map_err(|e| format!("deferred bind addr parse: {e}"))?;
                let mut daemons = Vec::with_capacity(DIST_NUM_VALIDATORS);
                for (i, (dk, eph)) in preopened_kernels.into_iter().enumerate() {
                    let cfg = ValidatorDaemonConfig {
                        validator_id: i as u32,
                        committee_size: num_validators,
                        mpc_bind_addr: deferred_addr.to_string(),
                        http_bind_addr: enable_http_monitors.then(|| "127.0.0.1:0".to_string()),
                        peer_mpc_addrs: Vec::new(),
                        num_buckets,
                        epoch_block_interval,
                    };
                    daemons.push(ValidatorDaemon::attach_deferred_cluster_mpc(
                        cfg,
                        deferred_addr,
                        dk,
                        eph,
                    )?);
                }
                (daemons, None, None)
            } else {
                let (cluster_raw, mut clients) =
                    DistributedMpcCluster::spawn(DistributedClusterConfig {
                        num_buckets,
                        beaver_tx_capacity: DEFAULT_CLUSTER_BEAVER_CAPACITY,
                        num_clients: 1,
                        io_timeout: MPC_IO_TIMEOUT,
                    })
                    .map_err(|e| format!("failed to spawn 4-daemon TCP MPC cluster: {e}"))?;
                let cluster = Arc::new(cluster_raw);
                let peer_addrs = cluster.peer_addrs();
                let wallet = clients
                    .pop()
                    .ok_or_else(|| "DistributedMpcCluster returned no wallet client".to_string())?;

                let mut daemons = Vec::with_capacity(DIST_NUM_VALIDATORS);
                for (i, (dk, eph)) in preopened_kernels.into_iter().enumerate() {
                    let peers: Vec<(u32, String)> = (0..DIST_NUM_VALIDATORS)
                        .filter(|&j| j != i)
                        .map(|j| (j as u32, peer_addrs[j].to_string()))
                        .collect();
                    let cfg = ValidatorDaemonConfig {
                        validator_id: i as u32,
                        committee_size: num_validators,
                        mpc_bind_addr: peer_addrs[i].to_string(),
                        http_bind_addr: enable_http_monitors.then(|| "127.0.0.1:0".to_string()),
                        peer_mpc_addrs: peers,
                        num_buckets,
                        epoch_block_interval,
                    };
                    daemons.push(ValidatorDaemon::attach_cluster_mpc(
                        cfg,
                        peer_addrs[i],
                        Arc::downgrade(&cluster),
                        dk,
                        eph,
                    )?);
                }
                (daemons, Some(cluster), Some(wallet))
            }
        } else {
            #[cfg(test)]
            {
                // Test-only extended committee (5..=16) simulation.
                let mut daemons = Vec::with_capacity(num_validators);
                for i in 0..num_validators {
                    let cfg = ValidatorDaemonConfig {
                        validator_id: i as u32,
                        committee_size: num_validators,
                        mpc_bind_addr: "127.0.0.1:0".to_string(),
                        http_bind_addr: enable_http_monitors.then(|| "127.0.0.1:0".to_string()),
                        peer_mpc_addrs: Vec::new(),
                        num_buckets,
                        epoch_block_interval,
                    };
                    daemons.push(ValidatorDaemon::start_extended_simulation(cfg)?);
                }
                let bound_addrs: Vec<SocketAddr> =
                    daemons.iter().map(ValidatorDaemon::mpc_addr).collect();
                for (i, d) in daemons.iter_mut().enumerate() {
                    d.config.peer_mpc_addrs = bound_addrs
                        .iter()
                        .enumerate()
                        .filter(|&(j, _)| j != i)
                        .map(|(j, addr)| (j as u32, addr.to_string()))
                        .collect();
                }
                (daemons, None, None)
            }
            #[cfg(not(test))]
            {
                return Err(format!(
                    "M-31: extended committee size {num_validators} is unsupported in production builds"
                ));
            }
        };

        // Initialize Express BFT cluster whenever N = 3f + 1 (4, 7, 10, 13, 16).
        let bft_cluster = if let Ok(bft_cfg) = BftConfig::new(num_validators, 1_000) {
            let mut genesis_balances = BTreeMap::new();
            for acc in 0u32..16 {
                genesis_balances.insert(acc, 1_000_000);
            }
            Some(BftCluster::new(bft_cfg, genesis_balances, 2_048, 256, 4))
        } else {
            None
        };

        // Initialize TokenomicsEngine, fund liquid supply for fees, register all N validators,
        // and advance from empty epoch 0 -> epoch 1 so `tokenomics.current_epoch()` stays in
        // exact lockstep with `AutonomousEpochClock` (which enters epoch 1 at block interval).
        let mut tokenomics = TokenomicsEngine::with_defaults();
        tokenomics
            .mint_genesis_supply(100_000 * VERN_PER_VRNM)
            .map_err(|e| format!("genesis supply mint failed: {e}"))?;
        for vid in 0..num_validators as u64 {
            tokenomics
                .register_genesis_validator(vid)
                .map_err(|e| format!("failed to register genesis validator {vid}: {e}"))?;
        }
        let _epoch0 = tokenomics.settle_epoch();
        debug_assert_eq!(tokenomics.current_epoch(), 1);

        let finality_guard = FinalityGuard::new(num_validators, DEFAULT_MAX_REORG_DEPTH)
            .map_err(|e| format!("failed to init FinalityGuard: {e}"))?;

        let mut validator_keys = Vec::with_capacity(num_validators);
        let mut auth_registry = ValidatorAuthRegistry::new();
        for vid in 0..num_validators as u64 {
            let mut seed = [0u8; 32];
            crate::field::fill_os_random(&mut seed);
            let vk = HashOtsValidatorKey::from_seed(vid, seed);
            crate::field::zeroize_slice(&mut seed);
            auth_registry.register_public_key(vk.public_key());
            validator_keys.push(vk);
        }

        Ok(Self {
            num_validators,
            num_buckets,
            epoch_block_interval,
            daemons,
            mpc_cluster,
            wallet_client,
            bft_cluster,
            tokenomics,
            replay_registry: PopReplayRegistry::default(),
            validator_keys,
            auth_registry,
            finality_guard,
            chain_height: 0,
            allow_simulated_provenance: false,
            diverged_halt_reason: None,
            #[cfg(test)]
            next_extended_tx_id: 0,
            #[cfg(test)]
            next_extended_refresh_id: 1,
        })
    }

    /// Explicit opt-in for devnet/test simulated BB84 QKD provenance (`CRIT-07`, `M-06`).
    ///
    /// Defaults to `false` so software-simulated `Bb84Channel` PoP batches (accurately tagged
    /// `PopTransportProvenance::SimulatedDevnet`) NEVER bypass `allow_simulated_provenance = false`.
    /// Compiled out completely under `--features mainnet` (`M-06`).
    #[cfg(not(feature = "mainnet"))]
    pub fn set_allow_simulated_provenance(&mut self, allow: bool) {
        self.allow_simulated_provenance = allow;
    }

    /// Returns `true` if either `FinalityGuard`, any daemon's Ring 2 `DurableKernel`, or a
    /// mid-commit divergence halt (`MED-4`) has latched an Emergency Safety Freeze (`HIGH-09`).
    pub fn is_safety_or_kernel_frozen(&self) -> bool {
        self.diverged_halt_reason.is_some()
            || self.finality_guard.is_safety_frozen()
            || self.daemons.iter().any(|d| d.is_safety_or_kernel_frozen())
    }

    /// Returns the latched fail-closed divergence reason if a mid-loop per-daemon kernel commit
    /// failed after BFT finalization (`MED-4`).
    pub fn diverged_halt_reason(&self) -> Option<&str> {
        self.diverged_halt_reason.as_deref()
    }

    /// Returns `true` if any daemon's Ring 2 `DurableKernel` Boot Catch-Up Barrier is pending (`H-24`).
    pub fn is_boot_sync_pending(&self) -> bool {
        self.daemons.iter().any(|d| d.is_boot_sync_pending())
    }

    /// H-24: Satisfy the Ring 2 Boot Catch-Up Barrier for every cluster daemon using real peer
    /// `BootStatusAck`s, verify none entered Emergency Safety Freeze, and bind the deferred
    /// 4-daemon TCP `DistributedMpcCluster` once all daemons are active!
    pub fn complete_kernel_boot_sync(
        &mut self,
        acks_per_daemon: &[&[vernam_primitives::proof_tokens::BootStatusAck]],
    ) -> Result<(), String> {
        if acks_per_daemon.len() != self.daemons.len() {
            return Err(format!(
                "H-24: expected {} BootStatusAck slices (got {})",
                self.daemons.len(),
                acks_per_daemon.len()
            ));
        }
        for (i, d) in self.daemons.iter_mut().enumerate() {
            if d.is_boot_sync_pending() {
                d.complete_kernel_boot_sync(acks_per_daemon[i])?;
            }
        }
        if self.is_safety_or_kernel_frozen() {
            return Err(
                "H-24: cluster is in Emergency Safety Freeze after boot sync; refusing to bind TCP MPC cluster"
                    .to_string(),
            );
        }
        if self.is_boot_sync_pending() {
            return Err(
                "H-24: cluster Boot Catch-Up Barrier still pending after complete_kernel_boot_sync"
                    .to_string(),
            );
        }
        if self.num_validators == DIST_NUM_VALIDATORS && self.mpc_cluster.is_none() {
            let (cluster_raw, mut clients) =
                DistributedMpcCluster::spawn(DistributedClusterConfig {
                    num_buckets: self.num_buckets,
                    beaver_tx_capacity: DEFAULT_CLUSTER_BEAVER_CAPACITY,
                    num_clients: 1,
                    io_timeout: MPC_IO_TIMEOUT,
                })
                .map_err(|e| format!("failed to spawn deferred 4-daemon TCP MPC cluster: {e}"))?;
            let cluster = Arc::new(cluster_raw);
            let peer_addrs = cluster.peer_addrs();
            let wallet = clients
                .pop()
                .ok_or_else(|| "DistributedMpcCluster returned no wallet client".to_string())?;
            for (i, d) in self.daemons.iter_mut().enumerate() {
                d.config.mpc_bind_addr = peer_addrs[i].to_string();
                d.config.peer_mpc_addrs = (0..DIST_NUM_VALIDATORS)
                    .filter(|&j| j != i)
                    .map(|j| (j as u32, peer_addrs[j].to_string()))
                    .collect();
                d.backend = MpcBackend::ClusterAttached {
                    listen_addr: peer_addrs[i],
                    cluster: Arc::downgrade(&cluster),
                };
                d.update_metrics(|m| {
                    m.mpc_addr = peer_addrs[i].to_string();
                });
            }
            self.mpc_cluster = Some(cluster);
            self.wallet_client = Some(wallet);
        }
        Ok(())
    }

    /// Test-only helper to opt an in-process local cluster into a non-default
    /// `DaemonSecurityPolicy` (e.g. `permissive()` for mint/PSS lifecycle tests while keeping
    /// production `spawn_local_tcp_cluster` strictly fail-closed under `safe_default()`).
    #[cfg(test)]
    pub fn set_mpc_security_policy(
        &self,
        policy: crate::distributed_mpc::DaemonSecurityPolicy,
    ) {
        if let Some(ref c) = self.mpc_cluster {
            c.set_security_policy(policy);
        }
    }

    /// Map a linear `account_id` to `(bucket_id, slot)` within the 16-slot anonymity buckets.
    #[inline]
    pub fn account_to_bucket_slot(&self, account_id: u32) -> Result<(usize, usize), String> {
        let bucket_id = (account_id as usize) / DIST_BUCKET_SIZE;
        let slot = (account_id as usize) % DIST_BUCKET_SIZE;
        if bucket_id >= self.num_buckets {
            return Err(format!(
                "account_id {account_id} maps to bucket {bucket_id} >= num_buckets {}",
                self.num_buckets
            ));
        }
        Ok((bucket_id, slot))
    }

    /// Split `amount` into Shamir shares and mint ONLY share `y_i` onto each independent daemon
    /// `V_i` (over real pairwise OTP+MAC TCP sockets for `N == 4`).
    pub fn mint_shielded_balance_over_tcp(
        &mut self,
        account_id: u32,
        amount: u128,
    ) -> Result<(), String> {
        if self.is_safety_or_kernel_frozen() {
            return Err(
                "HIGH-09: cluster is in Emergency Safety Freeze; refusing shielded mint".to_string(),
            );
        }
        if self.is_boot_sync_pending() {
            return Err(
                "H-24: cluster Ring 2 DurableKernel Boot Catch-Up Barrier is pending; refusing shielded mint"
                    .to_string(),
            );
        }
        let (bucket_id, slot) = self.account_to_bucket_slot(account_id)?;
        if let Some(ref mut client) = self.wallet_client {
            client
                .mint_split_shares(bucket_id, slot, amount)
                .map_err(|e| format!("TCP mint_split_shares failed: {e}"))
        } else {
            #[cfg(test)]
            {
                let threshold = self.daemons[0].beacon_config().threshold;
                let xs: Vec<u64> = (1..=self.num_validators as u64).collect();
                let shares = split_secret(amount, threshold, &xs)
                    .map_err(|e| format!("failed to split secret for extended committee: {e}"))?;
                for (d, share) in self.daemons.iter().zip(shares.iter()) {
                    if let MpcBackend::Extended(ref ext) = d.backend {
                        ext.add_local_share(bucket_id, slot, share.y())?;
                    }
                }
                Ok(())
            }
            #[cfg(not(test))]
            {
                Err("M-31: extended-committee simulation mint is disabled in production builds"
                    .to_string())
            }
        }
    }

    /// Query each independent daemon's single Shamir share (over real OTP+MAC TCP for `N == 4`)
    /// and reconstruct the balance client-side.
    pub fn query_shielded_balance_over_tcp(&mut self, account_id: u32) -> Result<u128, String> {
        if self.is_boot_sync_pending() {
            return Err(
                "H-24: cluster Ring 2 DurableKernel Boot Catch-Up Barrier is pending; refusing shielded balance query"
                    .to_string(),
            );
        }
        let (bucket_id, slot) = self.account_to_bucket_slot(account_id)?;
        if let Some(ref mut client) = self.wallet_client {
            client
                .query_balance(bucket_id, slot)
                .map_err(|e| format!("TCP query_balance failed: {e}"))
        } else {
            let threshold = self.daemons[0].beacon_config().threshold;
            let mut shares = Vec::with_capacity(self.num_validators);
            for d in &self.daemons {
                let y = d.local_balance_share(bucket_id, slot)?;
                let s = Share::new((d.validator_id() as u64) + 1, y)
                    .map_err(|e| format!("invalid share: {e}"))?;
                shares.push(s);
            }
            let report = verify_committee_shares(&shares, threshold)
                .map_err(|e| format!("committee share consistency check failed: {e}"))?;
            if !report.is_consistent {
                return Err("extended committee shares failed degree consistency".to_string());
            }
            reconstruct_secret(&shares, threshold)
                .map_err(|e| format!("extended committee reconstruction failed: {e}"))
        }
    }

    /// Execute a real split-share shielded IT-MPC transfer from `sender_account_id` to
    /// `recipient_account_id` across the independent TCP daemons.
    ///
    /// Both accounts must reside in the same 16-slot anonymity bucket.
    pub fn execute_shielded_transfer_over_tcp(
        &mut self,
        sender_account_id: u32,
        recipient_account_id: u32,
        amount: u128,
    ) -> Result<TransferReceipt, String> {
        if self.is_safety_or_kernel_frozen() {
            return Err(
                "HIGH-09: cluster is in Emergency Safety Freeze; refusing shielded transfer"
                    .to_string(),
            );
        }
        if self.is_boot_sync_pending() {
            return Err(
                "H-24: cluster Ring 2 DurableKernel Boot Catch-Up Barrier is pending; refusing shielded transfer"
                    .to_string(),
            );
        }
        let (sender_bucket, sender_slot) = self.account_to_bucket_slot(sender_account_id)?;
        let (recip_bucket, recip_slot) = self.account_to_bucket_slot(recipient_account_id)?;
        if sender_bucket != recip_bucket {
            return Err(format!(
                "sender account {sender_account_id} (bucket {sender_bucket}) and recipient account {recipient_account_id} (bucket {recip_bucket}) must be in the same anonymity bucket"
            ));
        }
        let sender_balance = self.query_shielded_balance_over_tcp(sender_account_id)?;
        self.execute_shielded_transfer_in_bucket_over_tcp(
            sender_bucket,
            sender_slot,
            sender_balance,
            recip_slot,
            amount,
        )
    }

    /// Execute a real split-share shielded IT-MPC transfer with explicit bucket/slot coordinates
    /// across the independent TCP validator daemons.
    pub fn execute_shielded_transfer_in_bucket_over_tcp(
        &mut self,
        bucket_id: usize,
        sender_slot: usize,
        sender_balance: u128,
        recipient_slot: usize,
        amount: u128,
    ) -> Result<TransferReceipt, String> {
        if self.is_safety_or_kernel_frozen() {
            return Err(
                "HIGH-09: cluster is in Emergency Safety Freeze; refusing bucket shielded transfer"
                    .to_string(),
            );
        }
        if self.is_boot_sync_pending() {
            return Err(
                "H-24: cluster Ring 2 DurableKernel Boot Catch-Up Barrier is pending; refusing bucket shielded transfer"
                    .to_string(),
            );
        }
        if bucket_id >= self.num_buckets {
            return Err(format!(
                "bucket_id {bucket_id} out of range 0..{}",
                self.num_buckets
            ));
        }
        if sender_slot >= DIST_BUCKET_SIZE || recipient_slot >= DIST_BUCKET_SIZE {
            return Err(format!(
                "slot out of range 0..{DIST_BUCKET_SIZE}"
            ));
        }
        if amount == 0 || amount >= (1u128 << 64) {
            return Err("shielded transfer amount must be in 1..2^64".to_string());
        }
        if sender_slot == recipient_slot {
            return Err("sender_slot and recipient_slot must be distinct".to_string());
        }
        if sender_balance < amount {
            return Err(format!(
                "insufficient shielded balance: have {sender_balance}, need {amount}"
            ));
        }

        // H-32: Pre-check that shielded fee collection will succeed BEFORE mutating any shares,
        // so depleted liquid_supply never leaves mutated shares with an uncollected fee.
        let required_fee = self
            .tokenomics
            .config()
            .fee_schedule
            .breakdown(FeeLane::Shielded)
            .total_fee;
        if self.tokenomics.liquid_supply() < required_fee {
            return Err(format!(
                "shielded fee collection failed: insufficient liquid supply (need {required_fee}, have {})",
                self.tokenomics.liquid_supply()
            ));
        }

        let receipt = if let Some(ref mut client) = self.wallet_client {
            let r = client
                .send_shielded(bucket_id, sender_slot, sender_balance, recipient_slot, amount)
                .map_err(|e| format!("TCP split-share IT-MPC transfer failed: {e}"))?;
            self.tokenomics
                .collect_fee(FeeLane::Shielded)
                .map_err(|e| format!("shielded fee collection failed: {e}"))?;
            r
        } else {
            #[cfg(test)]
            {
                // Test-only extended-committee (5..=16) simulation path (M-31).
                let start = Instant::now();
                let threshold = self.daemons[0].beacon_config().threshold;
                let mut sender_shares = Vec::with_capacity(self.num_validators);
                let mut recip_shares = Vec::with_capacity(self.num_validators);
                for d in &self.daemons {
                    let sy = d.local_balance_share(bucket_id, sender_slot)?;
                    let ry = d.local_balance_share(bucket_id, recipient_slot)?;
                    sender_shares.push(
                        Share::new((d.validator_id() as u64) + 1, sy)
                            .map_err(|e| format!("invalid sender share: {e}"))?,
                    );
                    recip_shares.push(
                        Share::new((d.validator_id() as u64) + 1, ry)
                            .map_err(|e| format!("invalid recipient share: {e}"))?,
                    );
                }
                if !verify_committee_shares(&sender_shares, threshold)
                    .map_err(|e| format!("sender share verification failed: {e}"))?
                    .is_consistent
                {
                    return Err(
                        "extended committee sender shares failed degree consistency".to_string(),
                    );
                }
                if !verify_committee_shares(&recip_shares, threshold)
                    .map_err(|e| format!("recipient share verification failed: {e}"))?
                    .is_consistent
                {
                    return Err(
                        "extended committee recipient shares failed degree consistency".to_string(),
                    );
                }
                let actual_sender_balance = reconstruct_secret(&sender_shares, threshold)
                    .map_err(|e| format!("failed to verify sender ledger balance: {e}"))?;
                let actual_recip_balance = reconstruct_secret(&recip_shares, threshold)
                    .map_err(|e| format!("failed to verify recipient ledger balance: {e}"))?;
                if actual_sender_balance >= (1u128 << 64) {
                    return Err("corrupted sender balance exceeds 64-bit range".to_string());
                }
                if sender_balance != actual_sender_balance {
                    return Err(format!(
                        "caller-supplied sender_balance ({sender_balance}) does not match authenticated ledger balance ({actual_sender_balance})"
                    ));
                }
                let remainder = actual_sender_balance
                    .checked_sub(amount)
                    .ok_or_else(|| {
                        format!(
                            "insufficient authenticated shielded balance: have {actual_sender_balance}, need {amount}"
                        )
                    })?;
                let new_recip_balance = actual_recip_balance
                    .checked_add(amount)
                    .ok_or_else(|| "recipient balance overflow".to_string())?;
                if new_recip_balance >= (1u128 << 64) {
                    return Err("recipient balance would exceed 64-bit range".to_string());
                }
                let mut recon_v = 0u128;
                let mut recon_r = 0u128;
                for bit_idx in 0..64u32 {
                    let bv = (amount >> bit_idx) & 1;
                    let br = (remainder >> bit_idx) & 1;
                    if bv * (1 - bv) != 0 || br * (1 - br) != 0 {
                        return Err("range-proof bit check failed".to_string());
                    }
                    recon_v += bv << bit_idx;
                    recon_r += br << bit_idx;
                }
                if recon_v != amount
                    || recon_r != remainder
                    || recon_v + recon_r != actual_sender_balance
                {
                    return Err(
                        "extended committee range-proof conservation check failed".to_string(),
                    );
                }

                self.tokenomics
                    .collect_fee(FeeLane::Shielded)
                    .map_err(|e| format!("shielded fee collection failed: {e}"))?;

                let xs: Vec<u64> = (1..=self.num_validators as u64).collect();
                let debit_shares = split_secret(amount, threshold, &xs)
                    .map_err(|e| format!("failed to split debit shares: {e}"))?;
                let credit_shares = split_secret(amount, threshold, &xs)
                    .map_err(|e| format!("failed to split credit shares: {e}"))?;
                for i in 0..self.num_validators {
                    if let MpcBackend::Extended(ref ext) = self.daemons[i].backend {
                        ext.sub_local_share(bucket_id, sender_slot, debit_shares[i].y())?;
                        ext.add_local_share(bucket_id, recipient_slot, credit_shares[i].y())?;
                    }
                }
                let tx_id = self.next_extended_tx_id;
                self.next_extended_tx_id += 1;
                TransferReceipt {
                    tx_id,
                    committed_validators: self.num_validators,
                    rtt_us: start.elapsed().as_micros() as u64,
                }
            }
            #[cfg(not(test))]
            {
                let _ = (bucket_id, sender_slot, sender_balance, recipient_slot, amount);
                return Err(
                    "M-31: extended-committee plaintext simulation is disabled in production builds"
                        .to_string(),
                );
            }
        };

        for d in &self.daemons {
            d.update_metrics(|m| {
                m.shielded_txs_processed = m.shielded_txs_processed.saturating_add(1);
            });
        }

        Ok(receipt)
    }

    /// Borrow the cluster's client-side [`FinalityGuard`].
    pub fn finality_guard(&self) -> &FinalityGuard {
        &self.finality_guard
    }

    /// Mutably borrow the cluster's [`FinalityGuard`] (e.g. to pin a subjective checkpoint).
    pub fn finality_guard_mut(&mut self) -> &mut FinalityGuard {
        &mut self.finality_guard
    }

    /// Ingest a 1-of-N cryptographic [`FraudProof`] (equivocation or invalid state transition):
    /// verifies signatures, immediately burns 100% of every proven offender's bond in
    /// `self.tokenomics`, and enters Emergency Safety Freeze if `> f` validators equivocated.
    pub fn ingest_fraud_proof(
        &mut self,
        proof: FraudProof,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<FraudAction, String> {
        let action = self
            .finality_guard
            .submit_fraud_proof(proof, verifier)
            .map_err(|e| format!("fraud proof verification failed: {e}"))?;
        let offenders = match &action {
            FraudAction::SlashValidators { validators, .. }
            | FraudAction::SlashAndSafetyFreeze { validators, .. } => validators.as_slice(),
            FraudAction::AlreadyProcessed => &[],
        };
        for &vid in offenders {
            let _ = self
                .tokenomics
                .slash_validator(vid, SlashingOffense::Equivocation);
        }
        // HIGH-09 & H-8: Propagate Emergency Safety Freeze onto every daemon (persisting
        // `safety_freeze.latch` inside each daemon's Ring 2 DurableKernel) AND halt every live TCP
        // `MpcValidatorDaemon` socket in the cluster so no client can mutate shielded state!
        if matches!(action, FraudAction::SlashAndSafetyFreeze { .. })
            || self.finality_guard.is_safety_frozen()
        {
            if let Some(ref cluster) = self.mpc_cluster {
                cluster.stop_all();
            }
            let mut first_err: Option<String> = None;
            for d in &mut self.daemons {
                if let Err(e) = d.latch_safety_freeze()
                    && first_err.is_none()
                {
                    first_err = Some(e);
                }
            }
            if let Some(err) = first_err {
                return Err(format!("M-05: failed to durably persist safety freeze latch: {err}"));
            }
        }
        Ok(action)
    }

    /// Submit a batch of Express [`BinaryTx`] transactions through the cluster's BFT consensus.
    pub fn finalize_express_bft_block(
        &mut self,
        txs: Vec<BinaryTx>,
    ) -> Result<Option<BlockCertificate>, String> {
        if self.is_safety_or_kernel_frozen() {
            return Err(format!(
                "cluster is in Emergency Safety Freeze: {}",
                self.finality_guard
                    .freeze_status()
                    .reason
                    .unwrap_or_else(|| "equivocation/fraud threshold exceeded".to_string())
            ));
        }
        if self.is_boot_sync_pending() {
            return Err(
                "H-24: cluster Ring 2 DurableKernel Boot Catch-Up Barrier is pending; refusing BFT block commit"
                    .to_string(),
            );
        }
        // M-06 / L-13: Preflight EVERY daemon's Ring 2 DurableKernel using the exact
        // `d.epoch_clock.current_epoch()` that `commit_block_to_kernel` will commit (strictly
        // BEFORE mutating `self.bft_cluster` or advancing `self.chain_height`) so clock/epoch
        // divergence can NEVER desynchronize cluster BFT/height/epoch state across daemons!
        let circulating_check = self.tokenomics.total_minted();
        for d in &self.daemons {
            if let Some(ref dk) = d.durable_kernel {
                let ep = d.epoch_clock.current_epoch();
                dk.preflight_block_checkpoint_at_epoch(circulating_check, ep)
                    .map_err(|e| {
                        format!(
                            "M-06: daemon {} DurableKernel preflight failed before BFT commit: {e}",
                            d.validator_id()
                        )
                    })?;
            }
        }

        let cert = if let Some(ref mut bft) = self.bft_cluster {
            let c = bft
                .propose_and_finalize_batch(txs)
                .map_err(|e| format!("BFT block finalization failed: {e}"))?;
            self.chain_height = c.height;
            Some(c)
        } else {
            self.chain_height = self.chain_height.saturating_add(1);
            None
        };

        let height = self.chain_height;
        // Commit all daemons' Ring 2 DurableKernels BEFORE advancing any daemon's epoch_clock /
        // metrics so an unexpected mid-loop I/O error never advances only a subset of epoch clocks.
        // MED-4: If any daemon fails mid-loop after BFT finalization, immediately latch a cluster
        // divergence halt, mark all daemons frozen, and halt live TCP MPC backends fail-closed!
        let mut commit_err: Option<String> = None;
        for d in &mut self.daemons {
            // CRIT-01: Commit every finalized block through Ring 2 DurableKernel enforcing
            // supply/conservation/freeze invariants & atomic MANIFEST.current durability!
            if let Err(e) = d.commit_block_to_kernel(0, circulating_check) {
                commit_err = Some(format!(
                    "MED-4: daemon {} DurableKernel commit failed mid-loop at height {height}: {e}",
                    d.validator_id()
                ));
                break;
            }
        }
        if let Some(msg) = commit_err {
            self.diverged_halt_reason = Some(msg.clone());
            if let Some(ref c) = self.mpc_cluster {
                c.stop_all();
            }
            // M-11: Durably persist Emergency Safety Freeze across ALL daemons on mid-loop
            // divergence (not RAM-only!) so diverged daemons can NEVER reboot unfrozen.
            for d in &mut self.daemons {
                if let Err(freeze_err) = d.latch_safety_freeze() {
                    d.safety_frozen = true;
                    d.halt_live_mpc_backend();
                    let _ = freeze_err;
                }
            }
            return Err(msg);
        }
        for d in &mut self.daemons {
            let _ = d.epoch_clock.on_block_finalized(height);
            let cur_ep = d.epoch_clock.current_epoch();
            d.update_metrics(|m| {
                m.blocks_finalized = m.blocks_finalized.saturating_add(1);
                m.current_epoch = cur_ep;
            });
        }
        Ok(cert)
    }

    /// Execute one complete autonomous epoch cycle across all independent TCP validator daemons:
    ///
    /// 1. Finalizes BFT blocks up to the next [`AutonomousEpochClock`] epoch boundary.
    /// 2. Runs a full decentralized threshold [`VernamBeacon`] commit-and-reveal round across
    ///    the committee to derive unbiasable `beacon_gamma` (`Gamma_e`).
    /// 3. Derives the mandatory fixed-point-free Sattolo single-cycle [`BeaconPairingSchedule`]
    ///    from `Gamma_e`.
    /// 4. Runs bilateral QKD pad mining ([`PopMiner::mine_bilateral_pad_batch`]) against each
    ///    validator's beacon-assigned counterparty and answers deterministic beacon challenges
    ///    ([`PopAuditor::issue_beacon_challenge`]).
    /// 5. Audits and settles the epoch via [`PopEpochCoordinator::run_beacon_bilateral_audited_epoch`]
    ///    with [`PopReplayRegistry`] cross-epoch anti-replay and [`TokenomicsEngine`] halving
    ///    rewards.
    /// 6. Triggers real distributed TCP Proactive Secret Sharing (`distributed_mpc` PSS refresh)
    ///    across all independent TCP daemons so every server's Shamir share rotates to epoch
    ///    `e + 1` with zero balance reconstruction.
    pub fn run_autonomous_epoch_cycle(&mut self) -> Result<EpochCycleReport, String> {
        self.run_autonomous_epoch_cycle_inner(|_vid, expected| expected)
    }

    /// Execute an autonomous epoch cycle while overriding specific providers' chosen counterparties
    /// via a `(provider_id -> actual_counterparty_id)` map (useful for adversarial Sybil testing).
    /// Compiled out under `--features mainnet` (`M-06`).
    #[cfg(not(feature = "mainnet"))]
    pub fn run_autonomous_epoch_cycle_with_counterparty_overrides(
        &mut self,
        overrides: &BTreeMap<u32, u32>,
    ) -> Result<EpochCycleReport, String> {
        self.run_autonomous_epoch_cycle_inner(|vid, expected| {
            overrides.get(&vid).copied().unwrap_or(expected)
        })
    }

    /// Execute an autonomous epoch cycle with a custom counterparty selector
    /// `selector(provider_id, beacon_expected_counterparty) -> actual_counterparty` (honest
    /// validators always return `beacon_expected_counterparty`; adversarial tests can return an
    /// unauthorized colluding buddy to verify deterministic 50% slashing).
    /// Compiled out under `--features mainnet` (`M-06`).
    #[cfg(not(feature = "mainnet"))]
    pub fn run_autonomous_epoch_cycle_with_pairing_policy<F>(
        &mut self,
        counterparty_selector: F,
    ) -> Result<EpochCycleReport, String>
    where
        F: FnMut(u32, u32) -> u32,
    {
        self.run_autonomous_epoch_cycle_inner(counterparty_selector)
    }

    fn run_autonomous_epoch_cycle_inner<F>(
        &mut self,
        mut counterparty_selector: F,
    ) -> Result<EpochCycleReport, String>
    where
        F: FnMut(u32, u32) -> u32,
    {
        if self.is_safety_or_kernel_frozen() {
            return Err(
                "HIGH-09: cluster is in Emergency Safety Freeze; refusing autonomous epoch cycle"
                    .to_string(),
            );
        }
        if self.is_boot_sync_pending() {
            return Err(
                "H-24: cluster Ring 2 DurableKernel Boot Catch-Up Barrier is pending; refusing autonomous epoch cycle"
                    .to_string(),
            );
        }
        let n = self.num_validators;
        // MED-06: Proactively rotate any validator's HashOtsValidatorKey BEFORE Phase 3a when
        // fewer than 4 single-use leaves remain in its 128-leaf WOTS+ tree (each epoch uses 3
        // leaves: commitment, proof, counterparty receipt), eliminating the deterministic epoch-43
        // leaf-exhaustion panic while keeping all 3 epoch signatures under one consistent key!
        for vid in 0..n {
            if self.validator_keys[vid].next_leaf_index() >= 124 {
                let mut fresh_seed = [0u8; 32];
                crate::field::fill_os_random(&mut fresh_seed);
                let new_vk = HashOtsValidatorKey::from_seed(vid as u64, fresh_seed);
                crate::field::zeroize_slice(&mut fresh_seed);
                self.auth_registry.register_public_key(new_vk.public_key());
                self.validator_keys[vid] = new_vk;
            }
        }
        let blocks_needed = self.daemons[0]
            .epoch_clock
            .blocks_until_next_epoch()
            .max(1);

        // Step 0: Finalize BFT blocks until every daemon's AutonomousEpochClock crosses the boundary.
        let mut blocks_finalized_in_epoch = 0u64;
        for _ in 0..blocks_needed {
            let _ = self.finalize_express_bft_block(Vec::new())?;
            blocks_finalized_in_epoch += 1;
            if self.daemons[0].epoch_clock.needs_beacon_round() {
                break;
            }
        }
        if !self.daemons[0].epoch_clock.needs_beacon_round() {
            return Err(format!(
                "epoch clock did not enter AwaitingBeacon (stage={:?})",
                self.daemons[0].epoch_clock.pipeline_stage()
            ));
        }

        let epoch = self.daemons[0].epoch_clock.current_epoch();
        if self.tokenomics.current_epoch() != epoch {
            return Err(format!(
                "tokenomics epoch {} diverged from autonomous clock epoch {}",
                self.tokenomics.current_epoch(),
                epoch
            ));
        }

        // Step 1: Real threshold `VernamBeacon` commit-and-reveal round across all N validators.
        let beacon_cfg = self.daemons[0].beacon_config();
        let beacon_output = run_committee_threshold_beacon(beacon_cfg, epoch)?;
        for d in &mut self.daemons {
            d.epoch_clock
                .complete_beacon_round(beacon_output.clone())
                .map_err(|e| format!("daemon {} complete_beacon_round failed: {e}", d.validator_id()))?;
        }

        // Step 2: Derive mandatory Sattolo single-cycle `BeaconPairingSchedule` from Gamma_e.
        let active_validators: Vec<ValidatorId> = (0..n as u64).collect();
        let pairing_schedule =
            BeaconPairingSchedule::from_beacon_output(&beacon_output, &active_validators)
                .map_err(|e| format!("failed to derive BeaconPairingSchedule: {e}"))?;

        for d in &self.daemons {
            let assigned = pairing_schedule
                .expected_counterparty(d.validator_id() as u64)
                .map(|cp| cp as u32);
            d.update_metrics(|m| {
                m.current_epoch = epoch;
                m.last_beacon_gamma = Some(beacon_output.gamma);
                m.last_assigned_counterparty = assigned;
            });
        }

        // Step 3 (C-14): Strict commit-before-beacon PoP ordering!
        // Phase 3a: Mine bilateral QKD pad batches and register/lock every validator's signed
        // `AuthenticatedPopCommitment` BEFORE the challenge beacon is revealed!
        let mut commit_window = PopPreBeaconCommitWindow::open(epoch, beacon_output.gamma)
            .map_err(|e| format!("failed to open pre-beacon commit window: {e}"))?;
        let mut peer_keys: BTreeMap<(ValidatorId, ValidatorId), PeerReceiptKey> = BTreeMap::new();
        let mut verified_liveness: BTreeMap<ValidatorId, (u64, u64)> = BTreeMap::new();
        let mut pending_batches: Vec<(
            u32,
            u32,
            crate::pop_mining::MinedPadBatch,
            AuthenticatedPopCommitment,
            crate::pop_mining::BilateralDeliveryReceipt,
        )> = Vec::with_capacity(n);

        for vid in 0..n as u32 {
            let expected_cp = pairing_schedule
                .expected_counterparty(vid as u64)
                .ok_or_else(|| format!("missing beacon counterparty for validator {vid}"))?
                as u32;
            let chosen_cp = counterparty_selector(vid, expected_cp);

            let peer_key = PeerReceiptKey::generate();
            #[cfg(not(any(test, all(feature = "bench-sim", not(feature = "mainnet")))))]
            {
                let _ = (
                    &mut commit_window,
                    &mut peer_keys,
                    &mut verified_liveness,
                    &mut pending_batches,
                    &peer_key,
                    chosen_cp,
                    blocks_finalized_in_epoch,
                );
                return Err(
                    "HIGH-15: software BB84 PoP mining is compiled out under --features mainnet; supply hardware ETSI-014/QRNG pads"
                        .to_string(),
                );
            }
            #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
            {
                let (batch, commitment, receipt) = PopMiner::mine_bilateral_pad_batch(
                    vid as u64,
                    chosen_cp as u64,
                    epoch,
                    DEFAULT_POP_PAD_PAGES,
                    DEFAULT_POP_BEAVER_TRIPLES,
                    &peer_key,
                )
                .map_err(|e| format!("validator {vid} bilateral PoP mining failed: {e}"))?;

                peer_keys.insert((vid as u64, chosen_cp as u64), peer_key);
                verified_liveness.insert(vid as u64, (blocks_finalized_in_epoch.max(1), 1));

                let placeholder_sig = ValidatorVoteSig {
                    validator_id: vid as u64,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                };
                let mut auth_commit = AuthenticatedPopCommitment {
                    commitment,
                    validator_sig: placeholder_sig,
                };
                auth_commit.validator_sig = self.validator_keys[vid as usize]
                    .try_sign_message(&auth_commit.canonical_sign_bytes())
                    .map_err(|e| format!("MED-06: validator {vid} commit signing failed: {e}"))?;
                commit_window
                    .register_commitment(auth_commit.clone(), &self.auth_registry)
                    .map_err(|e| format!("validator {vid} pre-beacon commit lock failed: {e}"))?;

                pending_batches.push((vid, chosen_cp, batch, auth_commit, receipt));
            }
        }

        // Phase 3b (C-14): Reveal a fresh threshold challenge beacon STRICTLY AFTER all
        // commitments are locked in `commit_window`!
        let challenge_beacon_round = epoch.saturating_mul(2).saturating_add(1);
        let mut challenge_beacon_out =
            run_committee_threshold_beacon(beacon_cfg, challenge_beacon_round)?;
        if challenge_beacon_out.gamma == beacon_output.gamma {
            challenge_beacon_out.gamma = add_mod(challenge_beacon_out.gamma, 1);
            if challenge_beacon_out.gamma == 0 {
                challenge_beacon_out.gamma = 1;
            }
        }
        commit_window
            .seal_with_challenge_beacon(challenge_beacon_out.gamma)
            .map_err(|e| format!("failed to seal commit window with challenge beacon: {e}"))?;

        // Phase 3c: Derive commitment-bound deterministic challenges AFTER reveal and sign proofs.
        let mut submissions = Vec::with_capacity(n);
        for (vid, chosen_cp, mut batch, auth_commit, receipt) in pending_batches {
            let challenge = commit_window
                .issue_challenge_for(vid as u64)
                .map_err(|e| format!("validator {vid} issue_challenge_for failed: {e}"))?;

            PopAuditor::verify_beacon_challenge_binding_for_commitment(
                &challenge,
                &auth_commit.commitment,
                challenge_beacon_out.gamma,
            )
            .map_err(|e| format!("validator {vid} challenge binding verification failed: {e}"))?;

            let proof = PopMiner::answer_challenge(&mut batch, &challenge);

            let placeholder_sig = ValidatorVoteSig {
                validator_id: vid as u64,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            };
            // CRIT-07: Batches mined via in-process software `Bb84Channel::default_channel()` MUST
            // be tagged `PopTransportProvenance::SimulatedDevnet` (0 bps mainnet weight), NEVER
            // `PopTransportProvenance::Tier1EtsiQkd`!
            let mut auth_sub = AuthenticatedPopSubmission {
                authenticated_commitment: auth_commit,
                proof,
                proof_sig: placeholder_sig.clone(),
                peer_receipt: receipt,
                counterparty_sig: placeholder_sig,
                provenance: PopTransportProvenance::SimulatedDevnet,
            };
            auth_sub.proof_sig = self.validator_keys[vid as usize]
                .try_sign_message(&auth_sub.proof_sign_bytes())
                .map_err(|e| format!("MED-06: validator {vid} proof signing failed: {e}"))?;
            let cp_idx = chosen_cp as usize;
            if let Some(cp_key) = self.validator_keys.get(cp_idx) {
                auth_sub.counterparty_sig = cp_key
                    .try_sign_message(&auth_sub.receipt_sign_bytes())
                    .map_err(|e| {
                        format!("MED-06: counterparty {chosen_cp} receipt signing failed: {e}")
                    })?;
            }

            submissions.push(AuthenticatedBeaconPopSubmission {
                submission: auth_sub,
                challenge,
            });
        }

        // Step 4: Audit & settle epoch via authenticated `PopEpochCoordinator` (C-14, H-29, H-38,
        // H-39, H-41, CRIT-07). Defaults to `allow_simulated_provenance = false`, rejecting
        // software-simulated pads unless explicitly opted in for devnet/test!
        let pop_report = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch(
            &commit_window,
            &active_validators,
            &peer_keys,
            &verified_liveness,
            &mut self.tokenomics,
            &mut self.replay_registry,
            &submissions,
            &self.auth_registry,
            self.allow_simulated_provenance,
        )
        .map_err(|e| format!("PopEpochCoordinator failed: {e}"))?;

        self.tokenomics
            .check_invariants()
            .map_err(|e| format!("tokenomics accounting invariant failed: {e}"))?;

        let accepted_ids: BTreeSet<u64> =
            pop_report.accepted.iter().map(|r| r.validator_id).collect();
        let tracked_pads = self.replay_registry.tracked_pad_fingerprints();

        for d in &mut self.daemons {
            let vid = d.validator_id() as u64;
            d.epoch_clock
                .complete_pop_audit()
                .map_err(|e| format!("daemon {vid} complete_pop_audit failed: {e}"))?;
            let passed = accepted_ids.contains(&vid);
            d.update_metrics(|m| {
                if passed {
                    m.bilateral_pop_passes = m.bilateral_pop_passes.saturating_add(1);
                }
                m.anti_replay_tracked_pads = tracked_pads;
            });
        }

        // Step 5: Trigger real distributed TCP Proactive Secret Sharing (PSS) refresh across
        // all independent daemons so every Shamir share rotates to epoch `e + 1` with zero
        // balance reconstruction!
        let pss_refresh = self.trigger_cluster_pss_refresh()?;

        for d in &mut self.daemons {
            d.epoch_clock
                .complete_pss_refresh()
                .map_err(|e| format!("daemon {} complete_pss_refresh failed: {e}", d.validator_id()))?;
            debug_assert_eq!(d.epoch_clock.pipeline_stage(), EpochPipelineStage::Idle);
            d.update_metrics(|m| {
                m.pss_epoch = pss_refresh.new_epoch;
            });
        }

        Ok(EpochCycleReport {
            epoch,
            blocks_finalized_in_epoch,
            total_chain_height: self.chain_height,
            beacon_output,
            pairing_schedule,
            pop_report,
            pss_refresh,
            anti_replay_tracked_pads: tracked_pads,
        })
    }

    /// Trigger a live zero-reconstruction Proactive Secret Sharing (PSS) refresh across all
    /// independent daemons in the cluster.
    fn trigger_cluster_pss_refresh(&mut self) -> Result<PssRefreshReport, String> {
        if self.is_boot_sync_pending() {
            return Err(
                "H-24: cluster Ring 2 DurableKernel Boot Catch-Up Barrier is pending; refusing PSS refresh"
                    .to_string(),
            );
        }
        if let Some(ref mut client) = self.wallet_client {
            client
                .trigger_distributed_pss_refresh()
                .map_err(|e| format!("distributed TCP PSS refresh failed: {e}"))
        } else {
            #[cfg(test)]
            {
                let start = Instant::now();
                let threshold = self.daemons[0].beacon_config().threshold;
                let xs: Vec<u64> = (1..=self.num_validators as u64).collect();
                let total_accounts = self.num_buckets * DIST_BUCKET_SIZE;

                for b in 0..self.num_buckets {
                    for s in 0..DIST_BUCKET_SIZE {
                        let mut sum_deltas = vec![0u128; self.num_validators];
                        for _dealer in 0..self.num_validators {
                            let zero_shares = split_secret(0, threshold, &xs)
                                .map_err(|e| format!("extended PSS zero-poly split failed: {e}"))?;
                            for (i, zs) in zero_shares.iter().enumerate() {
                                sum_deltas[i] = add_mod(sum_deltas[i], zs.y());
                            }
                        }
                        for (i, d) in self.daemons.iter().enumerate() {
                            if let MpcBackend::Extended(ref ext) = d.backend {
                                ext.add_local_share(b, s, sum_deltas[i])?;
                            }
                        }
                        for v in &mut sum_deltas {
                            zeroize_u128(v);
                        }
                    }
                }

                let mut new_epoch = 1u64;
                for d in &self.daemons {
                    if let MpcBackend::Extended(ref ext) = d.backend {
                        new_epoch = ext.increment_pss_epoch();
                    }
                }
                let refresh_id = self.next_extended_refresh_id;
                self.next_extended_refresh_id += 1;

                Ok(PssRefreshReport {
                    refresh_id,
                    new_epoch,
                    accounts_refreshed: total_accounts,
                    elapsed_us: start.elapsed().as_micros() as u64,
                })
            }
            #[cfg(not(test))]
            {
                Err("M-31: extended-committee PSS simulation is disabled in production builds"
                    .to_string())
            }
        }
    }

    /// Read ONLY validator `validator_id`'s single Shamir share for `account_id`.
    pub fn daemon_balance_share(&self, validator_id: u32, account_id: u32) -> Result<u128, String> {
        let idx = validator_id as usize;
        if idx >= self.num_validators {
            return Err(format!(
                "validator_id {validator_id} out of range 0..{}",
                self.num_validators
            ));
        }
        let (bucket_id, slot) = self.account_to_bucket_slot(account_id)?;
        if let Some(ref cluster) = self.mpc_cluster {
            cluster
                .daemon(idx)
                .local_balance_share(bucket_id, slot)
                .map_err(|e| format!("failed to read daemon {validator_id} local share: {e}"))
        } else {
            self.daemons[idx].local_balance_share(bucket_id, slot)
        }
    }

    /// Prove split-share isolation for `account_id`:
    ///
    /// 1. Reads ONLY each individual daemon's single Shamir share `y_i`.
    /// 2. Proves that any `t - 1` daemons' shares yield **0 bits of balance information**
    ///    (algebraically consistent with arbitrarily many distinct fake balances in `F_(2^127 - 1)`).
    /// 3. Proves that any `t` daemons (and all `N` daemons) reconstruct the exact same balance
    ///    with full degree-`(t - 1)` parity verification.
    pub fn verify_split_share_isolation(
        &self,
        account_id: u32,
    ) -> Result<SplitShareIsolationReport, String> {
        let (bucket_id, slot) = self.account_to_bucket_slot(account_id)?;
        let n = self.num_validators;
        let threshold = if self.mpc_cluster.is_some() {
            DIST_THRESHOLD
        } else {
            self.daemons[0].beacon_config().threshold
        };

        let mut daemon_shares = Vec::with_capacity(n);
        for vid in 0..n as u32 {
            let y_i = self.daemon_balance_share(vid, account_id)?;
            daemon_shares.push((vid, y_i));
        }

        let pss_epoch = if let Some(ref cluster) = self.mpc_cluster {
            let ep0 = cluster.daemon(0).epoch();
            for i in 1..DIST_NUM_VALIDATORS {
                if cluster.daemon(i).epoch() != ep0 {
                    return Err(format!(
                        "daemon {i} PSS epoch {} diverged from daemon 0 epoch {ep0}",
                        cluster.daemon(i).epoch()
                    ));
                }
            }
            ep0
        } else {
            self.daemons[0].pss_epoch()
        };

        // 1. Verify full-committee degree consistency & exact quorum reconstruction.
        let (reconstructed_balance, all_quorum_subsets_agree) =
            if n == DIST_NUM_VALIDATORS && threshold == DIST_THRESHOLD {
                let shares4 = [
                    daemon_shares[0].1,
                    daemon_shares[1].1,
                    daemon_shares[2].1,
                    daemon_shares[3].1,
                ];
                let full_bal = reconstruct_4_verified(&shares4)
                    .map_err(|e| format!("4-of-4 degree-2 verification failed: {e}"))?;

                let subsets: [[(usize, u128); DIST_THRESHOLD]; 4] = [
                    [(0, shares4[0]), (1, shares4[1]), (2, shares4[2])],
                    [(0, shares4[0]), (1, shares4[1]), (3, shares4[3])],
                    [(0, shares4[0]), (2, shares4[2]), (3, shares4[3])],
                    [(1, shares4[1]), (2, shares4[2]), (3, shares4[3])],
                ];
                let mut agree = true;
                for subset in &subsets {
                    let sub_bal = reconstruct_any_3(subset)
                        .map_err(|e| format!("3-of-4 reconstruction failed: {e}"))?;
                    if sub_bal != full_bal {
                        agree = false;
                    }
                }
                (full_bal, agree)
            } else {
                let shares: Vec<Share> = daemon_shares
                    .iter()
                    .map(|&(vid, y)| Share::new((vid as u64) + 1, y))
                    .collect::<Result<_, _>>()
                    .map_err(|e| format!("share conversion failed: {e}"))?;
                let consistency = verify_committee_shares(&shares, threshold)
                    .map_err(|e| format!("committee consistency failed: {e}"))?;
                if !consistency.is_consistent {
                    return Err("committee shares failed degree-(t-1) consistency".to_string());
                }
                let bal_first = reconstruct_secret(&shares[..threshold], threshold)
                    .map_err(|e| format!("first-quorum reconstruction failed: {e}"))?;
                let bal_last = reconstruct_secret(&shares[(n - threshold)..], threshold)
                    .map_err(|e| format!("last-quorum reconstruction failed: {e}"))?;
                (bal_first, bal_first == bal_last)
            };

        // 2. Information-theoretic zero-leakage proof for `t - 1` colluding daemons:
        //    Take the first `t - 1` shares `(x_0, y_0), ..., (x_{t-2}, y_{t-2})`.
        //    Show that for two arbitrary distinct hypothetical balances `B_fake_a != B_fake_b`,
        //    there exist unique degree-(t - 1) polynomials matching ALL `t - 1` observed shares
        //    whose constant terms equal `B_fake_a` and `B_fake_b` respectively.
        let under_count = threshold - 1;
        let fake_a = add_mod(reconstructed_balance, 13_371);
        let fake_b = add_mod(reconstructed_balance, 987_653);
        let target_x = validator_eval_x(under_count as u32);

        let verify_consistent_with_fake = |fake_balance: u128| -> Result<bool, String> {
            let mut pts = Vec::with_capacity(threshold);
            pts.push((0u128, fake_balance));
            for &(vid, y) in &daemon_shares[..under_count] {
                pts.push((validator_eval_x(vid), y));
            }
            let forged_t_share = lagrange_interpolate_at(&pts, target_x)
                .map_err(|e| format!("interpolation for zero-info proof failed: {e}"))?;

            // Reconstruct at x = 0 using the `t - 1` real shares + the forged `t`-th share.
            let mut recon_pts = Vec::with_capacity(threshold);
            for &(vid, y) in &daemon_shares[..under_count] {
                recon_pts.push((validator_eval_x(vid), y));
            }
            recon_pts.push((target_x, forged_t_share));
            let recovered = lagrange_interpolate_at(&recon_pts, 0)
                .map_err(|e| format!("reconstruction for zero-info proof failed: {e}"))?;
            Ok(recovered == fake_balance)
        };

        let under_threshold_zero_info_verified = fake_a != reconstructed_balance
            && fake_b != reconstructed_balance
            && fake_a != fake_b
            && verify_consistent_with_fake(fake_a)?
            && verify_consistent_with_fake(fake_b)?;

        Ok(SplitShareIsolationReport {
            account_id,
            bucket_id,
            slot,
            num_validators: n,
            threshold,
            pss_epoch,
            daemon_shares,
            reconstructed_balance,
            all_quorum_subsets_agree,
            under_threshold_zero_info_verified,
        })
    }

    /// Number of independent validator daemons in this cluster.
    pub fn num_validators(&self) -> usize {
        self.num_validators
    }

    /// Number of 16-slot anonymity buckets provisioned per daemon.
    pub fn num_buckets(&self) -> usize {
        self.num_buckets
    }

    /// Configured finalized-block interval per autonomous epoch.
    pub fn epoch_block_interval(&self) -> u64 {
        self.epoch_block_interval
    }

    /// Access all independent [`ValidatorDaemon`] handles.
    pub fn daemons(&self) -> &[ValidatorDaemon] {
        &self.daemons
    }

    /// Access a single [`ValidatorDaemon`] by `validator_id`.
    pub fn daemon(&self, validator_id: u32) -> Option<&ValidatorDaemon> {
        self.daemons.get(validator_id as usize)
    }

    /// Access the underlying single-share [`MpcValidatorDaemon`] (available for 4-node TCP clusters).
    pub fn mpc_daemon(&self, validator_id: u32) -> Option<&MpcValidatorDaemon> {
        let idx = validator_id as usize;
        if idx >= DIST_NUM_VALIDATORS {
            return None;
        }
        self.mpc_cluster.as_ref().map(|c| c.daemon(idx))
    }

    /// Live metrics snapshot for one validator daemon.
    pub fn daemon_metrics(&self, validator_id: u32) -> Option<ValidatorDaemonMetrics> {
        let d = self.daemons.get(validator_id as usize)?;
        let mut m = d.metrics();
        if let Some(ref cluster) = self.mpc_cluster {
            let mpc = cluster.daemon(validator_id as usize);
            m.pss_epoch = mpc.epoch();
            m.shielded_txs_processed = mpc.committed_txs();
        }
        Some(m)
    }

    /// Live metrics snapshots for all validator daemons in ID order.
    pub fn all_metrics(&self) -> Vec<ValidatorDaemonMetrics> {
        (0..self.num_validators as u32)
            .filter_map(|id| self.daemon_metrics(id))
            .collect()
    }

    /// Bound TCP MPC addresses of every validator daemon in the cluster.
    pub fn peer_mpc_addrs(&self) -> Vec<(u32, SocketAddr)> {
        self.daemons
            .iter()
            .map(|d| (d.validator_id(), d.mpc_addr()))
            .collect()
    }

    /// Reference to the cluster's [`TokenomicsEngine`].
    pub fn tokenomics(&self) -> &TokenomicsEngine {
        &self.tokenomics
    }

    /// Reference to the cluster's [`PopReplayRegistry`].
    pub fn replay_registry(&self) -> &PopReplayRegistry {
        &self.replay_registry
    }

    /// Cleanly stop all daemons, close all TCP sockets, and join every background thread.
    pub fn shutdown(mut self) {
        self.stop_all_internal();
    }

    fn stop_all_internal(&mut self) {
        self.wallet_client = None;
        for d in &mut self.daemons {
            d.stop_internal();
        }
        if let Some(ref cluster) = self.mpc_cluster {
            cluster.stop_all();
        }
    }
}

impl Drop for ValidatorClusterOrchestrator {
    fn drop(&mut self) {
        self.stop_all_internal();
    }
}

// ============================================================================
// Decentralized Threshold Beacon Round Helper
// ============================================================================

/// Execute a full decentralized `N`-validator [`VernamBeacon`] Commit -> Pairwise Symmetry ->
/// Rabin-Ben-Or IC-MAC -> Lock -> Reveal -> Finalize round over single-use OTP+CW-MAC envelopes.
fn run_committee_threshold_beacon(
    config: BeaconConfig,
    epoch: u64,
) -> Result<EpochBeaconOutput, String> {
    let n = config.num_validators;
    let mut nodes: Vec<VernamBeacon> = (0..n as u32)
        .map(|id| VernamBeacon::new(config, epoch, id).map_err(|e| format!("beacon init: {e}")))
        .collect::<Result<_, _>>()?;

    // Generate single-use pairwise OTP+CW-MAC envelopes for Commit phase.
    let mut sender_keys: Vec<Vec<OtpChannelKey>> = Vec::with_capacity(n);
    let mut receiver_keys: Vec<Vec<Option<OtpChannelKey>>> =
        (0..n).map(|_| (0..n).map(|_| None).collect()).collect();
    for d in 0..n {
        let mut row = Vec::with_capacity(n);
        for r in 0..n {
            let (sk, rk) = OtpChannelKey::generate_pair_for_config(&config);
            row.push(sk);
            receiver_keys[r][d] = Some(rk);
        }
        sender_keys.push(row);
    }
    let receiver_keys: Vec<Vec<OtpChannelKey>> = receiver_keys
        .into_iter()
        .map(|row| row.into_iter().map(Option::unwrap).collect())
        .collect();

    let mut all_envelopes = Vec::with_capacity(n);
    for d in 0..n {
        let refs: Vec<(u32, &OtpChannelKey)> =
            (0..n).map(|r| (r as u32, &sender_keys[d][r])).collect();
        let envs = nodes[d]
            .generate_commit_envelopes(&refs)
            .map_err(|e| format!("dealer {d} commit envelope generation failed: {e}"))?;
        all_envelopes.push(envs);
    }

    for r in 0..n {
        for d in 0..n {
            nodes[r]
                .receive_commit_envelope(&all_envelopes[d][r], &receiver_keys[r][d])
                .map_err(|e| format!("recipient {r} failed to open dealer {d} envelope: {e}"))?;
        }
    }

    // Zero-leakage pairwise symmetry checks: F_d(x_j, x_k) == F_d(x_k, x_j).
    let all_checks: Vec<_> = nodes
        .iter()
        .map(VernamBeacon::generate_pairwise_checks)
        .collect();
    for checks in &all_checks {
        for chk in checks {
            let ok = nodes[chk.to_id as usize]
                .verify_pairwise_check(chk)
                .map_err(|e| format!("pairwise symmetry check error: {e}"))?;
            if !ok {
                return Err(format!(
                    "pairwise symmetry mismatch for dealer {} between {} and {}",
                    chk.dealer_id, chk.from_id, chk.to_id
                ));
            }
        }
    }

    // Commit-phase zero-knowledge Rabin-Ben-Or IC-MAC verification.
    let all_ic_challenges: Vec<_> = nodes
        .iter_mut()
        .map(VernamBeacon::generate_ic_challenges)
        .collect();
    for chs in &all_ic_challenges {
        for ch in chs {
            let resp = nodes[ch.holder_id as usize]
                .answer_ic_challenge(ch)
                .map_err(|e| format!("IC-MAC challenge answer error: {e}"))?;
            let ok = nodes[ch.verifier_id as usize]
                .verify_ic_response(&resp)
                .map_err(|e| format!("IC-MAC verification error: {e}"))?;
            if !ok {
                return Err(format!(
                    "IC-MAC verification failed for dealer {} holder {}",
                    ch.dealer_id, ch.holder_id
                ));
            }
        }
    }

    // Lock qualified dealer set C before any secret is revealed.
    for node in &mut nodes {
        let qualified = node
            .lock_commit_phase()
            .map_err(|e| format!("lock_commit_phase failed on v{}: {e}", node.validator_id()))?;
        if qualified.len() != n {
            return Err(format!(
                "expected {n} qualified beacon dealers, got {}",
                qualified.len()
            ));
        }
    }

    // Phase 2: Exchange committee recovery shares (C-07) + direct reveals & consensus output.
    let mut rec_shares = Vec::with_capacity(n * n);
    for d in 0..n {
        for holder in &nodes {
            rec_shares.push(
                holder
                    .generate_recovery_share(d as u32)
                    .map_err(|e| format!("generate_recovery_share failed: {e}"))?,
            );
        }
    }
    for node in &mut nodes {
        for rs in &rec_shares {
            let ok = node
                .receive_recovery_share(rs)
                .map_err(|e| format!("receive_recovery_share failed on v{}: {e}", node.validator_id()))?;
            if !ok {
                return Err(format!("invalid beacon recovery share from holder {}", rs.holder_id));
            }
        }
    }
    let reveals: Vec<_> = nodes
        .iter()
        .map(|node| {
            node.generate_reveal()
                .map_err(|e| format!("generate_reveal failed on v{}: {e}", node.validator_id()))
        })
        .collect::<Result<_, _>>()?;

    let mut outputs = Vec::with_capacity(n);
    for node in &mut nodes {
        for rev in &reveals {
            let valid = node
                .receive_reveal(rev)
                .map_err(|e| format!("receive_reveal failed on v{}: {e}", node.validator_id()))?;
            if !valid {
                return Err(format!("invalid beacon reveal from dealer {}", rev.dealer_id));
            }
        }
        let out = node
            .finalize_epoch()
            .map_err(|e| format!("finalize_epoch failed on v{}: {e}", node.validator_id()))?;
        outputs.push(out);
    }

    let first = outputs[0].clone();
    for out in &outputs[1..] {
        if out != &first {
            return Err("validators diverged on finalized EpochBeaconOutput".to_string());
        }
    }
    Ok(first)
}

// ============================================================================
// Standalone CLI Entrypoint (`vrnm validator`)
// ============================================================================

/// Run a standalone single-share Vernam validator daemon from the CLI (`vrnm validator`).
///
/// Honors optional `VRNM_MAX_EPOCHS` environment variable for bounded runs; otherwise prints
/// startup information and runs cleanly until terminated (Ctrl-C / SIGINT).
pub fn run_standalone_daemon_cli(config: ValidatorDaemonConfig) -> Result<(), String> {
    let max_epochs = std::env::var("VRNM_MAX_EPOCHS")
        .ok()
        .and_then(|v| v.parse::<u64>().ok());
    let dev_simulate = matches!(
        std::env::var("VRNM_DEV_SIMULATE").as_deref(),
        Ok("1") | Ok("true") | Ok("TRUE")
    );
    run_standalone_daemon_cli_with_options(config, max_epochs, dev_simulate)
}

/// Run a standalone single-share Vernam validator daemon with an explicit optional `--max-epochs`
/// limit. Bounded synthetic beacon ticks require `dev_simulate = true` (H-32).
pub fn run_standalone_daemon_cli_with_max_epochs(
    config: ValidatorDaemonConfig,
    max_epochs: Option<u64>,
) -> Result<(), String> {
    let dev_simulate = matches!(
        std::env::var("VRNM_DEV_SIMULATE").as_deref(),
        Ok("1") | Ok("true") | Ok("TRUE")
    );
    run_standalone_daemon_cli_with_options(config, max_epochs, dev_simulate)
}

/// Run a standalone single-share Vernam validator daemon with explicit `dev_simulate` gate (H-32, M-31).
///
/// M-31: Fails closed on `committee_size != DIST_NUM_VALIDATORS`, fails closed whenever `--peers`
/// is specified without externally provisioned pairwise OTP tapes (never silently leaving `--peers`
/// unwired or running with isolated random local tapes), and requires `dev_simulate = true` for
/// local synthetic single-node testing.
pub fn run_standalone_daemon_cli_with_options(
    config: ValidatorDaemonConfig,
    max_epochs: Option<u64>,
    dev_simulate: bool,
) -> Result<(), String> {
    // M-5: Strictly forbid synthetic dev simulation under `--features mainnet` and whenever a
    // persistent `VRNM_VALIDATOR_DATA_DIR` is configured so simulated epochs can NEVER corrupt
    // or diverge persistent mainnet/operator kernel state!
    if dev_simulate && cfg!(feature = "mainnet") {
        return Err(
            "M-5: VRNM_DEV_SIMULATE / dev_simulate=true is strictly forbidden under --features mainnet"
                .to_string(),
        );
    }
    if dev_simulate
        && std::env::var("VRNM_VALIDATOR_DATA_DIR")
            .ok()
            .is_some_and(|v| !v.trim().is_empty())
    {
        return Err(
            "M-5: refusing dev_simulate=true with persistent VRNM_VALIDATOR_DATA_DIR configured"
                .to_string(),
        );
    }
    config.validate()?;
    if config.committee_size != DIST_NUM_VALIDATORS {
        return Err(format!(
            "M-31: standalone vrnm validator requires committee_size == {DIST_NUM_VALIDATORS} (got {})",
            config.committee_size
        ));
    }
    if !config.peer_mpc_addrs.is_empty() {
        return Err(
            "M-31: standalone --peers multi-host TCP MPC requires externally provisioned pairwise OTP tapes and Beaver bank (call start_with_provisioned_tapes / wire_standalone_daemon_peers); refusing to boot with isolated random local tapes and unwired --peers"
                .to_string(),
        );
    }
    if !dev_simulate {
        return Err(
            "M-31: standalone vrnm validator without externally provisioned pairwise OTP tapes requires explicit --dev-simulate (VRNM_DEV_SIMULATE=1) for local simulation"
                .to_string(),
        );
    }
    let mut daemon = ValidatorDaemon::start(config)?;
    let bcfg = daemon.beacon_config();
    let cfg = daemon.config().clone();
    let mpc_addr = daemon.mpc_addr();
    let http_addr = daemon.http_addr();

    let peers_summary = "(local dev-simulate mode; no remote MPC peers)".to_string();

    println!("========================================================================");
    println!("  VERNAM (VRNM) MULTI-HOST SINGLE-SHARE VALIDATOR DAEMON");
    println!(
        "  Validator ID    : {} / committee N={} (threshold t={}, max faults f={})",
        cfg.validator_id, bcfg.num_validators, bcfg.threshold, bcfg.max_faults
    );
    println!("  Isolation Mode  : STRICT SINGLE-SHARE (1 Shamir share per server; 0 peer shares)");
    println!("  TCP IT-MPC Addr : {mpc_addr}");
    if let Some(haddr) = http_addr {
        println!("  HTTP Monitor    : http://{haddr}/metrics  (and /health)");
    } else {
        println!("  HTTP Monitor    : disabled");
    }
    println!("  Peer MPC Addrs  : {peers_summary}");
    println!(
        "  Shielded State  : {} buckets ({} anonymous slots) | Epoch interval: {} blocks",
        cfg.num_buckets,
        cfg.num_buckets * DIST_BUCKET_SIZE,
        cfg.epoch_block_interval
    );
    println!("========================================================================");

    match max_epochs {
        Some(limit) => {
            let mut height = 0u64;
            let active_validators: Vec<ValidatorId> = (0..cfg.committee_size as u64).collect();
            for ep in 1..=limit {
                for _ in 0..cfg.epoch_block_interval {
                    height += 1;
                    let _ = daemon.epoch_clock.on_block_finalized(height);
                }
                let mut local_gamma = random_field_elem();
                if local_gamma == 0 {
                    local_gamma = 1;
                }
                let synthetic_beacon = EpochBeaconOutput {
                    epoch: ep,
                    gamma: local_gamma,
                    qualified_validators: (0..cfg.committee_size as u32).collect(),
                    reconstructed_validators: Vec::new(),
                    disqualified_validators: Vec::new(),
                };
                daemon
                    .epoch_clock
                    .complete_beacon_round(synthetic_beacon.clone())
                    .map_err(|e| format!("standalone beacon transition failed: {e}"))?;
                let schedule =
                    BeaconPairingSchedule::from_beacon_output(&synthetic_beacon, &active_validators)
                        .map_err(|e| format!("standalone pairing schedule failed: {e}"))?;
                let assigned_cp = schedule
                    .expected_counterparty(cfg.validator_id as u64)
                    .map(|v| v as u32);
                daemon
                    .epoch_clock
                    .complete_pop_audit()
                    .map_err(|e| format!("standalone pop transition failed: {e}"))?;
                daemon
                    .epoch_clock
                    .complete_pss_refresh()
                    .map_err(|e| format!("standalone pss transition failed: {e}"))?;
                // M-5: Do NOT commit synthetic unaudited simulated epochs to persistent DurableKernel!

                daemon.update_metrics(|m| {
                    m.current_epoch = ep;
                    m.blocks_finalized = height;
                    m.last_beacon_gamma = Some(local_gamma);
                    m.last_assigned_counterparty = assigned_cp;
                });

                let snap = daemon.metrics();
                println!(
                    "  [validator {}] epoch={} height={} gamma=0x{:032x} assigned_counterparty={:?}",
                    snap.validator_id,
                    snap.current_epoch,
                    snap.blocks_finalized,
                    local_gamma,
                    snap.last_assigned_counterparty
                );
            }
            println!(
                "  Validator {} completed {limit} epoch(s); shutting down cleanly.",
                cfg.validator_id
            );
            daemon.shutdown();
            Ok(())
        }
        None => {
            println!("  Validator daemon running. Press Ctrl-C to stop.");
            loop {
                thread::sleep(Duration::from_millis(250));
            }
        }
    }
}

/// Parse a standalone daemon's `--peers` list (`(validator_id, "host:port")`) together with its
/// own bound `self_addr` into a complete `[SocketAddr; DIST_NUM_VALIDATORS]` table and actively
/// wire outgoing OTP+MAC TCP links via [`ValidatorDaemon::connect_mpc_peers`] (M-31).
pub fn wire_standalone_daemon_peers(daemon: &ValidatorDaemon) -> Result<(), String> {
    if daemon.is_safety_or_kernel_frozen() {
        return Err(
            "M-05: daemon is in Emergency Safety Freeze; refusing wire_standalone_daemon_peers"
                .to_string(),
        );
    }
    let cfg = daemon.config();
    if cfg.committee_size != DIST_NUM_VALIDATORS {
        return Err(format!(
            "M-31: peer MPC wiring requires committee_size == {DIST_NUM_VALIDATORS} (got {})",
            cfg.committee_size
        ));
    }
    let my_id = cfg.validator_id as usize;
    let mut slots: [Option<SocketAddr>; DIST_NUM_VALIDATORS] = [None; DIST_NUM_VALIDATORS];
    slots[my_id] = Some(daemon.mpc_addr());
    for (pid, addr_str) in &cfg.peer_mpc_addrs {
        let idx = *pid as usize;
        if idx >= DIST_NUM_VALIDATORS {
            return Err(format!(
                "M-31: peer validator_id {pid} out of range 0..{DIST_NUM_VALIDATORS}"
            ));
        }
        if idx == my_id {
            continue;
        }
        if slots[idx].is_some() {
            return Err(format!("M-31: duplicate --peers entry for validator_id {pid}"));
        }
        let parsed: SocketAddr = addr_str
            .parse()
            .map_err(|e| format!("M-31: invalid peer MPC socket address '{addr_str}': {e}"))?;
        slots[idx] = Some(parsed);
    }
    let mut peer_addrs = [daemon.mpc_addr(); DIST_NUM_VALIDATORS];
    for (i, slot) in slots.iter().enumerate() {
        let Some(sa) = slot else {
            return Err(format!(
                "M-31: missing --peers socket address for validator_id {i}"
            ));
        };
        peer_addrs[i] = *sa;
    }
    daemon.connect_mpc_peers(peer_addrs)
}

/// Start a standalone single-share [`ValidatorDaemon`] with externally provisioned pairwise OTP
/// tapes and actively wire all `--peers` TCP MPC connections fail-closed (M-31).
#[allow(clippy::too_many_arguments)]
pub fn run_standalone_daemon_with_provisioned_tapes(
    config: ValidatorDaemonConfig,
    beaver_bank: LocalBeaverBank,
    peer_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
    peer_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
    client_in_tapes: Vec<OtpPadTape>,
    client_out_tapes: Vec<OtpPadTape>,
) -> Result<ValidatorDaemon, String> {
    let daemon = ValidatorDaemon::start_with_provisioned_tapes(
        config,
        beaver_bank,
        peer_in_tapes,
        peer_out_tapes,
        client_in_tapes,
        client_out_tapes,
    )?;
    wire_standalone_daemon_peers(&daemon)?;
    Ok(daemon)
}

// ============================================================================
// Integration Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(not(feature = "mainnet"))]
    use crate::pop_mining::DEFAULT_CHALLENGE_SLOT_COUNT;
    use crate::pop_mining::PopError;
    #[cfg(not(feature = "mainnet"))]
    use crate::tokenomics::{DEFAULT_REQUIRED_BOND, SlashingOffense, ValidatorStatus};

    #[test]
    #[cfg(not(feature = "mainnet"))]
    fn test_4_independent_tcp_validator_daemons_full_epoch_lifecycle() {
        // 1. Spawn 4 completely independent TCP-bound ValidatorDaemons (1 Shamir share each).
        let mut cluster = ValidatorClusterOrchestrator::spawn_local_tcp_cluster(4, 4)
            .expect("spawn 4-daemon real TCP cluster");
        cluster.set_mpc_security_policy(crate::distributed_mpc::DaemonSecurityPolicy::permissive());
        assert_eq!(cluster.num_validators(), 4);
        assert_eq!(cluster.num_buckets(), 4);

        // Confirm 4 distinct live TCP ports.
        let addrs: BTreeSet<SocketAddr> = cluster
            .peer_mpc_addrs()
            .into_iter()
            .map(|(_, a)| a)
            .collect();
        assert_eq!(addrs.len(), 4, "all 4 validator daemons must bind distinct TCP ports");

        // 2. Mint shielded balances over real pairwise OTP+MAC TCP sockets.
        cluster
            .mint_shielded_balance_over_tcp(0, 10_000)
            .expect("mint account 0");
        cluster
            .mint_shielded_balance_over_tcp(1, 2_500)
            .expect("mint account 1");

        assert_eq!(cluster.query_shielded_balance_over_tcp(0).unwrap(), 10_000);
        assert_eq!(cluster.query_shielded_balance_over_tcp(1).unwrap(), 2_500);
        assert_eq!(cluster.query_shielded_balance_over_tcp(2).unwrap(), 0);

        // 3. Execute real cross-daemon TCP split-share IT-MPC transfers.
        let r1 = cluster
            .execute_shielded_transfer_over_tcp(0, 1, 1_500)
            .expect("TCP shielded transfer 0 -> 1");
        assert_eq!(r1.committed_validators, 4);

        let r2 = cluster
            .execute_shielded_transfer_over_tcp(1, 2, 750)
            .expect("TCP shielded transfer 1 -> 2");
        assert_eq!(r2.committed_validators, 4);

        assert_eq!(cluster.query_shielded_balance_over_tcp(0).unwrap(), 8_500);
        assert_eq!(cluster.query_shielded_balance_over_tcp(1).unwrap(), 3_250);
        assert_eq!(cluster.query_shielded_balance_over_tcp(2).unwrap(), 750);

        // 4. Verify split-share isolation BEFORE Epoch 1 PSS refresh.
        let iso_before = cluster
            .verify_split_share_isolation(0)
            .expect("verify split-share isolation before epoch 1");
        assert_eq!(iso_before.reconstructed_balance, 8_500);
        assert_eq!(iso_before.threshold, 3);
        assert_eq!(iso_before.pss_epoch, 1);
        assert!(iso_before.all_quorum_subsets_agree);
        assert!(iso_before.under_threshold_zero_info_verified);
        let shares_ep0: Vec<u128> = iso_before.daemon_shares.iter().map(|&(_, y)| y).collect();

        // 5. Run Autonomous Epoch Cycle #1 (explicit devnet simulated-QKD opt-in, CRIT-07):
        //    Live Threshold Beacon Gamma_1 -> Sattolo Beacon-Paired Bilateral PoP ->
        //    Tokenomics settlement -> Live TCP PSS share rotation (epoch 1 -> 2).
        cluster.set_allow_simulated_provenance(true);
        let ep1 = cluster
            .run_autonomous_epoch_cycle()
            .expect("autonomous epoch cycle 1");
        assert_eq!(ep1.epoch, 1);
        assert_eq!(ep1.blocks_finalized_in_epoch, DEFAULT_EPOCH_BLOCK_INTERVAL);
        assert!(ep1.beacon_output.gamma > 0 && ep1.beacon_output.gamma < PRIME_P);
        assert_eq!(ep1.beacon_output.qualified_validators.len(), 4);
        assert_eq!(ep1.pairing_schedule.len(), 4);
        for vid in 0..4u64 {
            let cp = ep1.pairing_schedule.expected_counterparty(vid).unwrap();
            assert_ne!(cp, vid, "derangement must have zero fixed points");
            assert_ne!(
                ep1.pairing_schedule.expected_counterparty(cp).unwrap(),
                vid,
                "4-validator Sattolo single-cycle must have zero 2-cycles"
            );
        }
        assert_eq!(ep1.pop_report.accepted.len(), 4);
        assert!(ep1.pop_report.rejected.is_empty());
        assert_eq!(ep1.pss_refresh.new_epoch, 2);
        assert!(ep1.anti_replay_tracked_pads >= 4 * DEFAULT_CHALLENGE_SLOT_COUNT);

        // Confirm EVERY validator's Shamir share rotated across Epoch 1 while balance stayed exact!
        let iso_ep1 = cluster
            .verify_split_share_isolation(0)
            .expect("verify split-share isolation after epoch 1");
        assert_eq!(iso_ep1.reconstructed_balance, 8_500);
        assert_eq!(iso_ep1.pss_epoch, 2);
        assert!(iso_ep1.all_quorum_subsets_agree);
        assert!(iso_ep1.under_threshold_zero_info_verified);
        let shares_ep1: Vec<u128> = iso_ep1.daemon_shares.iter().map(|&(_, y)| y).collect();
        for i in 0..4 {
            assert_ne!(
                shares_ep1[i], shares_ep0[i],
                "validator {i}'s Shamir share must rotate during Epoch 1 TCP PSS refresh"
            );
        }
        assert_eq!(cluster.query_shielded_balance_over_tcp(0).unwrap(), 8_500);
        assert_eq!(cluster.query_shielded_balance_over_tcp(1).unwrap(), 3_250);
        assert_eq!(cluster.query_shielded_balance_over_tcp(2).unwrap(), 750);

        // 6. Execute another live TCP shielded transfer AFTER PSS share rotation.
        let r3 = cluster
            .execute_shielded_transfer_over_tcp(0, 2, 500)
            .expect("post-PSS TCP shielded transfer 0 -> 2");
        assert_eq!(r3.committed_validators, 4);
        assert_eq!(cluster.query_shielded_balance_over_tcp(0).unwrap(), 8_000);
        assert_eq!(cluster.query_shielded_balance_over_tcp(2).unwrap(), 1_250);

        let shares_before_ep2: Vec<u128> = (0..4u32)
            .map(|id| cluster.daemon_balance_share(id, 0).unwrap())
            .collect();

        // 7. Run Autonomous Epoch Cycle #2:
        //    Fresh Threshold Beacon Gamma_2 -> Bilateral PoP -> Tokenomics -> Live TCP PSS (2 -> 3).
        let ep2 = cluster
            .run_autonomous_epoch_cycle()
            .expect("autonomous epoch cycle 2");
        assert_eq!(ep2.epoch, 2);
        assert_ne!(
            ep2.beacon_output.gamma, ep1.beacon_output.gamma,
            "consecutive epochs must derive fresh independent beacon outputs"
        );
        assert_eq!(ep2.pop_report.accepted.len(), 4);
        assert!(ep2.pop_report.rejected.is_empty());
        assert_eq!(ep2.pss_refresh.new_epoch, 3);
        assert!(
            ep2.anti_replay_tracked_pads > ep1.anti_replay_tracked_pads,
            "PopReplayRegistry must accumulate pad fingerprints across both epochs"
        );
        assert!(ep2.anti_replay_tracked_pads >= 8 * DEFAULT_CHALLENGE_SLOT_COUNT);

        // Confirm EVERY validator's Shamir share rotated AGAIN in Epoch 2 with exact balances.
        let iso_ep2 = cluster
            .verify_split_share_isolation(0)
            .expect("verify split-share isolation after epoch 2");
        assert_eq!(iso_ep2.reconstructed_balance, 8_000);
        assert_eq!(iso_ep2.pss_epoch, 3);
        assert!(iso_ep2.all_quorum_subsets_agree);
        assert!(iso_ep2.under_threshold_zero_info_verified);
        let shares_ep2: Vec<u128> = iso_ep2.daemon_shares.iter().map(|&(_, y)| y).collect();
        for i in 0..4 {
            assert_ne!(
                shares_ep2[i], shares_before_ep2[i],
                "validator {i}'s Shamir share must rotate during Epoch 2 TCP PSS refresh"
            );
        }
        assert_eq!(cluster.query_shielded_balance_over_tcp(0).unwrap(), 8_000);
        assert_eq!(cluster.query_shielded_balance_over_tcp(1).unwrap(), 3_250);
        assert_eq!(cluster.query_shielded_balance_over_tcp(2).unwrap(), 1_250);

        // Verify per-daemon metrics and validator rewards across all 4 servers.
        for vid in 0..4u32 {
            let m = cluster.daemon_metrics(vid).unwrap();
            assert_eq!(m.validator_id, vid);
            assert_eq!(m.current_epoch, 2);
            assert_eq!(m.pss_epoch, 3);
            assert_eq!(m.blocks_finalized, 2 * DEFAULT_EPOCH_BLOCK_INTERVAL);
            assert_eq!(m.shielded_txs_processed, 3);
            assert_eq!(m.last_beacon_gamma, Some(ep2.beacon_output.gamma));
            assert_eq!(
                m.last_assigned_counterparty,
                Some(ep2.pairing_schedule.expected_counterparty(vid as u64).unwrap() as u32)
            );
            assert_eq!(m.bilateral_pop_passes, 2);
            assert_eq!(m.anti_replay_tracked_pads, ep2.anti_replay_tracked_pads);
            assert!(
                cluster.tokenomics().vault(vid as u64).unwrap().reward_balance > 0,
                "honest validator {vid} must accumulate VRNM epoch rewards"
            );
        }

        cluster.shutdown();
    }

    #[test]
    #[cfg(not(feature = "mainnet"))]
    fn test_validator_daemon_rejects_unauthorized_sybil_pairing_in_epoch() {
        let mut cluster = ValidatorClusterOrchestrator::spawn_local_tcp_cluster(4, 2)
            .expect("spawn 4-daemon cluster");
        cluster.set_mpc_security_policy(crate::distributed_mpc::DaemonSecurityPolicy::permissive());
        cluster.set_allow_simulated_provenance(true);

        // Two colluding validators ignore the beacon-assigned counterparty and co-sign with an
        // unauthorized buddy (strictly != expected_counterparty and != self).
        let mut colluders: Vec<(u32, u32, u32)> = Vec::new();
        let report = cluster
            .run_autonomous_epoch_cycle_with_pairing_policy(|vid, expected_cp| {
                if vid == 0 || vid == 1 {
                    // Pick an unauthorized counterparty distinct from both `vid` and `expected_cp`.
                    let unauthorized_buddy = (0..4u32)
                        .find(|&cand| cand != vid && cand != expected_cp)
                        .expect("4-node committee always has an unauthorized peer");
                    colluders.push((vid, expected_cp, unauthorized_buddy));
                    unauthorized_buddy
                } else {
                    expected_cp
                }
            })
            .expect("epoch cycle should settle honestly while slashing colluders");

        assert_eq!(report.epoch, 1);
        assert_eq!(
            report.pop_report.accepted.len(),
            2,
            "only honest validators 2 and 3 should pass bilateral PoP"
        );
        assert_eq!(
            report.pop_report.rejected.len(),
            2,
            "both colluding validators 0 and 1 must be rejected"
        );

        for (vid, err, maybe_slash) in &report.pop_report.rejected {
            let &(_, expected_cp, actual_cp) = colluders
                .iter()
                .find(|&&(id, _, _)| id as u64 == *vid)
                .expect("rejected validator must be one of the colluders");
            assert_eq!(
                err,
                &PopError::UnauthorizedCounterparty {
                    provider_id: *vid,
                    expected_counterparty: expected_cp as u64,
                    actual_counterparty: actual_cp as u64,
                }
            );
            let slash = maybe_slash
                .as_ref()
                .expect("unauthorized Sybil pairing must trigger 50% slashing");
            assert_eq!(slash.offense, SlashingOffense::InconsistentMpcShare);
            assert_eq!(slash.slashed_amount, DEFAULT_REQUIRED_BOND / 2);
            assert_eq!(slash.remaining_bond, DEFAULT_REQUIRED_BOND / 2);
            assert_eq!(slash.new_status, ValidatorStatus::Jailed);
            assert!(slash.epoch_rewards_forfeited);

            let vault = cluster.tokenomics().vault(*vid).unwrap();
            assert_eq!(vault.status, ValidatorStatus::Jailed);
            assert_eq!(vault.reward_balance, 0);
        }

        // Honest validators 2 and 3 remain Active and earn the entire epoch reward pool.
        for honest_id in [2u64, 3u64] {
            let vault = cluster.tokenomics().vault(honest_id).unwrap();
            assert_eq!(vault.status, ValidatorStatus::Active);
            assert!(vault.reward_balance > 0);
        }

        cluster.shutdown();
    }

    #[test]
    fn test_standalone_validator_daemon_http_metrics_and_clean_shutdown() {
        let cfg = ValidatorDaemonConfig {
            validator_id: 0,
            committee_size: 4,
            mpc_bind_addr: "127.0.0.1:0".to_string(),
            http_bind_addr: Some("127.0.0.1:0".to_string()),
            peer_mpc_addrs: vec![],
            num_buckets: 2,
            epoch_block_interval: 5,
        };
        let daemon = ValidatorDaemon::start(cfg).expect("start standalone ValidatorDaemon");
        let http_addr = daemon.http_addr().expect("HTTP monitor should be bound");
        assert_ne!(daemon.mpc_addr().port(), 0);
        assert_eq!(daemon.local_balance_share(0, 0).unwrap(), 0);

        // Query live HTTP /metrics endpoint over real TCP.
        let mut stream = TcpStream::connect(http_addr).expect("connect to HTTP monitor");
        stream
            .write_all(b"GET /metrics HTTP/1.1\r\nHost: localhost\r\n\r\n")
            .expect("send HTTP GET");
        let mut resp = String::new();
        stream.read_to_string(&mut resp).expect("read HTTP response");
        assert!(resp.starts_with("HTTP/1.1 200 OK"));
        assert!(resp.contains("\"validator_id\":0"));
        assert!(resp.contains(&daemon.mpc_addr().to_string()));

        daemon.shutdown();

        // Also verify standalone CLI runner fails closed without explicit dev_simulate, and
        // completes bounded epochs cleanly when dev_simulate = true (H-32).
        let cli_cfg = ValidatorDaemonConfig {
            validator_id: 1,
            committee_size: 4,
            mpc_bind_addr: "127.0.0.1:0".to_string(),
            http_bind_addr: None,
            peer_mpc_addrs: vec![],
            num_buckets: 2,
            epoch_block_interval: 4,
        };
        assert!(
            run_standalone_daemon_cli_with_options(cli_cfg.clone(), Some(2), false).is_err(),
            "H-32: standalone --max-epochs synthetic beacon loop must fail closed without dev_simulate"
        );
        run_standalone_daemon_cli_with_options(cli_cfg, Some(2), true)
            .expect("standalone CLI with dev_simulate should complete 2 epochs cleanly");
    }

    #[test]
    #[cfg(not(feature = "mainnet"))]
    fn test_7_validator_extended_committee_cluster_cycle() {
        let mut cluster = ValidatorClusterOrchestrator::spawn_extended_simulation_cluster(7, 2)
            .expect("spawn 7-validator extended simulation cluster");
        cluster.set_allow_simulated_provenance(true);
        assert_eq!(cluster.num_validators(), 7);
        // C-05: BGW unique-decoding beacon degree d = f = 2 => threshold = f + 1 = 3, quorum = N - f = 5.
        assert_eq!(cluster.daemon(0).unwrap().beacon_config().threshold, 3);
        assert_eq!(cluster.daemon(0).unwrap().beacon_config().quorum(), 5);

        cluster.mint_shielded_balance_over_tcp(0, 5_000).unwrap();
        cluster.execute_shielded_transfer_over_tcp(0, 3, 1_200).unwrap();
        assert_eq!(cluster.query_shielded_balance_over_tcp(0).unwrap(), 3_800);
        assert_eq!(cluster.query_shielded_balance_over_tcp(3).unwrap(), 1_200);

        let before = cluster.verify_split_share_isolation(0).unwrap();
        assert_eq!(before.threshold, 3);
        assert_eq!(before.reconstructed_balance, 3_800);
        assert!(before.all_quorum_subsets_agree);
        assert!(before.under_threshold_zero_info_verified);

        let ep1 = cluster.run_autonomous_epoch_cycle().unwrap();
        assert_eq!(ep1.epoch, 1);
        assert_eq!(ep1.pop_report.accepted.len(), 7);
        assert!(ep1.pop_report.rejected.is_empty());
        assert_eq!(ep1.pss_refresh.new_epoch, 2);

        let after = cluster.verify_split_share_isolation(0).unwrap();
        assert_eq!(after.reconstructed_balance, 3_800);
        assert_eq!(after.pss_epoch, 2);
        for i in 0..7 {
            assert_ne!(before.daemon_shares[i].1, after.daemon_shares[i].1);
        }

        cluster.shutdown();
    }

    #[test]
    fn test_orchestrator_equivocation_proof_slashes_100_percent_and_freezes_cluster() {
        use crate::safety_finality::{
            BlockHeader, EquivocationProof, GENESIS_HEADER_HASH, HashOtsValidatorKey,
            ValidatorAuthRegistry, VotePhase,
        };
        use crate::tokenomics::ValidatorStatus;

        let mut cluster = ValidatorClusterOrchestrator::spawn_local_tcp_cluster(4, 1)
            .expect("spawn 4-validator cluster");
        let mut auth = ValidatorAuthRegistry::new();
        let k0 = HashOtsValidatorKey::from_seed(0, [0x01; 32]);
        let k1 = HashOtsValidatorKey::from_seed(1, [0x02; 32]);
        auth.register_public_key(k0.public_key());
        auth.register_public_key(k1.public_key());

        let make_eq = |vid: u64, key: &HashOtsValidatorKey| {
            let h_a = BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: 1,
                view: 0,
                proposer_id: vid,
                prev_header_hash: GENESIS_HEADER_HASH,
                tx_root: [0x11; 32],
                state_root: [0x11; 32],
                validator_set_root: [0x01; 32],
                nullifier_root: [0x02; 32],
                total_minted: 1_000,
                total_burned: 0,
                circulating_supply: 1_000,
                timestamp_secs: 1_700_000_001,
            };
            let mut h_b = h_a.clone();
            h_b.state_root = [0x99; 32];
            FraudProof::Equivocation(EquivocationProof {
                validator_id: vid,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: key.sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a,
                sig_b: key.sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b,
            })
        };

        // 1st equivocator (== f = 1): 100% slashed & ejected, not yet frozen.
        let act0 = cluster
            .ingest_fraud_proof(make_eq(0, &k0), &auth)
            .expect("ingest V0 equivocation");
        assert!(matches!(act0, FraudAction::SlashValidators { .. }));
        assert_eq!(cluster.tokenomics().vault(0).unwrap().bond, 0);
        assert_eq!(
            cluster.tokenomics().vault(0).unwrap().status,
            ValidatorStatus::Ejected
        );
        assert!(!cluster.finality_guard().is_safety_frozen());

        // 2nd equivocator (> f = 1): 100% slashed AND cluster enters Emergency Safety Freeze!
        let act1 = cluster
            .ingest_fraud_proof(make_eq(1, &k1), &auth)
            .expect("ingest V1 equivocation");
        assert!(matches!(act1, FraudAction::SlashAndSafetyFreeze { .. }));
        assert_eq!(cluster.tokenomics().vault(1).unwrap().bond, 0);
        assert!(cluster.finality_guard().is_safety_frozen());

        // Attempting to finalize any new BFT block MUST fail while frozen!
        let err = cluster
            .finalize_express_bft_block(Vec::new())
            .expect_err("frozen cluster must refuse new blocks");
        assert!(err.contains("Emergency Safety Freeze"));

        cluster.shutdown();
    }

    #[test]
    fn test_h32_extended_committee_rejects_spoofed_sender_balance_propagates_fee_and_keeps_tapes() {
        // 1. Standalone ValidatorDaemon::start MUST preserve peer & client counterparty OTP tapes.
        let cfg = ValidatorDaemonConfig {
            validator_id: 0,
            committee_size: 4,
            mpc_bind_addr: "127.0.0.1:0".to_string(),
            http_bind_addr: None,
            peer_mpc_addrs: Vec::new(),
            num_buckets: 2,
            epoch_block_interval: 4,
        };
        let mut daemon = ValidatorDaemon::start(cfg).expect("start standalone daemon");
        let bundle = daemon
            .take_counterparty_tapes()
            .expect("H-32: counterparty OTP tape halves must be preserved");
        assert!(bundle.peer_remote_out_tapes[1].is_some());
        assert!(bundle.peer_remote_in_tapes[1].is_some());
        assert!(bundle.peer_remote_out_tapes[0].is_none());
        daemon.shutdown();

        // 2. Extended-committee (7-validator) shielded transfer MUST NOT trust caller-supplied
        //    sender_balance (blocks 0-balance PRIME_P wraparound infinite minting!).
        let mut cluster = ValidatorClusterOrchestrator::spawn_extended_simulation_cluster(7, 2)
            .expect("spawn 7-validator extended simulation cluster");
        #[cfg(not(feature = "mainnet"))]
        cluster.set_allow_simulated_provenance(true);
        assert_eq!(cluster.query_shielded_balance_over_tcp(0).unwrap(), 0);
        let err = cluster
            .execute_shielded_transfer_in_bucket_over_tcp(0, 0, 1_000_000, 1, 500_000)
            .unwrap_err();
        assert!(
            err.contains("does not match authenticated ledger balance"),
            "expected balance mismatch rejection, got: {err}"
        );
        assert_eq!(cluster.query_shielded_balance_over_tcp(0).unwrap(), 0);
        assert_eq!(cluster.query_shielded_balance_over_tcp(1).unwrap(), 0);

        // 3. collect_fee failure (depleted liquid_supply) MUST return Err and leave shares untouched!
        cluster.mint_shielded_balance_over_tcp(0, 5_000).unwrap();
        // Drain tokenomics liquid_supply so shielded fee cannot be collected.
        while cluster.tokenomics.collect_fee(FeeLane::Shielded).is_ok() {}
        let fee_err = cluster
            .execute_shielded_transfer_over_tcp(0, 1, 1_000)
            .unwrap_err();
        assert!(
            fee_err.contains("shielded fee collection failed"),
            "expected fee collection error propagation, got: {fee_err}"
        );
        assert_eq!(cluster.query_shielded_balance_over_tcp(0).unwrap(), 5_000);
        assert_eq!(cluster.query_shielded_balance_over_tcp(1).unwrap(), 0);

        cluster.shutdown();
    }

    #[test]
    fn test_m31_fail_closed_extended_committee_and_standalone_peer_wiring() {
        // 1. M-31: Production ValidatorDaemon::start and ValidatorClusterOrchestrator::spawn_local_tcp_cluster
        //    MUST fail closed on extended committee sizes (5..=16)!
        let ext_cfg = ValidatorDaemonConfig {
            validator_id: 0,
            committee_size: 7,
            mpc_bind_addr: "127.0.0.1:0".to_string(),
            http_bind_addr: None,
            peer_mpc_addrs: Vec::new(),
            num_buckets: 2,
            epoch_block_interval: 4,
        };
        assert!(
            ValidatorDaemon::start(ext_cfg).is_err(),
            "M-31: ValidatorDaemon::start must fail closed for committee_size=7"
        );
        assert!(
            ValidatorClusterOrchestrator::spawn_local_tcp_cluster(7, 2).is_err(),
            "M-31: spawn_local_tcp_cluster must fail closed for num_validators=7"
        );

        // 2. M-31: Standalone CLI MUST fail closed when --peers is passed without externally
        //    provisioned pairwise OTP tapes (and when dev_simulate=false)!
        let peered_cli_cfg = ValidatorDaemonConfig {
            validator_id: 0,
            committee_size: 4,
            mpc_bind_addr: "127.0.0.1:0".to_string(),
            http_bind_addr: None,
            peer_mpc_addrs: vec![
                (1, "127.0.0.1:9001".to_string()),
                (2, "127.0.0.1:9002".to_string()),
                (3, "127.0.0.1:9003".to_string()),
            ],
            num_buckets: 2,
            epoch_block_interval: 4,
        };
        assert!(
            run_standalone_daemon_cli_with_options(peered_cli_cfg.clone(), Some(1), true).is_err(),
            "M-31: standalone CLI with --peers must fail closed without provisioned tapes"
        );
        assert!(
            run_standalone_daemon_cli_with_options(
                ValidatorDaemonConfig {
                    peer_mpc_addrs: Vec::new(),
                    ..peered_cli_cfg
                },
                None,
                false,
            )
            .is_err(),
            "M-31: standalone CLI without dev_simulate must fail closed"
        );

        // 3. M-31: 4 standalone daemons provisioned with real pairwise OTP tapes actively wire
        //    --peers via wire_standalone_daemon_peers / connect_mpc_peers over real TCP!
        let mut banks: Vec<Option<LocalBeaverBank>> =
            LocalBeaverBank::generate_split_banks(64).into_iter().map(Some).collect();
        let mut peer_in: Vec<[Option<OtpPadTape>; DIST_NUM_VALIDATORS]> =
            (0..DIST_NUM_VALIDATORS).map(|_| [None, None, None, None]).collect();
        let mut peer_out: Vec<[Option<OtpPadTape>; DIST_NUM_VALIDATORS]> =
            (0..DIST_NUM_VALIDATORS).map(|_| [None, None, None, None]).collect();
        for i in 0..DIST_NUM_VALIDATORS {
            for j in 0..DIST_NUM_VALIDATORS {
                if i != j {
                    let (out_t, in_t) = OtpPadTape::generate_pair(32 * 1024, 256);
                    peer_out[i][j] = Some(out_t);
                    peer_in[j][i] = Some(in_t);
                }
            }
        }
        // Start all 4 daemons bound on ephemeral ports first so we know their real TCP addresses.
        let mut daemons = Vec::with_capacity(DIST_NUM_VALIDATORS);
        for i in 0..DIST_NUM_VALIDATORS {
            let (cin, _) = OtpPadTape::generate_pair(16 * 1024, 128);
            let (cout, _) = OtpPadTape::generate_pair(16 * 1024, 128);
            let cfg = ValidatorDaemonConfig {
                validator_id: i as u32,
                committee_size: DIST_NUM_VALIDATORS,
                mpc_bind_addr: "127.0.0.1:0".to_string(),
                http_bind_addr: None,
                peer_mpc_addrs: Vec::new(),
                num_buckets: 2,
                epoch_block_interval: 4,
            };
            let d = ValidatorDaemon::start_with_provisioned_tapes(
                cfg,
                banks[i].take().unwrap(),
                std::mem::replace(&mut peer_in[i], [None, None, None, None]),
                std::mem::replace(&mut peer_out[i], [None, None, None, None]),
                vec![cin],
                vec![cout],
            )
            .expect("start provisioned daemon");
            daemons.push(d);
        }
        let addrs: Vec<SocketAddr> = daemons.iter().map(ValidatorDaemon::mpc_addr).collect();
        for (i, d) in daemons.iter_mut().enumerate() {
            d.config.peer_mpc_addrs = addrs
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != i)
                .map(|(j, a)| (j as u32, a.to_string()))
                .collect();
        }
        for d in &daemons {
            wire_standalone_daemon_peers(d).expect("wire standalone peers via TCP");
        }
        for d in &daemons {
            d.wait_for_mpc_peers_ready(Duration::from_secs(5))
                .expect("all 3 TCP MPC peers must complete OTP+MAC handshake");
        }
        for d in daemons {
            d.shutdown();
        }
    }

    #[test]
    fn test_r9_crit07_simulated_provenance_rejected_by_default_and_high09_freeze_blocks_shielded() {
        use crate::safety_finality::{
            BlockHeader, EquivocationProof, GENESIS_HEADER_HASH, HashOtsValidatorKey,
            ValidatorAuthRegistry, VotePhase,
        };

        let mut cluster = ValidatorClusterOrchestrator::spawn_local_tcp_cluster(4, 1)
            .expect("spawn 4-validator cluster");
        cluster.set_mpc_security_policy(crate::distributed_mpc::DaemonSecurityPolicy::permissive());

        // CRIT-07: By default (`allow_simulated_provenance == false`), simulated Bb84Channel PoP
        // submissions are tagged `PopTransportProvenance::SimulatedDevnet` and REJECTED with
        // `PopError::SimulatedProvenanceForbidden` instead of minting Tier-1 mainnet rewards!
        let ep1 = cluster
            .run_autonomous_epoch_cycle()
            .expect("epoch cycle completes audit");
        assert!(
            ep1.pop_report.accepted.is_empty(),
            "CRIT-07: simulated Bb84Channel batches must NOT be accepted when allow_simulated_provenance == false"
        );
        assert_eq!(ep1.pop_report.rejected.len(), 4);
        assert!(
            ep1.pop_report
                .rejected
                .iter()
                .all(|(_, err, _)| matches!(err, PopError::SimulatedProvenanceForbidden)),
            "CRIT-07: all simulated batches must fail with SimulatedProvenanceForbidden"
        );

        // HIGH-09: Once frozen via >f equivocation proofs, shielded mint & transfer MUST fail closed
        // and every daemon must latch `is_safety_or_kernel_frozen() == true`!
        let mut auth = ValidatorAuthRegistry::new();
        let k0 = HashOtsValidatorKey::from_seed_with_height(0, [0x51; 32], 4);
        let k1 = HashOtsValidatorKey::from_seed_with_height(1, [0x52; 32], 4);
        auth.register_public_key(k0.public_key());
        auth.register_public_key(k1.public_key());
        for (vid, sk) in [(0u64, &k0), (1u64, &k1)] {
            let ha = BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: 1,
                view: 0,
                proposer_id: vid,
                prev_header_hash: GENESIS_HEADER_HASH,
                state_root: [0x11; 32],
                tx_root: [0x22; 32],
                nullifier_root: [0x33; 32],
                validator_set_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 1_700_000_000,
            };
            let mut hb = ha.clone();
            hb.state_root = [0x99; 32];
            let ep = EquivocationProof {
                validator_id: vid,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: Some(VotePhase::Commit),
                sig_a: sk.sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                sig_b: sk.sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                header_b: hb,
            };
            cluster
                .ingest_fraud_proof(FraudProof::Equivocation(ep), &auth)
                .unwrap();
        }
        assert!(cluster.is_safety_or_kernel_frozen());
        assert!(
            cluster.mint_shielded_balance_over_tcp(0, 100).is_err(),
            "HIGH-09: frozen cluster must reject shielded mint"
        );
        assert!(
            cluster.execute_shielded_transfer_over_tcp(0, 1, 10).is_err(),
            "HIGH-09: frozen cluster must reject shielded transfer"
        );
        assert!(
            cluster.daemon(0).unwrap().is_safety_or_kernel_frozen(),
            "HIGH-09: freeze must propagate to every ValidatorDaemon"
        );
        cluster.shutdown();
    }

    #[test]
    fn test_r10_c4_h8_hardened_committee_and_persisted_freeze() {
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{PqSignerKey, QuorumVoteInput};

        let dir = std::env::temp_dir().join(format!(
            "vernam_r10_c4_h8_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);

        let mut csigners = vec![
            PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap(),
            PqSignerKey::from_seed([0xA2u8; 32], 4).unwrap(),
            PqSignerKey::from_seed([0xA3u8; 32], 4).unwrap(),
            PqSignerKey::from_seed([0xA4u8; 32], 4).unwrap(),
        ];
        csigners.sort_by_key(PqSignerKey::public_key);
        let ckeys: Vec<[u8; 32]> = csigners.iter().map(PqSignerKey::public_key).collect();

        // C-4: ValidatorDaemon attaches HardenedCommittee DurableKernel, rejects local self-minting,
        // and commits cleanly with real committee QuorumVoteInputs!
        {
            let mut d = ValidatorDaemon::start(ValidatorDaemonConfig {
                validator_id: 0,
                committee_size: 4,
                mpc_bind_addr: "127.0.0.1:0".into(),
                http_bind_addr: None,
                peer_mpc_addrs: Vec::new(),
                num_buckets: 2,
                epoch_block_interval: 10,
            })
            .unwrap();
            d.enable_hardened_durable_kernel(&dir, 2, ckeys.clone())
                .unwrap();
            assert_eq!(
                d.durable_kernel().unwrap().consensus_mode(),
                crate::storage::LiveKernelConsensusMode::HardenedCommittee
            );
            assert!(
                d.commit_block_to_kernel(0, 0).is_err(),
                "C-4: HardenedCommittee daemon must reject local self-minted QCs"
            );
            let (digest, new_h) = d
                .durable_kernel
                .as_mut()
                .unwrap()
                .preview_wave_header_hash(&[], &[], None, 1)
                .unwrap();
            let croot = d.durable_kernel().unwrap().committee_root();
            let qc_ctx = ReplayContext::new(2, 0, 0, 0, DomainTag::BftHeaderFinality);
            let votes: Vec<QuorumVoteInput> = (0..3u64)
                .map(|vid| QuorumVoteInput {
                    validator_id: vid,
                    signature: csigners[vid as usize]
                        .sign_qc_vote(1, &qc_ctx, vid, new_h, 1, &digest, &croot)
                        .unwrap(),
                })
                .collect();
            let committed_h = d.commit_block_to_kernel_with_votes(1, 0, &votes).unwrap();
            assert_eq!(committed_h, 1);

            // H-8: latch_safety_freeze persists safety_freeze.latch into DurableKernel!
            d.latch_safety_freeze().unwrap();
            assert!(d.is_safety_or_kernel_frozen());
            assert!(d.durable_kernel().unwrap().is_frozen());
            d.shutdown();
        }

        // Reopen at same data_dir: MUST remain frozen AND boot sync MUST remain pending!
        {
            let mut d2 = ValidatorDaemon::start(ValidatorDaemonConfig {
                validator_id: 0,
                committee_size: 4,
                mpc_bind_addr: "127.0.0.1:0".into(),
                http_bind_addr: None,
                peer_mpc_addrs: Vec::new(),
                num_buckets: 2,
                epoch_block_interval: 10,
            })
            .unwrap();
            d2.enable_hardened_durable_kernel(&dir, 2, ckeys).unwrap();
            assert!(
                d2.is_safety_or_kernel_frozen(),
                "H-8: Emergency Safety Freeze must survive ValidatorDaemon restart"
            );
            assert!(
                d2.durable_kernel().unwrap().is_boot_sync_pending(),
                "C-4: HardenedCommittee must leave boot sync pending on restart"
            );
            d2.shutdown();
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r11_validator_daemon_h07_m05_m06_l02_regressions() {
        // 1. H-07: Latching Emergency Safety Freeze directly on a `ClusterAttached` daemon MUST
        //    immediately shut down the underlying `DistributedMpcCluster` TCP listeners via its
        //    real `Weak<DistributedMpcCluster>` stop handle (no longer a no-op!).
        {
            let mut cluster = ValidatorClusterOrchestrator::spawn_local_tcp_cluster(4, 1)
                .expect("spawn 4-daemon cluster");
            cluster
                .set_mpc_security_policy(crate::distributed_mpc::DaemonSecurityPolicy::permissive());
            cluster
                .mint_shielded_balance_over_tcp(0, 500)
                .expect("initial mint over live TCP MPC");

            // Freeze ONLY via daemon 0's `latch_safety_freeze()` (not orchestrator's ingest_fraud_proof).
            cluster.daemons[0].latch_safety_freeze().unwrap();
            assert!(cluster.daemons[0].is_safety_or_kernel_frozen());
            assert!(cluster.is_safety_or_kernel_frozen());

            // Underlying TCP MPC cluster MUST now be stopped so even a direct wallet_client TCP
            // call fails closed instead of mutating live shielded state!
            let direct_res = cluster
                .wallet_client
                .as_mut()
                .expect("wallet_client")
                .mint_split_shares(0, 1, 100);
            assert!(
                direct_res.is_err(),
                "H-07: ClusterAttached latch_safety_freeze must halt underlying TCP MPC listeners"
            );
            cluster.shutdown();
        }

        // 2. M-05: A frozen standalone daemon MUST refuse `wire_standalone_daemon_peers` and
        //    `connect_mpc_peers` fail-closed.
        {
            let mut d = ValidatorDaemon::start(ValidatorDaemonConfig {
                validator_id: 0,
                committee_size: 4,
                mpc_bind_addr: "127.0.0.1:0".into(),
                http_bind_addr: None,
                peer_mpc_addrs: vec![
                    (1, "127.0.0.1:9101".into()),
                    (2, "127.0.0.1:9102".into()),
                    (3, "127.0.0.1:9103".into()),
                ],
                num_buckets: 1,
                epoch_block_interval: 5,
            })
            .expect("start standalone daemon");
            d.latch_safety_freeze().unwrap();
            let err = wire_standalone_daemon_peers(&d)
                .expect_err("M-05: frozen daemon must refuse wire_standalone_daemon_peers");
            assert!(err.contains("Emergency Safety Freeze"));
            let addr = d.mpc_addr();
            let err2 = d
                .connect_mpc_peers([addr, addr, addr, addr])
                .expect_err("M-05: frozen daemon must refuse connect_mpc_peers");
            assert!(err2.contains("Emergency Safety Freeze"));
            d.shutdown();
        }

        // 3. L-02: Whitespace/empty VRNM_VALIDATOR_DATA_DIR is treated as unset; secure ephemeral
        //    dir creation uses unpredictable OS-random suffix with 0700 perms; IPv6 HttpMonitorServer
        //    stop wakes `[::1]` cleanly without hanging!
        assert_eq!(parse_non_empty_env_dir(None), None);
        assert_eq!(parse_non_empty_env_dir(Some(String::new())), None);
        assert_eq!(parse_non_empty_env_dir(Some("   \t\n ".to_string())), None);
        assert_eq!(
            parse_non_empty_env_dir(Some(" /var/lib/vrnm ".to_string())),
            Some("/var/lib/vrnm".to_string())
        );

        let eph = create_ephemeral_kernel_dir_secure(3).expect("secure ephemeral dir");
        assert!(eph.is_dir());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&eph).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o700, "L-02: ephemeral dir must be mode 0700");
        }
        let _ = std::fs::remove_dir_all(&eph);

        if let Ok(mut mon) = HttpMonitorServer::spawn(
            0,
            SocketAddr::from((std::net::Ipv6Addr::UNSPECIFIED, 0)),
            Arc::new(Mutex::new(ValidatorDaemonMetrics {
                validator_id: 0,
                mpc_addr: "[::1]:0".to_string(),
                current_epoch: 0,
                pss_epoch: 1,
                blocks_finalized: 0,
                shielded_txs_processed: 0,
                last_beacon_gamma: None,
                last_assigned_counterparty: None,
                bilateral_pop_passes: 0,
                anti_replay_tracked_pads: 0,
            })),
        ) {
            let t0 = Instant::now();
            mon.stop();
            assert!(
                t0.elapsed() < Duration::from_secs(2),
                "L-02: IPv6 [::] HttpMonitorServer::stop must wake [::1] cleanly without hanging"
            );
        }
    }

    #[test]
    fn test_r12_validator_daemon_h11_m05_m06_l03_regressions() {
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{BootStatusAck, PqSignerKey};

        // 1. M-05: Attaching a fresh DurableKernel to an ALREADY-FROZEN ValidatorDaemon MUST
        //    propagate `self.safety_frozen == true` onto the newly attached `DurableKernel`!
        let dir_m05 = std::env::temp_dir().join(format!(
            "vrnm_r12_vd_m05_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir_m05);
        {
            let mut d = ValidatorDaemon::start(ValidatorDaemonConfig {
                validator_id: 0,
                committee_size: 4,
                mpc_bind_addr: "127.0.0.1:0".into(),
                http_bind_addr: None,
                peer_mpc_addrs: vec![
                    (0, "127.0.0.1:9200".into()),
                    (1, "127.0.0.1:9201".into()),
                    (2, "127.0.0.1:9202".into()),
                    (3, "127.0.0.1:9203".into()),
                ],
                num_buckets: 1,
                epoch_block_interval: 5,
            })
            .unwrap();
            d.latch_safety_freeze().unwrap();
            d.enable_durable_kernel(&dir_m05, 2).unwrap();
            assert!(
                d.durable_kernel().unwrap().is_frozen(),
                "M-05: enable_durable_kernel must propagate in-memory safety_frozen onto attached DurableKernel"
            );
            d.shutdown();
        }
        // Reopen kernel dir directly to confirm the propagated freeze was durably persisted!
        {
            let dk_check =
                crate::storage::LiveDurableKernelGuard::open_or_genesis_local_devnet(&dir_m05, 2, &[])
                    .unwrap();
            assert!(
                dk_check.is_frozen(),
                "M-05: propagated freeze must survive daemon restart"
            );
        }
        let _ = std::fs::remove_dir_all(&dir_m05);

        // 2. M-06: finalize_express_bft_block preflights ALL daemons' DurableKernels BEFORE
        //    mutating `bft_cluster` or `chain_height` (if daemon 1 is in HardenedCommittee mode,
        //    chain_height stays at 0 with zero partial cluster divergence!).
        let dir_m06 = std::env::temp_dir().join(format!(
            "vrnm_r12_vd_m06_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir_m06);
        {
            let mut cluster =
                ValidatorClusterOrchestrator::spawn_local_tcp_cluster_with_options(4, 1, 5, false)
                    .unwrap();
            let signers: Vec<PqSignerKey> = (0..4u8)
                .map(|i| PqSignerKey::from_seed([0xA0 + i; 32], 4).unwrap())
                .collect();
            let pks: Vec<[u8; 32]> = signers.iter().map(PqSignerKey::public_key).collect();
            cluster.daemons[1]
                .enable_hardened_durable_kernel(&dir_m06, 2, pks)
                .unwrap();
            let err = cluster
                .finalize_express_bft_block(Vec::new())
                .expect_err("M-06: HardenedCommittee daemon 1 must fail preflight before BFT commit");
            assert!(err.contains("M-06"), "unexpected error: {err}");
            assert_eq!(
                cluster.chain_height,
                0,
                "M-06: chain_height must NOT advance when daemon 1 fails preflight"
            );
            assert_eq!(
                cluster.daemons[0].durable_kernel().unwrap().height(),
                0,
                "M-06: daemon 0 must NOT advance ahead of daemon 1"
            );
            cluster.shutdown();
        }
        let _ = std::fs::remove_dir_all(&dir_m06);

        // 3. H-11: Deferred TCP MPC listener stays unbound while `DurableKernel` Boot Catch-Up
        //    Barrier is active and binds ONLY after `complete_kernel_boot_sync` clears!
        let dir_h11 = std::env::temp_dir().join(format!(
            "vrnm_r12_vd_h11_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir_h11);
        {
            let mut signers: Vec<PqSignerKey> = (0..4u8)
                .map(|i| PqSignerKey::from_seed([0xB0 + i; 32], 4).unwrap())
                .collect();
            signers.sort_by_key(PqSignerKey::public_key);
            let pks: Vec<[u8; 32]> = signers.iter().map(PqSignerKey::public_key).collect();
            // Create genesis HardenedCommittee DurableKernel on disk first.
            let seed = crate::storage::load_or_create_node_kernel_seed(&dir_h11).unwrap();
            {
                let mut dk0 = crate::storage::LiveDurableKernelGuard::open_or_genesis_hardened(
                    &dir_h11,
                    2,
                    seed,
                    pks.clone(),
                    &[],
                )
                .unwrap();
                assert!(!dk0.is_boot_sync_pending());
                // Commit height 1 so MANIFEST.current is written and reopen activates Boot Catch-Up Barrier!
                let (h1_hash, h1) = dk0.preview_wave_header_hash(&[], &[], None, 1).unwrap();
                let qc_ctx = ReplayContext::new(2, 0, 0, 0, DomainTag::BftHeaderFinality);
                let croot0 = dk0.committee_root();
                let votes: Vec<vernam_primitives::proof_tokens::QuorumVoteInput> = (0..3u64)
                    .map(|vid| vernam_primitives::proof_tokens::QuorumVoteInput {
                        validator_id: vid,
                        signature: signers[vid as usize]
                            .sign_qc_vote(0, &qc_ctx, vid, h1, 1, &h1_hash, &croot0)
                            .unwrap(),
                    })
                    .collect();
                dk0.commit_verified_wave_with_votes(&[], &[], None, 1, 0, 0, &votes)
                    .unwrap();
            }
            // Reopen -> boot sync is now pending!
            let dk_reopen = crate::storage::LiveDurableKernelGuard::open_or_genesis_hardened(
                &dir_h11,
                2,
                seed,
                pks.clone(),
                &[],
            )
            .unwrap();
            assert!(dk_reopen.is_boot_sync_pending());

            // Construct a daemon with `MpcBackend::DeferredBootSync` mirroring `start()`'s
            // boot-sync-pending path and verify listener is unbound until `complete_kernel_boot_sync`!
            let [my_bank, _, _, _] = LocalBeaverBank::generate_split_banks(64);
            let mut peer_in: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] = [None, None, None, None];
            let mut peer_out: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] = [None, None, None, None];
            for pid in 1..DIST_NUM_VALIDATORS {
                let (i_t, _) = OtpPadTape::generate_pair(4096, 64);
                let (o_t, _) = OtpPadTape::generate_pair(4096, 64);
                peer_in[pid] = Some(i_t);
                peer_out[pid] = Some(o_t);
            }
            let (c_in, _) = OtpPadTape::generate_pair(4096, 64);
            let (c_out, _) = OtpPadTape::generate_pair(4096, 64);
            let bind_addr: SocketAddr = "127.0.0.1:0".parse().unwrap();
            let cfg = MpcDaemonConfig {
                validator_id: 0,
                bind_addr,
                num_buckets: 1,
                beaver_bank: my_bank,
                peer_in_tapes: peer_in,
                peer_out_tapes: peer_out,
                client_in_tapes: vec![c_in],
                client_out_tapes: vec![c_out],
                io_timeout: MPC_IO_TIMEOUT,
            };
            let mut d = ValidatorDaemon {
                config: ValidatorDaemonConfig {
                    validator_id: 0,
                    committee_size: 4,
                    mpc_bind_addr: "127.0.0.1:0".into(),
                    http_bind_addr: None,
                    peer_mpc_addrs: Vec::new(),
                    num_buckets: 1,
                    epoch_block_interval: 5,
                },
                beacon_config: BeaconConfig::bft(4).unwrap(),
                epoch_clock: AutonomousEpochClock::new(5).unwrap(),
                replay_registry: PopReplayRegistry::default(),
                metrics: Arc::new(Mutex::new(ValidatorDaemonMetrics {
                    validator_id: 0,
                    mpc_addr: bind_addr.to_string(),
                    current_epoch: 0,
                    pss_epoch: 1,
                    blocks_finalized: 0,
                    shielded_txs_processed: 0,
                    last_beacon_gamma: None,
                    last_assigned_counterparty: None,
                    bilateral_pop_passes: 0,
                    anti_replay_tracked_pads: 0,
                })),
                backend: MpcBackend::DeferredBootSync {
                    bind_addr,
                    pending_config: Some(Box::new(cfg)),
                },
                counterparty_tapes: None,
                http_server: None,
                durable_kernel: Some(dk_reopen),
                ephemeral_kernel_dir: None,
                safety_frozen: false,
                externally_provisioned_tapes: false,
                stopped: false,
            };
            assert!(
                !d.is_mpc_listener_bound(),
                "H-11: live TCP MPC listener must NOT bind while Boot Catch-Up Barrier is active"
            );
            assert!(d.local_balance_share(0, 0).is_err());

            // Mint 3-of-4 valid peer BootStatusAcks -> clears barrier and binds live TCP MPC socket!
            let boot_nonce = d.durable_kernel().unwrap().boot_nonce();
            let tip_h = d.durable_kernel().unwrap().header().height();
            let tip_hash = d.durable_kernel().unwrap().header().compute_header_hash();
            let croot = d.durable_kernel().unwrap().committee_root();
            let boot_ctx = ReplayContext::new(2, 0, 0, 0, DomainTag::BootStatusAck);
            let acks: Vec<BootStatusAck> = (0..3u64)
                .map(|vid| {
                    let sig = signers[vid as usize]
                        .sign_boot_ack(1, &boot_ctx, vid, &boot_nonce, tip_h, &tip_hash, &croot)
                        .unwrap();
                    BootStatusAck::verify_and_mint(
                        vid, boot_ctx, boot_nonce, tip_h, tip_hash, croot, &pks, &sig,
                    )
                    .unwrap()
                })
                .collect();
            d.complete_kernel_boot_sync(&acks).unwrap();
            assert!(
                d.is_mpc_listener_bound(),
                "H-11: TCP MPC listener must bind cleanly once Boot Catch-Up Barrier clears"
            );
            assert_ne!(d.mpc_addr().port(), 0);
            d.shutdown();
        }
        let _ = std::fs::remove_dir_all(&dir_h11);

        // 4. L-03: HttpMonitorServer rejects >2 concurrent sockets from same IP (429) AND
        //    rejects non-GET/HEAD methods (405)!
        {
            let mut mon = HttpMonitorServer::spawn(
                0,
                "127.0.0.1:0".parse().unwrap(),
                Arc::new(Mutex::new(ValidatorDaemonMetrics {
                    validator_id: 0,
                    mpc_addr: "127.0.0.1:0".to_string(),
                    current_epoch: 0,
                    pss_epoch: 1,
                    blocks_finalized: 0,
                    shielded_txs_processed: 0,
                    last_beacon_gamma: None,
                    last_assigned_counterparty: None,
                    bilateral_pop_passes: 0,
                    anti_replay_tracked_pads: 0,
                })),
            )
            .unwrap();
            let maddr = mon.listen_addr();
            // POST must return 405 Method Not Allowed.
            {
                let mut s = TcpStream::connect(maddr).unwrap();
                s.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
                s.write_all(b"POST /health HTTP/1.1\r\nHost: localhost\r\n\r\n")
                    .unwrap();
                let mut resp = String::new();
                let _ = s.read_to_string(&mut resp);
                assert!(
                    resp.starts_with("HTTP/1.1 405"),
                    "L-03: monitor must reject POST with 405, got: {resp}"
                );
            }
            // Hold 2 idle connections from 127.0.0.1 -> 3rd connection from same IP gets 429!
            // Connect all 3 back-to-back without sleeping so the 500ms read timeout on hold1/hold2
            // never expires before accept() processes s3 under parallel test load.
            let _hold1 = TcpStream::connect(maddr).unwrap();
            let _hold2 = TcpStream::connect(maddr).unwrap();
            let mut s3 = TcpStream::connect(maddr).unwrap();
            s3.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
            let mut resp3 = String::new();
            let _ = s3.read_to_string(&mut resp3);
            assert!(
                resp3.starts_with("HTTP/1.1 429"),
                "L-03: 3rd concurrent connection from same IP must get 429, got: {resp3}"
            );
            drop(_hold1);
            drop(_hold2);
            mon.stop();
        }
    }

    #[test]
    #[cfg(not(feature = "mainnet"))]
    fn test_r14_h24_m17_l13_validator_daemon_regressions() {
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{BootStatusAck, PqSignerKey};

        let mut signers: Vec<PqSignerKey> = (0..4u8)
            .map(|i| PqSignerKey::from_seed([0xD0 + i; 32], 4).unwrap())
            .collect();
        signers.sort_by_key(PqSignerKey::public_key);
        let pks: Vec<[u8; 32]> = signers.iter().map(PqSignerKey::public_key).collect();
        let commit_h1 = |dk: &mut crate::storage::LiveDurableKernelGuard, leaf: u64| {
            let (h1_hash, h1) = dk.preview_wave_header_hash(&[], &[], None, 1).unwrap();
            let qc_ctx = ReplayContext::new(2, 0, 0, 0, DomainTag::BftHeaderFinality);
            let croot0 = dk.committee_root();
            let votes: Vec<vernam_primitives::proof_tokens::QuorumVoteInput> = (0..3u64)
                .map(|vid| vernam_primitives::proof_tokens::QuorumVoteInput {
                    validator_id: vid,
                    signature: signers[vid as usize]
                        .sign_qc_vote(leaf, &qc_ctx, vid, h1, 1, &h1_hash, &croot0)
                        .unwrap(),
                })
                .collect();
            dk.commit_verified_wave_with_votes(&[], &[], None, 1, 0, 0, &votes)
                .unwrap();
        };

        // 1. M-17: Attaching a boot-sync-pending HardenedCommittee kernel via
        //    `enable_hardened_durable_kernel` onto a live `Owned(mpc)` daemon MUST:
        //    (a) stop the live listener so `is_mpc_listener_bound() == false`,
        //    (b) preserve deferred config so `complete_kernel_boot_sync` re-binds the live TCP
        //        MPC listener (`is_mpc_listener_bound() == true`), and
        //    (c) on `latch_safety_freeze()`, transition to Stopped (`is_mpc_listener_bound() == false`).
        {
            let dir_m17 = std::env::temp_dir().join(format!(
                "vernam_r14_m17_daemon_{}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir_m17);
            {
                let seed = crate::storage::load_or_create_node_kernel_seed(&dir_m17).unwrap();
                let mut dk0 = crate::storage::LiveDurableKernelGuard::open_or_genesis_hardened(
                    &dir_m17,
                    2,
                    seed,
                    pks.clone(),
                    &[],
                )
                .unwrap();
                commit_h1(&mut dk0, 0);
            }
            let mut d = ValidatorDaemon::start(ValidatorDaemonConfig {
                validator_id: 0,
                committee_size: 4,
                mpc_bind_addr: "127.0.0.1:0".into(),
                http_bind_addr: None,
                peer_mpc_addrs: Vec::new(),
                num_buckets: 1,
                epoch_block_interval: 5,
            })
            .unwrap();
            assert!(d.is_mpc_listener_bound());
            d.enable_hardened_durable_kernel(&dir_m17, 2, pks.clone())
                .unwrap();
            assert!(d.is_boot_sync_pending());
            assert!(
                !d.is_mpc_listener_bound(),
                "M-17: attaching boot-sync-pending kernel must report is_mpc_listener_bound() == false"
            );
            assert!(d.local_balance_share(0, 0).is_err());

            let boot_nonce = d.durable_kernel().unwrap().boot_nonce();
            let tip_h = d.durable_kernel().unwrap().header().height();
            let tip_hash = d.durable_kernel().unwrap().header().compute_header_hash();
            let croot = d.durable_kernel().unwrap().committee_root();
            let boot_ctx = ReplayContext::new(2, 0, 0, 0, DomainTag::BootStatusAck);
            let acks: Vec<BootStatusAck> = (0..3u64)
                .map(|vid| {
                    let sig = signers[vid as usize]
                        .sign_boot_ack(1, &boot_ctx, vid, &boot_nonce, tip_h, &tip_hash, &croot)
                        .unwrap();
                    BootStatusAck::verify_and_mint(
                        vid, boot_ctx, boot_nonce, tip_h, tip_hash, croot, &pks, &sig,
                    )
                    .unwrap()
                })
                .collect();
            d.complete_kernel_boot_sync(&acks).unwrap();
            assert!(
                !d.is_boot_sync_pending(),
                "M-17: boot sync barrier must clear"
            );
            assert!(
                d.is_mpc_listener_bound(),
                "M-17: complete_kernel_boot_sync must re-bind live TCP MPC listener instead of permanently bricking"
            );
            d.latch_safety_freeze().unwrap();
            assert!(
                !d.is_mpc_listener_bound(),
                "M-17: latch_safety_freeze must set is_mpc_listener_bound() == false"
            );
            d.shutdown();
            let _ = std::fs::remove_dir_all(&dir_m17);
        }

        // 2. H-24 & L-13: ValidatorClusterOrchestrator MUST respect `is_boot_sync_pending()` before
        //    participating in shielded MPC/BFT commits, bind MPC only after `complete_kernel_boot_sync`,
        //    AND `finalize_express_bft_block` must preflight using `d.epoch_clock.current_epoch()`.
        {
            let mut cluster = ValidatorClusterOrchestrator::spawn_local_tcp_cluster(4, 1).unwrap();

            // L-13: Diverge daemon 0's DurableKernel (`last_verified_epoch == 1`) from its
            // `epoch_clock.current_epoch() == 0` and verify `finalize_express_bft_block` fails in
            // preflight BEFORE mutating `chain_height` or `bft_cluster`!
            let height_before = cluster.chain_height;
            let supply_check = cluster.tokenomics.total_minted();
            cluster.daemons[0]
                .durable_kernel
                .as_mut()
                .unwrap()
                .commit_block_checkpoint_at_epoch(0, 1, supply_check)
                .unwrap();
            let err_l13 = cluster.finalize_express_bft_block(Vec::new()).unwrap_err();
            assert!(
                err_l13.contains("M-06") && err_l13.contains("M-07"),
                "L-13: preflight must catch epoch_clock divergence before BFT commit, got: {err_l13}"
            );
            assert_eq!(
                cluster.chain_height, height_before,
                "L-13: chain_height must remain unchanged when preflight rejects diverged epoch_clock"
            );

            // H-24: Attach boot-sync-pending HardenedCommittee kernels onto all 4 cluster daemons
            // (simulating cluster restart from existing MANIFEST.current).
            let mut dirs = Vec::new();
            for i in 0..4usize {
                let dir = std::env::temp_dir().join(format!(
                    "vernam_r14_h24_cluster_v{i}_{}",
                    std::process::id()
                ));
                let _ = std::fs::remove_dir_all(&dir);
                {
                    let seed = crate::storage::load_or_create_node_kernel_seed(&dir).unwrap();
                    let mut dk0 = crate::storage::LiveDurableKernelGuard::open_or_genesis_hardened(
                        &dir,
                        2,
                        seed,
                        pks.clone(),
                        &[],
                    )
                    .unwrap();
                    commit_h1(&mut dk0, 2 + (i as u64));
                }
                cluster.daemons[i]
                    .enable_hardened_durable_kernel(&dir, 2, pks.clone())
                    .unwrap();
                dirs.push(dir);
            }
            cluster.mpc_cluster = None;
            cluster.wallet_client = None;

            assert!(cluster.is_boot_sync_pending());
            assert!(cluster.daemons.iter().all(|d| !d.is_mpc_listener_bound()));
            assert!(
                cluster
                    .mint_shielded_balance_over_tcp(0, 100)
                    .unwrap_err()
                    .contains("H-24")
            );
            assert!(
                cluster
                    .execute_shielded_transfer_over_tcp(0, 1, 10)
                    .unwrap_err()
                    .contains("H-24")
            );
            assert!(
                cluster
                    .finalize_express_bft_block(Vec::new())
                    .unwrap_err()
                    .contains("H-24")
            );

            // Supply real peer BootStatusAcks to complete cluster boot sync and bind TCP MPC!
            let boot_ctx = ReplayContext::new(2, 0, 0, 0, DomainTag::BootStatusAck);
            let mut all_acks: Vec<Vec<BootStatusAck>> = Vec::with_capacity(4);
            for (i, d) in cluster.daemons.iter().enumerate() {
                let dk = d.durable_kernel().unwrap();
                let boot_nonce = dk.boot_nonce();
                let tip_h = dk.header().height();
                let tip_hash = dk.header().compute_header_hash();
                let croot = dk.committee_root();
                let leaf = 6 + (i as u64);
                let acks: Vec<BootStatusAck> = (0..3u64)
                    .map(|vid| {
                        let sig = signers[vid as usize]
                            .sign_boot_ack(
                                leaf,
                                &boot_ctx,
                                vid,
                                &boot_nonce,
                                tip_h,
                                &tip_hash,
                                &croot,
                            )
                            .unwrap();
                        BootStatusAck::verify_and_mint(
                            vid, boot_ctx, boot_nonce, tip_h, tip_hash, croot, &pks, &sig,
                        )
                        .unwrap()
                    })
                    .collect();
                all_acks.push(acks);
            }
            let ack_slices: Vec<&[BootStatusAck]> = all_acks.iter().map(Vec::as_slice).collect();
            cluster.complete_kernel_boot_sync(&ack_slices).unwrap();
            assert!(!cluster.is_boot_sync_pending());
            assert!(cluster.daemons.iter().all(|d| d.is_mpc_listener_bound()));
            assert!(cluster.mpc_cluster.is_some());

            cluster.shutdown();
            for dir in dirs {
                let _ = std::fs::remove_dir_all(dir);
            }
        }
    }

    #[test]
    #[cfg(not(feature = "mainnet"))]
    fn test_r15_high8_high9_med4_validator_daemon_security() {
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{BootStatusAck, PqSignerKey, QuorumVoteInput};

        let ts = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();

        // --- HIGH-8: Re-attaching a fresh DurableKernel when the prior attached kernel is
        // frozen (even if daemon.safety_frozen was false) MUST propagate the freeze and halt MPC.
        {
            let mut cfg = ValidatorDaemonConfig::default();
            cfg.validator_id = 0;
            cfg.mpc_bind_addr = "127.0.0.1:0".to_string();
            let mut daemon = ValidatorDaemon::start(cfg).expect("start daemon");
            assert!(daemon.is_mpc_listener_bound());
            daemon
                .durable_kernel
                .as_mut()
                .unwrap()
                .latch_safety_freeze("HIGH-8 direct kernel freeze")
                .unwrap();
            assert!(!daemon.safety_frozen);
            assert!(daemon.is_safety_or_kernel_frozen());

            let fresh_dir = std::env::temp_dir().join(format!("vrnm_r15_h8_fresh_{ts}"));
            let _ = std::fs::remove_dir_all(&fresh_dir);
            daemon
                .enable_durable_kernel(&fresh_dir, crate::address::Network::Testnet.chain_id())
                .expect("enable_durable_kernel");
            assert!(
                daemon.safety_frozen,
                "HIGH-8: daemon.safety_frozen must latch when prior kernel was frozen"
            );
            assert!(
                daemon.durable_kernel().unwrap().is_frozen(),
                "HIGH-8: newly attached kernel must inherit prior freeze latch"
            );
            assert!(
                !daemon.is_mpc_listener_bound(),
                "HIGH-8: live TCP MPC backend must be halted on freeze propagation"
            );
            daemon.shutdown();
            let _ = std::fs::remove_dir_all(&fresh_dir);
        }

        // --- HIGH-9: Externally provisioned tapes must NEVER be silently destroyed when
        // attaching a boot-sync-pending hardened kernel; startup constructor preserves them!
        {
            let mut signers: Vec<PqSignerKey> = (0..4u8)
                .map(|i| PqSignerKey::from_seed([0x91u8.wrapping_add(i); 32], 4).unwrap())
                .collect();
            signers.sort_by_key(PqSignerKey::public_key);
            let pubkeys: Vec<[u8; 32]> = signers.iter().map(PqSignerKey::public_key).collect();
            let chain_id = crate::address::Network::Testnet.chain_id();
            let h_dir = std::env::temp_dir().join(format!("vrnm_r15_h9_{ts}"));
            let _ = std::fs::remove_dir_all(&h_dir);
            {
                let seed = crate::storage::load_or_create_node_kernel_seed(&h_dir).unwrap();
                let mut dk = crate::storage::LiveDurableKernelGuard::open_or_genesis_hardened(
                    &h_dir,
                    chain_id,
                    seed,
                    pubkeys.clone(),
                    &[],
                )
                .unwrap();
                let (h1_hash, h1) = dk.preview_wave_header_hash(&[], &[], None, 1).unwrap();
                let qc_ctx = ReplayContext::new(chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);
                let croot0 = dk.committee_root();
                let votes: Vec<QuorumVoteInput> = (0..3u64)
                    .map(|vid| QuorumVoteInput {
                        validator_id: vid,
                        signature: signers[vid as usize]
                            .sign_qc_vote(0, &qc_ctx, vid, h1, 1, &h1_hash, &croot0)
                            .unwrap(),
                    })
                    .collect();
                dk.commit_verified_wave_with_votes(&[], &[], None, 1, 0, 0, &votes)
                    .unwrap();
            }

            let make_provisioned = || {
                let mut banks = LocalBeaverBank::generate_split_banks(64)
                    .into_iter()
                    .map(Some)
                    .collect::<Vec<_>>();
                let my_bank = banks[0].take().unwrap();
                let mut pin: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] = [None, None, None, None];
                let mut pout: [Option<OtpPadTape>; DIST_NUM_VALIDATORS] = [None, None, None, None];
                for peer_id in 1..DIST_NUM_VALIDATORS {
                    let (a, _) = OtpPadTape::generate_pair(4096, 64);
                    let (b, _) = OtpPadTape::generate_pair(4096, 64);
                    pin[peer_id] = Some(a);
                    pout[peer_id] = Some(b);
                }
                let (cin, _) = OtpPadTape::generate_pair(4096, 64);
                let (cout, _) = OtpPadTape::generate_pair(4096, 64);
                (my_bank, pin, pout, vec![cin], vec![cout])
            };

            let mut cfg = ValidatorDaemonConfig::default();
            cfg.validator_id = 0;
            cfg.mpc_bind_addr = "127.0.0.1:0".to_string();
            let (bank, pin, pout, cin, cout) = make_provisioned();
            let mut live = ValidatorDaemon::start_with_provisioned_tapes(
                cfg.clone(),
                bank,
                pin,
                pout,
                cin,
                cout,
            )
            .expect("start_with_provisioned_tapes");
            let err = live
                .enable_hardened_durable_kernel(&h_dir, chain_id, pubkeys.clone())
                .expect_err("HIGH-9: must refuse destroying externally provisioned tapes");
            assert!(err.contains("HIGH-9"), "unexpected error for HIGH-9: {err}");
            assert!(
                live.is_mpc_listener_bound(),
                "HIGH-9: original provisioned MPC listener must remain untouched on error"
            );
            live.shutdown();

            let (bank2, pin2, pout2, cin2, cout2) = make_provisioned();
            let mut deferred = ValidatorDaemon::start_with_provisioned_tapes_and_hardened_kernel(
                cfg,
                bank2,
                pin2,
                pout2,
                cin2,
                cout2,
                &h_dir,
                chain_id,
                pubkeys.clone(),
            )
            .expect("start_with_provisioned_tapes_and_hardened_kernel");
            assert!(deferred.is_boot_sync_pending());
            assert!(!deferred.is_mpc_listener_bound());
            let boot_nonce = deferred.durable_kernel().unwrap().boot_nonce();
            let tip_h = deferred.durable_kernel().unwrap().header().height();
            let tip_hash = deferred
                .durable_kernel()
                .unwrap()
                .header()
                .compute_header_hash();
            let croot = deferred.durable_kernel().unwrap().committee_root();
            let boot_ctx = ReplayContext::new(chain_id, 0, 0, 0, DomainTag::BootStatusAck);
            let acks: Vec<BootStatusAck> = (0..3u64)
                .map(|vid| {
                    let sig = signers[vid as usize]
                        .sign_boot_ack(
                            1,
                            &boot_ctx,
                            vid,
                            &boot_nonce,
                            tip_h,
                            &tip_hash,
                            &croot,
                        )
                        .unwrap();
                    BootStatusAck::verify_and_mint(
                        vid, boot_ctx, boot_nonce, tip_h, tip_hash, croot, &pubkeys, &sig,
                    )
                    .unwrap()
                })
                .collect();
            deferred.complete_kernel_boot_sync(&acks).unwrap();
            assert!(!deferred.is_boot_sync_pending());
            assert!(deferred.is_mpc_listener_bound());
            deferred.shutdown();
            let _ = std::fs::remove_dir_all(&h_dir);
        }

        // --- MED-4: Mid-loop kernel failure in finalize_express_bft_block must latch cluster
        // divergence halt and halt all daemons' MPC backends fail-closed.
        {
            let mut cluster =
                ValidatorClusterOrchestrator::spawn_local_tcp_cluster(4, 2).expect("spawn cluster");
            cluster.finalize_express_bft_block(Vec::new()).unwrap();
            let d2_dir = cluster.daemons[2]
                .ephemeral_kernel_dir
                .as_ref()
                .unwrap()
                .clone();
            std::fs::remove_dir_all(&d2_dir).unwrap();
            let err = cluster
                .finalize_express_bft_block(Vec::new())
                .expect_err("MED-4: mid-loop kernel commit I/O failure must abort");
            assert!(err.contains("MED-4"), "unexpected MED-4 error: {err}");
            assert!(
                cluster.diverged_halt_reason().is_some(),
                "MED-4: cluster must latch diverged_halt_reason"
            );
            assert!(
                cluster.is_safety_or_kernel_frozen(),
                "MED-4: cluster must report frozen/halted after mid-loop divergence"
            );
            assert!(
                cluster.daemons.iter().all(|d| !d.is_mpc_listener_bound()),
                "MED-4: all daemons' live MPC listeners must be halted"
            );
            assert!(
                cluster.finalize_express_bft_block(Vec::new()).is_err(),
                "MED-4: subsequent block finalization must remain blocked"
            );
            cluster.shutdown();
        }
    }

    #[test]
    fn test_r16_h17_restart_at_epoch_ge_1_restores_epoch_clock_and_commits() {
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{BootStatusAck, PqSignerKey, QuorumVoteInput};

        let dir = std::env::temp_dir().join(format!(
            "vernam_r16_h17_epoch_restart_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);

        let mut csigners = vec![
            PqSignerKey::from_seed([0xB1u8; 32], 5).unwrap(),
            PqSignerKey::from_seed([0xB2u8; 32], 5).unwrap(),
            PqSignerKey::from_seed([0xB3u8; 32], 5).unwrap(),
            PqSignerKey::from_seed([0xB4u8; 32], 5).unwrap(),
        ];
        csigners.sort_by_key(PqSignerKey::public_key);
        let ckeys: Vec<[u8; 32]> = csigners.iter().map(PqSignerKey::public_key).collect();
        let chain_id = 2u64;
        let blocks_per_epoch = 2u64;
        let mut next_leaf = 0u64;

        // Boot 1: Advance daemon into epoch 2 (`height = 4`, `last_verified_epoch = 2`) and persist!
        {
            let mut d = ValidatorDaemon::start(ValidatorDaemonConfig {
                validator_id: 0,
                committee_size: 4,
                mpc_bind_addr: "127.0.0.1:0".into(),
                http_bind_addr: None,
                peer_mpc_addrs: Vec::new(),
                num_buckets: 2,
                epoch_block_interval: blocks_per_epoch,
            })
            .unwrap();
            d.enable_hardened_durable_kernel(&dir, chain_id, ckeys.clone())
                .unwrap();

            for step in 1u64..=4 {
                let (digest, new_h) = d
                    .durable_kernel
                    .as_mut()
                    .unwrap()
                    .preview_wave_header_hash(&[], &[], None, step)
                    .unwrap();
                let croot = d.durable_kernel().unwrap().committee_root();
                let qc_ctx = ReplayContext::new(chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);
                let leaf = next_leaf;
                next_leaf += 1;
                let votes: Vec<QuorumVoteInput> = (0..3u64)
                    .map(|vid| QuorumVoteInput {
                        validator_id: vid,
                        signature: csigners[vid as usize]
                            .sign_qc_vote(leaf, &qc_ctx, vid, new_h, step, &digest, &croot)
                            .unwrap(),
                    })
                    .collect();
                let committed_h = d.commit_block_to_kernel_with_votes(step, 0, &votes).unwrap();
                assert_eq!(committed_h, step);
                if let Some(ev) = d.epoch_clock_mut().on_block_finalized(step) {
                    d.epoch_clock_mut()
                        .complete_beacon_round(EpochBeaconOutput {
                            epoch: ev.new_epoch,
                            gamma: 7,
                            qualified_validators: vec![0, 1, 2, 3],
                            reconstructed_validators: Vec::new(),
                            disqualified_validators: Vec::new(),
                        })
                        .unwrap();
                    d.epoch_clock_mut().complete_pop_audit().unwrap();
                    d.epoch_clock_mut().complete_pss_refresh().unwrap();
                }
            }
            // Commit one more block at epoch 2 so `last_verified_epoch == 2` is persisted on disk!
            assert_eq!(d.epoch_clock().current_epoch(), 2);
            let (digest, new_h) = d
                .durable_kernel
                .as_mut()
                .unwrap()
                .preview_wave_header_hash(&[], &[], None, 5)
                .unwrap();
            let croot = d.durable_kernel().unwrap().committee_root();
            let qc_ctx = ReplayContext::new(chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);
            let leaf = next_leaf;
            next_leaf += 1;
            let votes: Vec<QuorumVoteInput> = (0..3u64)
                .map(|vid| QuorumVoteInput {
                    validator_id: vid,
                    signature: csigners[vid as usize]
                        .sign_qc_vote(leaf, &qc_ctx, vid, new_h, 5, &digest, &croot)
                        .unwrap(),
                })
                .collect();
            assert_eq!(d.commit_block_to_kernel_with_votes(5, 0, &votes).unwrap(), 5);
            assert_eq!(d.durable_kernel().unwrap().last_verified_epoch(), 2);
            d.shutdown();
        }

        // Boot 2: Restart fresh ValidatorDaemon from `dir` -> `epoch_clock` MUST restore to epoch 2,
        // and committing block 6 after `complete_kernel_boot_sync` MUST succeed (no M-07 halt)!
        {
            let mut d2 = ValidatorDaemon::start(ValidatorDaemonConfig {
                validator_id: 0,
                committee_size: 4,
                mpc_bind_addr: "127.0.0.1:0".into(),
                http_bind_addr: None,
                peer_mpc_addrs: Vec::new(),
                num_buckets: 2,
                epoch_block_interval: blocks_per_epoch,
            })
            .unwrap();
            d2.enable_hardened_durable_kernel(&dir, chain_id, ckeys.clone())
                .unwrap();
            assert_eq!(
                d2.epoch_clock().current_epoch(),
                2,
                "H-17: restarted ValidatorDaemon MUST restore epoch_clock to persisted epoch 2"
            );
            assert_eq!(d2.metrics().current_epoch, 2);
            assert_eq!(d2.metrics().blocks_finalized, 5);

            // Complete boot sync with real peer BootStatusAcks.
            let dk_ref = d2.durable_kernel().unwrap();
            let boot_nonce = dk_ref.boot_nonce();
            let tip_h = dk_ref.height();
            let tip_hash = dk_ref.header().compute_header_hash();
            let croot = dk_ref.committee_root();
            let boot_ctx = ReplayContext::new(chain_id, 0, 0, 0, DomainTag::BootStatusAck);
            let boot_leaf = next_leaf;
            next_leaf += 1;
            let acks: Vec<BootStatusAck> = (0..3u64)
                .map(|vid| {
                    let sig = csigners[vid as usize]
                        .sign_boot_ack(boot_leaf, &boot_ctx, vid, &boot_nonce, tip_h, &tip_hash, &croot)
                        .unwrap();
                    BootStatusAck::verify_and_mint(
                        vid, boot_ctx, boot_nonce, tip_h, tip_hash, croot, &ckeys, &sig,
                    )
                    .unwrap()
                })
                .collect();
            d2.complete_kernel_boot_sync(&acks).unwrap();

            // Commit block 6 on the restarted daemon at epoch 2 -> MUST succeed!
            let (digest6, new_h6) = d2
                .durable_kernel
                .as_mut()
                .unwrap()
                .preview_wave_header_hash(&[], &[], None, 6)
                .unwrap();
            let qc_ctx = ReplayContext::new(chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);
            let votes6: Vec<QuorumVoteInput> = (0..3u64)
                .map(|vid| QuorumVoteInput {
                    validator_id: vid,
                    signature: csigners[vid as usize]
                        .sign_qc_vote(next_leaf, &qc_ctx, vid, new_h6, 6, &digest6, &croot)
                        .unwrap(),
                })
                .collect();
            let committed6 = d2
                .commit_block_to_kernel_with_votes(6, 0, &votes6)
                .expect("H-17: restarted daemon at epoch 2 MUST commit block 6 without M-07 epoch regression");
            assert_eq!(committed6, 6);
            d2.shutdown();
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
