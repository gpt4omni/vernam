//! Replaceable Stateless RPC & Explorer Gateway for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code.
//!
//! # Security Invariant - Zero Custody / Zero Authority
//! Unlike the legacy single-process `TestnetServer`, [`StatelessRpcGateway`] holds:
//! - **ZERO user private keys or symmetric CW-MAC secrets**,
//! - **ZERO validator Shamir shares or block-sealing keys**,
//! - **ZERO faucet or epoch-minting authority**.
//!
//! It is a pure, replaceable stateless HTTP/JSON view and transaction relay onto `1..=K`
//! independent decentralized [`crate::p2p_node::P2pNode`] backends, backed by an embedded
//! 1-of-N [`LightClient`] so even if 99.9% of backend nodes lie or double-sign, the gateway
//! independently verifies headers, enforces finality locks, and exposes fraud alerts!

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Read, Write};
use std::net::{IpAddr, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::address::Network;
use crate::explorer_ui::VERNAM_EXPLORER_HTML;
use crate::http_fanout::{FanoutLimiter, FirstMatchOutcome, fanout_first_match, fanout_map};
use crate::ots_sig::SignedTx;
use crate::p2p_node::{DEFAULT_PEER_TIMEOUT, http_get, http_request, normalize_addr};
use crate::safety_finality::{
    BlockHeader, ConsensusAuthVerifier, EquivocationProof, FraudAction, FraudProof,
    HashOtsPublicKey, LightClient, QuorumCertificate, SafetyFreezeStatus, SubjectiveCheckpoint,
    ValidatorAuthRegistry, ValidatorVoteSig, VotePhase,
};
use crate::testnet_server::{
    DEFAULT_RATE_LIMIT_PER_SEC, IpRateLimiter, MAX_TRACKED_IPS,
    is_devnet_genesis_validator_pubkey, json_escape,
};

/// Hard cap on simultaneous inbound HTTP connections accepted by [`StatelessRpcGateway`].
pub const MAX_GATEWAY_CONCURRENT_CONNS: usize = 64;

/// Hard cap on simultaneous inbound HTTP connections from any single client IP (H-17).
pub const MAX_GATEWAY_CONNS_PER_IP: usize = 8;

/// Hard wall-clock deadline for reading a single HTTP request (Slowloris DoS defense).
const GATEWAY_HTTP_READ_DEADLINE: Duration = Duration::from_secs(5);

/// Maximum HTTP request header size accepted by the gateway (16 KiB).
const MAX_GATEWAY_HEADER_BYTES: usize = 16 * 1024;

/// Maximum HTTP header lines permitted per request (M-24 RFC 9112 hardening).
const MAX_GATEWAY_HEADER_COUNT: usize = 64;

/// Maximum HTTP request body size accepted by the gateway (256 KiB).
const MAX_GATEWAY_BODY_BYTES: usize = 256 * 1024;

/// Maximum query string length accepted on proxied read routes (HIGH-15).
const MAX_GATEWAY_QUERY_BYTES: usize = 256;

/// Maximum paginated header pages pulled per upstream node per sync cycle (HIGH-15).
const MAX_HEADER_SYNC_PAGES_PER_NODE: usize = 64;

/// Maximum header JSON objects parsed per upstream `/p2p/headers` page (M-14).
const MAX_HEADERS_PER_SYNC_PAGE: usize = 128;

/// Total wall-clock budget for multi-node upstream fanout and read failover per request (MED-03, M-14).
const GATEWAY_FANOUT_DEADLINE: Duration = Duration::from_secs(4);

/// Maximum concurrent outbound upstream HTTP requests per gateway broadcast or read-failover call.
const GATEWAY_FANOUT_MAX_CONCURRENCY: usize = 8;

/// Maximum concurrent upstream header-sync workers per background sync cycle.
const GATEWAY_HEADER_SYNC_MAX_CONCURRENCY: usize = 8;

/// Subsystem-wide hard cap on concurrent outbound fanout worker threads for gateway RPC calls.
static GATEWAY_FANOUT_LIMITER: FanoutLimiter = FanoutLimiter::new(64);

/// Subsystem-wide hard cap on concurrent background header-sync worker threads.
static GATEWAY_HEADER_SYNC_LIMITER: FanoutLimiter = FanoutLimiter::new(8);

fn is_http_tchar(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b'!' | b'#'
                | b'$'
                | b'%'
                | b'&'
                | b'\''
                | b'*'
                | b'+'
                | b'-'
                | b'.'
                | b'^'
                | b'_'
                | b'`'
                | b'|'
                | b'~'
        )
}

fn decode_hex_strict_gateway(s: &str) -> Option<Vec<u8>> {
    let trimmed = s.trim();
    let trimmed = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    let bytes = trimmed.as_bytes();
    if bytes.is_empty() || bytes.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = match pair[0] {
            b'0'..=b'9' => pair[0] - b'0',
            b'a'..=b'f' => pair[0] - b'a' + 10,
            b'A'..=b'F' => pair[0] - b'A' + 10,
            _ => return None,
        };
        let lo = match pair[1] {
            b'0'..=b'9' => pair[1] - b'0',
            b'a'..=b'f' => pair[1] - b'a' + 10,
            b'A'..=b'F' => pair[1] - b'A' + 10,
            _ => return None,
        };
        out.push((hi << 4) | lo);
    }
    Some(out)
}

fn encode_hex_gateway(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Strict top-level JSON object parser that rejects duplicate keys (eliminating parser
/// differentials vs `p2p_node.rs`, H-36) and extracts string and u64 fields cleanly.
struct StrictTopLevelJson {
    strings: BTreeMap<String, String>,
    u64s: BTreeMap<String, u64>,
}

fn parse_top_level_json_no_dups(body: &str) -> Result<StrictTopLevelJson, &'static str> {
    let bytes = body.as_bytes();
    let mut i = 0usize;
    let skip_ws = |idx: &mut usize| {
        while *idx < bytes.len() && matches!(bytes[*idx], b' ' | b'\t' | b'\r' | b'\n') {
            *idx += 1;
        }
    };
    let parse_str = |idx: &mut usize| -> Result<String, &'static str> {
        if *idx >= bytes.len() || bytes[*idx] != b'"' {
            return Err("expected JSON string");
        }
        *idx += 1;
        let mut out = String::new();
        while *idx < bytes.len() {
            let b = bytes[*idx];
            if b == b'"' {
                *idx += 1;
                return Ok(out);
            }
            if b == b'\\' {
                *idx += 1;
                if *idx >= bytes.len() {
                    return Err("unterminated JSON escape");
                }
                match bytes[*idx] {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    _ => return Err("unsupported JSON escape"),
                }
                *idx += 1;
            } else if b < 0x20 {
                return Err("control byte in JSON string");
            } else {
                let ch = body[*idx..].chars().next().ok_or("invalid UTF-8 in JSON")?;
                out.push(ch);
                *idx += ch.len_utf8();
            }
        }
        Err("unterminated JSON string")
    };

    skip_ws(&mut i);
    if i >= bytes.len() || bytes[i] != b'{' {
        return Err("expected JSON object");
    }
    i += 1;
    let mut seen_keys = BTreeSet::new();
    let mut strings = BTreeMap::new();
    let mut u64s = BTreeMap::new();
    let mut first = true;
    loop {
        skip_ws(&mut i);
        if i >= bytes.len() {
            return Err("unterminated JSON object");
        }
        if bytes[i] == b'}' {
            i += 1;
            break;
        }
        if !first {
            if bytes[i] != b',' {
                return Err("expected comma in JSON object");
            }
            i += 1;
            skip_ws(&mut i);
        }
        first = false;
        let key = parse_str(&mut i)?;
        if !seen_keys.insert(key.clone()) {
            return Err("duplicate JSON object key rejected");
        }
        skip_ws(&mut i);
        if i >= bytes.len() || bytes[i] != b':' {
            return Err("expected colon after JSON key");
        }
        i += 1;
        skip_ws(&mut i);
        if i >= bytes.len() {
            return Err("truncated JSON value");
        }
        if bytes[i] == b'"' {
            let val = parse_str(&mut i)?;
            strings.insert(key, val);
        } else if bytes[i] == b'{' || bytes[i] == b'[' {
            let mut sub = 1usize;
            i += 1;
            while i < bytes.len() && sub > 0 {
                if bytes[i] == b'"' {
                    let _ = parse_str(&mut i)?;
                } else if bytes[i] == b'{' || bytes[i] == b'[' {
                    sub += 1;
                    i += 1;
                } else if bytes[i] == b'}' || bytes[i] == b']' {
                    sub -= 1;
                    i += 1;
                } else {
                    i += 1;
                }
            }
            if sub != 0 {
                return Err("unterminated nested JSON value");
            }
        } else {
            let val_start = i;
            while i < bytes.len() && !matches!(bytes[i], b',' | b'}' | b' ' | b'\t' | b'\r' | b'\n') {
                i += 1;
            }
            let raw_tok = &body[val_start..i];
            if raw_tok.is_empty() {
                return Err("empty JSON token");
            }
            if raw_tok.bytes().all(|b| b.is_ascii_digit())
                && let Ok(v) = raw_tok.parse::<u64>()
            {
                u64s.insert(key, v);
            }
        }
    }
    skip_ws(&mut i);
    if i != bytes.len() {
        return Err("trailing characters after JSON object");
    }
    Ok(StrictTopLevelJson { strings, u64s })
}

/// Extract a single top-level string field strictly (rejecting duplicate keys, H-36).
fn extract_json_string_strict(body: &str, field: &str) -> Option<String> {
    parse_top_level_json_no_dups(body)
        .ok()
        .and_then(|obj| obj.strings.get(field).cloned())
}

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
/// Only holds public verification keys (`auth_registry`) and the embedded [`LightClient`].
#[derive(Debug)]
pub struct StatelessGatewayState {
    pub upstream_nodes: Vec<String>,
    pub light_client: LightClient,
    /// Public-only validator key registry for independent LightClient header & fraud verification (H-24).
    pub auth_registry: ValidatorAuthRegistry,
    pub broadcast_count: u64,
    pub fraud_relayed_count: u64,
    /// H-7: Proof IDs that were ACTUALLY accepted by at least one upstream P2P node
    /// (`accepted_nodes > 0`). Only proofs in this set short-circuit as `already_processed`.
    relayed_fraud_ids: BTreeSet<[u8; 32]>,
    /// M-02: Validator IDs whose equivocation proof has already been accepted by >= 1 upstream
    /// P2P node, preventing distinct-proof_id or post-eviction upstream fanout amplification.
    relayed_slashed_validators: BTreeSet<u64>,
    /// M-01: Monotonic state version incremented on every mutation to `light_client` or
    /// `auth_registry`, preventing TOCTOU clobbering during lock-free header sync.
    state_version: u64,
    /// MED-1: Per-upstream verified height cursor so locking height `H` from `node_A` NEVER skips
    /// inspecting `node_B`'s header/QC at height `H` (preserving 1-of-N conflicting-QC detection!).
    upstream_heights: BTreeMap<String, u64>,
    /// M-10: Configured network / chain_id pinned into `light_client` (strictly Mainnet under
    /// `--features mainnet`).
    network: Network,
    chain_id: u64,
}

impl StatelessGatewayState {
    pub fn new(config: &RpcGatewayConfig) -> Result<Self, String> {
        Self::new_for_network(config, Network::Mainnet)
    }

    /// M-10: Initialize [`StatelessGatewayState`] bound to an explicit [`Network`] (`chain_id`),
    /// enforcing `Network::Mainnet` under `--features mainnet` and configuring `light_client.set_chain_id`.
    pub fn new_for_network(config: &RpcGatewayConfig, network: Network) -> Result<Self, String> {
        if cfg!(feature = "mainnet") && network != Network::Mainnet {
            return Err(
                "M-10: non-mainnet Network is forbidden in StatelessRpcGateway under --features mainnet"
                    .to_string(),
            );
        }
        let chain_id = network.chain_id();
        let mut light_client =
            LightClient::new(config.committee_size).map_err(|e| format!("light client: {e}"))?;
        light_client.set_chain_id(chain_id);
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
        // H-31: NEVER auto-bootstrap publicly derivable devnet validator keys! Start with an empty
        // fail-closed registry until explicit operator validator public keys are installed via
        // `set_validator_pubkeys` / `StatelessRpcGateway::bind`.
        let auth_registry = ValidatorAuthRegistry::new();
        Ok(Self {
            upstream_nodes,
            light_client,
            auth_registry,
            broadcast_count: 0,
            fraud_relayed_count: 0,
            relayed_fraud_ids: BTreeSet::new(),
            relayed_slashed_validators: BTreeSet::new(),
            state_version: 0,
            upstream_heights: BTreeMap::new(),
            network,
            chain_id,
        })
    }

    /// Configured [`Network`] bound into the embedded [`LightClient`] (`M-10`).
    pub fn network(&self) -> Network {
        self.network
    }

    /// Configured replay-protection `chain_id` bound into the embedded [`LightClient`] (`M-10`).
    pub fn chain_id(&self) -> u64 {
        self.chain_id
    }

    /// Update the gateway's [`Network`] and propagate `network.chain_id()` into `light_client` (`M-10`).
    pub fn set_network(&mut self, network: Network) -> Result<(), String> {
        if cfg!(feature = "mainnet") && network != Network::Mainnet {
            return Err(
                "M-10: non-mainnet Network is forbidden in StatelessRpcGateway under --features mainnet"
                    .to_string(),
            );
        }
        self.network = network;
        self.chain_id = network.chain_id();
        self.light_client.set_chain_id(self.chain_id);
        self.state_version = self.state_version.wrapping_add(1);
        Ok(())
    }

    /// Configure an explicit `chain_id` on the embedded [`LightClient`] (`M-10`).
    pub fn set_chain_id(&mut self, chain_id: u64) -> Result<(), String> {
        if cfg!(feature = "mainnet") && chain_id != Network::Mainnet.chain_id() {
            return Err(format!(
                "M-10: chain_id {chain_id} != Mainnet ({}) is forbidden under --features mainnet",
                Network::Mainnet.chain_id()
            ));
        }
        self.chain_id = chain_id;
        self.light_client.set_chain_id(chain_id);
        self.state_version = self.state_version.wrapping_add(1);
        Ok(())
    }

    /// Replace the gateway's validator public-key registry with explicit operator keys (`C-13`),
    /// strictly rejecting publicly derivable devnet genesis keys (`L-07`) and committees with
    /// `< 4` distinct validator keys (`H-15`), and updating the embedded [`LightClient`] committee
    /// **in-place** so Emergency Safety Freeze, slashed equivocators, fraud logs, locked headers/QCs,
    /// `chain_id`, and `checkpoint_supply` anchors are NEVER wiped or unfrozen (`H-15`, `M-10`).
    pub fn set_validator_pubkeys(&mut self, keys: Vec<HashOtsPublicKey>) -> Result<(), String> {
        if keys.is_empty() {
            return Err("gateway validator public key registry must not be empty".to_string());
        }
        if keys.iter().any(is_devnet_genesis_validator_pubkey) {
            return Err(
                "L-07: publicly derivable devnet genesis validator keys are forbidden in gateway set_validator_pubkeys"
                    .to_string(),
            );
        }
        let mut reg = ValidatorAuthRegistry::new();
        let mut committee_ids = BTreeSet::new();
        for pk in keys {
            committee_ids.insert(pk.validator_id);
            reg.register_public_key(pk);
        }
        if committee_ids.len() < 4 {
            return Err(format!(
                "H-15: gateway requires at least 4 distinct validator keys (got {})",
                committee_ids.len()
            ));
        }
        // H-15: Update active committee IN-PLACE on `self.light_client` instead of constructing a
        // fresh `LightClient` so `safety_frozen`, `slashed_equivocators`, `fraud_log`,
        // `locked_headers`, `locked_qcs`, `checkpoint_supply`, and `chain_id` are 100% preserved!
        self.light_client.set_active_committee(committee_ids);
        self.light_client.set_chain_id(self.chain_id);
        self.auth_registry = reg;
        self.state_version = self.state_version.wrapping_add(1);
        Ok(())
    }

    /// Pin an operator [`SubjectiveCheckpoint`] into the embedded [`LightClient`] and advance
    /// `state_version` so concurrent lock-free header sync cannot clobber it (`M-01`).
    pub fn pin_checkpoint(&mut self, cp: SubjectiveCheckpoint) -> Result<(), String> {
        self.light_client
            .pin_checkpoint(cp)
            .map_err(|e| format!("checkpoint pin: {e}"))?;
        self.state_version = self.state_version.wrapping_add(1);
        Ok(())
    }

    /// H-15: Pin an operator [`SubjectiveCheckpoint`] with `(epoch, total_minted)` supply anchor
    /// so non-genesis checkpoints enforce exact supply bounds on `cp.height + 1` without stalling!
    pub fn pin_checkpoint_with_supply(
        &mut self,
        cp: SubjectiveCheckpoint,
        epoch: u64,
        total_minted: u64,
    ) -> Result<(), String> {
        self.light_client
            .pin_checkpoint_with_supply(cp, epoch, total_minted)
            .map_err(|e| format!("checkpoint pin with supply: {e}"))?;
        self.state_version = self.state_version.wrapping_add(1);
        Ok(())
    }

    /// H-15: Pin an operator [`SubjectiveCheckpoint`] with `(epoch, total_minted, minted_in_current_epoch)`.
    pub fn pin_checkpoint_with_supply_and_epoch_minted(
        &mut self,
        cp: SubjectiveCheckpoint,
        epoch: u64,
        total_minted: u64,
        minted_in_current_epoch: u64,
    ) -> Result<(), String> {
        self.light_client
            .pin_checkpoint_with_supply_and_epoch_minted(
                cp,
                epoch,
                total_minted,
                minted_in_current_epoch,
            )
            .map_err(|e| format!("checkpoint pin with supply/epoch minted: {e}"))?;
        self.state_version = self.state_version.wrapping_add(1);
        Ok(())
    }

    /// Current monotonic state version covering `light_client` and `auth_registry` (`M-01`).
    pub fn state_version(&self) -> u64 {
        self.state_version
    }

    /// Register a validator's PUBLIC Hash-OTS key so the embedded [`LightClient`] can
    /// independently verify upstream headers/QCs and 1-of-N fraud proofs (H-24).
    /// Rejects publicly derivable devnet genesis keys (`L-07`).
    pub fn try_register_validator_pubkey(&mut self, pk: HashOtsPublicKey) -> Result<(), String> {
        if is_devnet_genesis_validator_pubkey(&pk) {
            return Err(
                "L-07: publicly derivable devnet genesis validator key rejected in gateway"
                    .to_string(),
            );
        }
        self.auth_registry.register_public_key(pk);
        self.state_version = self.state_version.wrapping_add(1);
        Ok(())
    }

    /// Register a validator's PUBLIC Hash-OTS key so the embedded [`LightClient`] can
    /// independently verify upstream headers/QCs and 1-of-N fraud proofs (H-24).
    /// Silently refuses publicly derivable devnet genesis keys (`L-07`); prefer
    /// [`Self::try_register_validator_pubkey`] to inspect errors.
    pub fn register_validator_pubkey(&mut self, pk: HashOtsPublicKey) {
        let _ = self.try_register_validator_pubkey(pk);
    }

    /// Parse and cryptographically verify any `(header_hex, qc_hex)` objects returned by an
    /// upstream `/p2p/headers` JSON payload (supporting BOTH raw arrays `[...]` AND wrapped
    /// objects `{"headers":[...]}`) into the embedded [`LightClient`] (H-24, H-36, M-14).
    /// Returns the number of newly accepted verified headers.
    pub fn sync_headers_from_json(&mut self, json: &str) -> usize {
        let parsed = parse_headers_from_json_bounded(json, MAX_HEADERS_PER_SYNC_PAGE);
        let mut accepted = 0usize;
        for (hdr, qc) in parsed {
            if self
                .light_client
                .verify_and_accept_header(&hdr, &qc, &self.auth_registry)
                .is_ok()
            {
                accepted += 1;
            }
        }
        if accepted > 0 {
            self.state_version = self.state_version.wrapping_add(1);
        }
        accepted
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
            .map_err(|e| e.to_string())?;
        self.state_version = self.state_version.wrapping_add(1);
        Ok(())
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
        self.state_version = self.state_version.wrapping_add(1);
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
    per_ip: Arc<Mutex<BTreeMap<IpAddr, usize>>>,
    peer_ip: IpAddr,
}

impl Drop for GatewayConnSlotGuard {
    fn drop(&mut self) {
        {
            let mut map = lock_recover(&self.per_ip);
            if let Some(cnt) = map.get_mut(&self.peer_ip) {
                if *cnt <= 1 {
                    map.remove(&self.peer_ip);
                } else {
                    *cnt -= 1;
                }
            }
        }
        self.active.fetch_sub(1, Ordering::AcqRel);
    }
}

fn try_acquire_gateway_slot(
    active: &Arc<AtomicUsize>,
    per_ip: &Arc<Mutex<BTreeMap<IpAddr, usize>>>,
    peer_ip: IpAddr,
) -> Option<GatewayConnSlotGuard> {
    let mut cur = active.load(Ordering::Acquire);
    loop {
        if cur >= MAX_GATEWAY_CONCURRENT_CONNS {
            return None;
        }
        match active.compare_exchange_weak(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => break,
            Err(observed) => cur = observed,
        }
    }
    // H-17: Enforce per-IP concurrent connection cap so a single slow-client IP cannot
    // exhaust all 64 global gateway slots.
    {
        let mut map = lock_recover(per_ip);
        let cur_ip = map.get(&peer_ip).copied().unwrap_or(0);
        if cur_ip >= MAX_GATEWAY_CONNS_PER_IP
            || (cur_ip == 0 && map.len() >= MAX_TRACKED_IPS)
        {
            active.fetch_sub(1, Ordering::AcqRel);
            return None;
        }
        map.insert(peer_ip, cur_ip + 1);
    }
    Some(GatewayConnSlotGuard {
        active: Arc::clone(active),
        per_ip: Arc::clone(per_ip),
        peer_ip,
    })
}

impl StatelessRpcGateway {
    /// Bind a hardened [`StatelessRpcGateway`] requiring explicit non-empty operator validator
    /// public keys (strictly rejecting publicly derivable devnet genesis keys per H-31, and
    /// sizing the embedded `LightClient` to the exact committee size per H-30).
    pub fn bind(config: RpcGatewayConfig, keys: Vec<HashOtsPublicKey>) -> io::Result<Self> {
        Self::bind_for_network(config, keys, Network::Mainnet)
    }

    /// Bind a hardened [`StatelessRpcGateway`] for an explicit [`Network`] (`M-10`), requiring
    /// at least 4 distinct explicit operator validator public keys (`H-15`, `H-31`).
    pub fn bind_for_network(
        mut config: RpcGatewayConfig,
        keys: Vec<HashOtsPublicKey>,
        network: Network,
    ) -> io::Result<Self> {
        if keys.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "H-31: StatelessRpcGateway::bind requires non-empty explicit validator public keys",
            ));
        }
        if keys.iter().any(is_devnet_genesis_validator_pubkey) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "H-31: publicly derivable devnet genesis validator keys are forbidden in StatelessRpcGateway::bind",
            ));
        }
        let unique_vids: BTreeSet<u64> = keys.iter().map(|pk| pk.validator_id).collect();
        if unique_vids.len() < 4 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "H-15: StatelessRpcGateway::bind requires at least 4 distinct validator keys (got {})",
                    unique_vids.len()
                ),
            ));
        }
        config.committee_size = unique_vids.len();
        let mut gw_state = StatelessGatewayState::new_for_network(&config, network)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
        gw_state
            .set_validator_pubkeys(keys)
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

    /// Update the gateway's [`Network`] / `chain_id` on the embedded [`LightClient`] (`M-10`).
    pub fn set_network(&self, network: Network) -> Result<(), String> {
        lock_recover(&self.state).set_network(network)
    }

    /// Configure an explicit `chain_id` on the embedded [`LightClient`] (`M-10`).
    pub fn set_chain_id(&self, chain_id: u64) -> Result<(), String> {
        lock_recover(&self.state).set_chain_id(chain_id)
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

    /// Register a validator's public Hash-OTS key on the gateway's embedded [`LightClient`] (H-24).
    /// Rejects publicly derivable devnet genesis keys (`L-07`).
    pub fn try_register_validator_pubkey(&self, pk: HashOtsPublicKey) -> Result<(), String> {
        lock_recover(&self.state).try_register_validator_pubkey(pk)
    }

    /// Register a validator's public Hash-OTS key on the gateway's embedded [`LightClient`] (H-24).
    pub fn register_validator_pubkey(&self, pk: HashOtsPublicKey) {
        lock_recover(&self.state).register_validator_pubkey(pk);
    }

    /// Replace the gateway's validator public-key registry with explicit operator keys (`C-13`, `H-30`).
    pub fn set_validator_pubkeys(&self, keys: Vec<HashOtsPublicKey>) -> Result<(), String> {
        lock_recover(&self.state).set_validator_pubkeys(keys)
    }

    /// Bind a gateway requiring non-empty explicit operator validator public keys (`C-13`, `H-30`, `H-31`).
    pub fn bind_with_validator_keys(
        config: RpcGatewayConfig,
        keys: Vec<HashOtsPublicKey>,
    ) -> io::Result<Self> {
        Self::bind(config, keys)
    }

    /// Pull upstream `/p2p/headers?from=<tip+1>` in paginated chunks until caught up (H-24, HIGH-15).
    pub fn sync_upstream_headers_once(&self) -> usize {
        sync_upstream_headers_paginated(&self.state, None)
    }

    pub fn start(&self) -> io::Result<()> {
        let listener = lock_recover(&self.listener)
            .take()
            .ok_or_else(|| io::Error::new(io::ErrorKind::AlreadyExists, "already started"))?;
        let st = Arc::clone(&self.state);
        let shutdown = Arc::clone(&self.shutdown);
        let rate_limiter = Arc::clone(&self.rate_limiter);
        let h = thread::spawn(move || {
            // H-24 & HIGH-15: Spawn background paginated LightClient header-sync loop against
            // upstream `/p2p/headers?from=<tip+1>` so syncing never stalls past height 100.
            let sync_st = Arc::clone(&st);
            let sync_sd = Arc::clone(&shutdown);
            let sync_handle = thread::spawn(move || {
                while !sync_sd.load(Ordering::Acquire) {
                    let _ = sync_upstream_headers_paginated(&sync_st, Some(&sync_sd));
                    for _ in 0..20 {
                        if sync_sd.load(Ordering::Acquire) {
                            break;
                        }
                        thread::sleep(Duration::from_millis(100));
                    }
                }
            });

            let active_conns = Arc::new(AtomicUsize::new(0));
            let per_ip_conns: Arc<Mutex<BTreeMap<IpAddr, usize>>> =
                Arc::new(Mutex::new(BTreeMap::new()));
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
                        let Some(slot_guard) =
                            try_acquire_gateway_slot(&active_conns, &per_ip_conns, peer_addr.ip())
                        else {
                            write_gateway_response(
                                &mut stream,
                                "503 Service Unavailable",
                                "application/json",
                                "{\"error\":\"gateway saturated: max global or per-IP concurrent connections reached\"}",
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
            let _ = sync_handle.join();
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

/// M-14: Parse at most `max_items` `(BlockHeader, QuorumCertificate)` tuples from an upstream
/// `/p2p/headers` JSON payload (raw array `[...]` or wrapped `{"headers":[...]}`) strictly
/// OUTSIDE the global gateway mutex.
fn parse_headers_from_json_bounded(
    json: &str,
    max_items: usize,
) -> Vec<(BlockHeader, QuorumCertificate)> {
    let trimmed = json.trim();
    let scan_slice = if trimmed.starts_with('{')
        && extract_json_string_strict(trimmed, "header_hex").is_none()
    {
        if let Some(arr_start) = trimmed.find('[') {
            &trimmed[arr_start..]
        } else {
            trimmed
        }
    } else {
        trimmed
    };

    let mut parsed = Vec::new();
    let bytes = scan_slice.as_bytes();
    let mut pos = 0usize;
    let mut scanned = 0usize;
    while scanned < max_items
        && let Some(rel) = scan_slice[pos..].find('{')
    {
        let start = pos + rel;
        let mut depth = 0usize;
        let mut end = None;
        let mut in_str = false;
        let mut esc = false;
        for (offset, &b) in bytes[start..].iter().enumerate() {
            if in_str {
                if esc {
                    esc = false;
                } else if b == b'\\' {
                    esc = true;
                } else if b == b'"' {
                    in_str = false;
                }
                continue;
            }
            match b {
                b'"' => in_str = true,
                b'{' => depth += 1,
                b'}' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        end = Some(start + offset + 1);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(obj_end) = end else {
            break;
        };
        scanned += 1;
        let obj = &scan_slice[start..obj_end];
        if let (Some(h_hex), Some(q_hex)) = (
            extract_json_string_strict(obj, "header_hex"),
            extract_json_string_strict(obj, "qc_hex"),
        ) && let (Some(h_bytes), Some(q_bytes)) = (
            decode_hex_strict_gateway(&h_hex),
            decode_hex_strict_gateway(&q_hex),
        ) && let (Some(hdr), Some(qc)) = (
            BlockHeader::from_slice(&h_bytes),
            QuorumCertificate::from_bytes(&q_bytes),
        ) {
            parsed.push((hdr, qc));
        }
        pos = obj_end;
    }
    parsed
}

/// HIGH-15 & M-14: Paginate `/p2p/headers?from=<tip+1>` across each upstream node until caught up
/// or no further headers advance `LightClient::tip_height()`. Performs ALL untrusted JSON parsing
/// AND WOTS+ QC signature verification OUTSIDE the global gateway mutex so a malicious or slow
/// upstream can never starve concurrent `/health`, `/status`, or `/tx/signed` traffic.
fn sync_upstream_headers_paginated(
    state: &Arc<Mutex<StatelessGatewayState>>,
    shutdown: Option<&AtomicBool>,
) -> usize {
    let upstreams = lock_recover(state).upstream_nodes.clone();
    if upstreams.is_empty() {
        return 0;
    }

    let per_node_counts = fanout_map(
        &upstreams,
        GATEWAY_HEADER_SYNC_MAX_CONCURRENCY,
        &GATEWAY_HEADER_SYNC_LIMITER,
        None,
        shutdown,
        "vernam-gw-hdrsync",
        |node, _rem| {
            let mut node_total = 0usize;
            for _ in 0..MAX_HEADER_SYNC_PAGES_PER_NODE {
                if shutdown.is_some_and(|sd| sd.load(Ordering::Acquire)) {
                    return node_total;
                }
                let (
                    version_before,
                    tip_before,
                    cursor_before,
                    fraud_len_before,
                    checkpoints_before,
                    frozen_before,
                    slashed_before,
                    mut staged_lc,
                    snapshot_reg,
                ) = {
                    let guard = lock_recover(state);
                    let mut reg = ValidatorAuthRegistry::new();
                    for pk in guard.auth_registry.ots_keys.values() {
                        reg.register_public_key(pk.clone());
                    }
                    (
                        guard.state_version,
                        guard.light_client.tip_height(),
                        guard.upstream_heights.get(node).copied().unwrap_or(0),
                        guard.light_client.guard().fraud_log().len(),
                        guard.light_client.guard().checkpoints().len(),
                        guard.light_client.is_safety_frozen(),
                        guard.light_client.guard().slashed_equivocators().len(),
                        guard.light_client.clone(),
                        reg,
                    )
                };
                // MED-1: Query each upstream from ITS OWN verified cursor so locking height `H` from
                // `node_A` NEVER blinds the 1-of-N `LightClient` to a conflicting double-signed QC at
                // height `H` on secondary upstream `node_B`!
                let path = format!("/p2p/headers?from={}", cursor_before.saturating_add(1));
                match http_get(node, &path) {
                    Ok((200, body)) => {
                        // M-14 & C-08: Parse and verify completely outside the global mutex, AND
                        // NEVER discard `staged_lc` or conflicting `(hdr, qc)` tuples when a
                        // conflicting QC extracts equivocation proofs or latches Emergency Safety Freeze!
                        let candidates =
                            parse_headers_from_json_bounded(&body, MAX_HEADERS_PER_SYNC_PAGE);
                        let mut accepted_count = 0usize;
                        let mut max_inspected_h = cursor_before;
                        let mut replay_batch: Vec<(BlockHeader, QuorumCertificate)> = Vec::new();
                        for (hdr, qc) in candidates {
                            let hdr_h = hdr.height;
                            let step_frozen_before = staged_lc.is_safety_frozen();
                            let step_slashed_before =
                                staged_lc.guard().slashed_equivocators().len();
                            let step_fraud_before = staged_lc.guard().fraud_log().len();
                            let res = staged_lc.verify_and_accept_header(&hdr, &qc, &snapshot_reg);
                            let step_safety_changed = staged_lc.is_safety_frozen()
                                != step_frozen_before
                                || staged_lc.guard().slashed_equivocators().len()
                                    != step_slashed_before
                                || staged_lc.guard().fraud_log().len() != step_fraud_before;
                            if res.is_ok() {
                                accepted_count += 1;
                                max_inspected_h = max_inspected_h.max(hdr_h);
                                replay_batch.push((hdr, qc));
                            } else if step_safety_changed {
                                // C-08: Retain the conflicting `(hdr, qc)` so fallback replay on
                                // concurrent `state_version` bumps ALSO latches freeze & fraud proofs!
                                max_inspected_h = max_inspected_h.max(hdr_h);
                                replay_batch.push((hdr, qc));
                            } else if staged_lc
                                .guard()
                                .locked_header(hdr_h)
                                .is_some_and(|locked| locked.header_hash() == hdr.header_hash())
                            {
                                // Secondary upstream served the exact same already-locked header.
                                max_inspected_h = max_inspected_h.max(hdr_h);
                            }
                        }
                        let safety_changed = staged_lc.is_safety_frozen() != frozen_before
                            || staged_lc.guard().slashed_equivocators().len() != slashed_before
                            || staged_lc.guard().fraud_log().len() != fraud_len_before;
                        if accepted_count == 0
                            && !safety_changed
                            && max_inspected_h <= cursor_before
                        {
                            break;
                        }
                        let (accepted, now_frozen) = {
                            let mut guard = lock_recover(state);
                            if max_inspected_h > cursor_before {
                                let entry =
                                    guard.upstream_heights.entry(node.clone()).or_insert(0);
                                *entry = (*entry).max(max_inspected_h);
                            }
                            // M-01 / C-08: Commit `staged_lc` whenever version and pre-I/O invariants
                            // match, including freeze-only / equivocation-only transitions!
                            if guard.state_version == version_before
                                && guard.light_client.tip_height() == tip_before
                                && guard.light_client.guard().fraud_log().len() == fraud_len_before
                                && guard.light_client.guard().checkpoints().len()
                                    == checkpoints_before
                                && guard.light_client.is_safety_frozen() == frozen_before
                                && guard.light_client.guard().slashed_equivocators().len()
                                    == slashed_before
                            {
                                if accepted_count > 0 || safety_changed {
                                    guard.light_client = staged_lc;
                                    guard.state_version = guard.state_version.wrapping_add(1);
                                }
                                (accepted_count, guard.light_client.is_safety_frozen())
                            } else {
                                let fb = guard.light_client.is_safety_frozen();
                                let sb = guard.light_client.guard().slashed_equivocators().len();
                                let flb = guard.light_client.guard().fraud_log().len();
                                let mut n = 0usize;
                                let st_mut = &mut *guard;
                                for (hdr, qc) in replay_batch {
                                    if st_mut
                                        .light_client
                                        .verify_and_accept_header(&hdr, &qc, &st_mut.auth_registry)
                                        .is_ok()
                                    {
                                        n += 1;
                                    }
                                }
                                let fallback_safety_changed =
                                    st_mut.light_client.is_safety_frozen() != fb
                                        || st_mut
                                            .light_client
                                            .guard()
                                            .slashed_equivocators()
                                            .len()
                                            != sb
                                        || st_mut.light_client.guard().fraud_log().len() != flb;
                                if n > 0 || fallback_safety_changed {
                                    st_mut.state_version = st_mut.state_version.wrapping_add(1);
                                }
                                (n, st_mut.light_client.is_safety_frozen())
                            }
                        };
                        node_total += accepted;
                        if now_frozen || max_inspected_h <= cursor_before {
                            break;
                        }
                    }
                    _ => break,
                }
            }
            node_total
        },
    );

    per_node_counts.into_iter().flatten().sum()
}

fn multi_broadcast_json_nodes(
    upstream_nodes: &[String],
    endpoint: &str,
    signed_json: &str,
) -> BroadcastReceipt {
    let deadline = Instant::now() + GATEWAY_FANOUT_DEADLINE;
    let raw_results = fanout_map(
        upstream_nodes,
        GATEWAY_FANOUT_MAX_CONCURRENCY,
        &GATEWAY_FANOUT_LIMITER,
        Some(deadline),
        None,
        "vernam-gw-bcast",
        |node, remaining| {
            let timeout = remaining
                .map(|rem| DEFAULT_PEER_TIMEOUT.min(rem))
                .unwrap_or(DEFAULT_PEER_TIMEOUT);
            match http_request(
                node,
                "POST",
                endpoint,
                Some(signed_json.as_bytes()),
                Some("application/json"),
                timeout,
            ) {
                Ok((status, body)) => (node.clone(), status, body),
                Err(e) => (node.clone(), 502, e),
            }
        },
    );

    let mut accepted = 0usize;
    let mut responses = Vec::with_capacity(upstream_nodes.len());
    for (node, res_opt) in upstream_nodes.iter().zip(raw_results.into_iter()) {
        match res_opt {
            Some((addr, status, body)) => {
                if (200..300).contains(&status) {
                    accepted += 1;
                }
                responses.push((addr, status, body));
            }
            None => {
                responses.push((
                    node.clone(),
                    504,
                    "gateway fanout deadline exceeded".to_string(),
                ));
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
    if upstream_nodes.is_empty() {
        return Err("no upstream P2P nodes configured".to_string());
    }

    // M-14: Enforce aggregate wall-clock deadline across read failover attempts so a long list
    // of dead/slow upstreams cannot tie up worker slots for minutes.
    let deadline = Instant::now() + GATEWAY_FANOUT_DEADLINE;
    let path_owned = path.to_string();
    let outcome = fanout_first_match(
        upstream_nodes.to_vec(),
        GATEWAY_FANOUT_MAX_CONCURRENCY,
        &GATEWAY_FANOUT_LIMITER,
        Some(deadline),
        None,
        "vernam-gw-read",
        move |node, remaining| {
            let timeout = remaining
                .map(|rem| DEFAULT_PEER_TIMEOUT.min(rem))
                .unwrap_or(DEFAULT_PEER_TIMEOUT);
            http_request(node, "GET", &path_owned, None, None, timeout)
        },
        // MED-02: Only treat HTTP 200 as a healthy upstream response; fail over on 429/500/503/etc.
        |res| matches!(res, Ok((200, _))),
    );

    match outcome {
        FirstMatchOutcome::Matched { value, .. } => value,
        FirstMatchOutcome::NoMatch { results, timed_out } => {
            let mut last_err = "no upstream P2P nodes configured".to_string();
            let mut last_non_200: Option<(u16, String)> = None;
            for (node, res_opt) in upstream_nodes.iter().zip(results.into_iter()) {
                if let Some(res) = res_opt {
                    match res {
                        Ok((status, body)) => {
                            last_err = format!("upstream {node} returned HTTP {status}");
                            last_non_200 = Some((status, body));
                        }
                        Err(e) => last_err = e,
                    }
                }
            }
            if let Some((status, body)) = last_non_200 {
                return Ok((status, body));
            }
            if timed_out {
                return Err("M-14: gateway read failover deadline exceeded".to_string());
            }
            Err(last_err)
        }
    }
}

fn write_gateway_response(
    stream: &mut TcpStream,
    status_line: &str,
    content_type: &str,
    resp_body: &str,
) {
    // M-15: Defense-in-depth browser security headers (clickjacking, CSP with per-response
    // cryptographic script nonce on HTML explorer responses, Referrer-Policy, Cache-Control).
    let (body_cow, csp_header): (std::borrow::Cow<'_, str>, String) =
        if content_type.starts_with("text/html") {
            let mut nonce_bytes = [0u8; 16];
            crate::field::fill_os_random(&mut nonce_bytes);
            let nonce = encode_hex_gateway(&nonce_bytes);
            let replaced =
                resp_body.replacen("<script>", &format!("<script nonce=\"{nonce}\">"), 1);
            let csp = format!(
                "Content-Security-Policy: default-src 'self'; script-src 'nonce-{nonce}'; style-src 'self' 'unsafe-inline'; frame-ancestors 'none'; object-src 'none'; base-uri 'none'\r\n"
            );
            (std::borrow::Cow::Owned(replaced), csp)
        } else {
            let csp = "Content-Security-Policy: default-src 'none'; frame-ancestors 'none'; object-src 'none'; base-uri 'none'\r\n".to_string();
            (std::borrow::Cow::Borrowed(resp_body), csp)
        };
    let http = format!(
        "HTTP/1.1 {status_line}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nX-Content-Type-Options: nosniff\r\nX-Frame-Options: DENY\r\nReferrer-Policy: no-referrer\r\nCache-Control: no-store\r\n{csp_header}Connection: close\r\n\r\n{body_cow}",
        body_cow.len()
    );
    let _ = stream.write_all(http.as_bytes());
    let _ = stream.flush();
}

fn is_safe_gateway_query_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'=' | b'&' | b'_' | b'-' | b'.')
}

/// Bounded Slowloris-proof HTTP/1.1 request reader enforcing `GATEWAY_HTTP_READ_DEADLINE`,
/// `MAX_GATEWAY_HEADER_BYTES` (16 KiB), and `MAX_GATEWAY_BODY_BYTES` (256 KiB).
///
/// Returns `(method, path, validated_query, body)`.
fn read_gateway_http_request(
    stream: &mut TcpStream,
) -> Result<(String, String, Option<String>, String), (&'static str, &'static str)> {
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
    // M-24: Strict RFC 9112 request-line validation (single SP delimiters, no control bytes).
    if first.bytes().any(|b| b < 0x20 || b == 0x7F) {
        return Err(("400 Bad Request", "control byte in HTTP request line"));
    }
    let mut parts = first.split(' ');
    let method = parts
        .next()
        .filter(|m| !m.is_empty() && m.bytes().all(is_http_tchar))
        .ok_or(("400 Bad Request", "missing or invalid HTTP method"))?
        .to_string();
    let raw_target = parts
        .next()
        .filter(|t| !t.is_empty() && t.starts_with('/'))
        .ok_or(("400 Bad Request", "missing or invalid HTTP target"))?;
    let http_ver = parts
        .next()
        .ok_or(("400 Bad Request", "missing HTTP version"))?;
    if !(http_ver == "HTTP/1.1" || http_ver == "HTTP/1.0") || parts.next().is_some() {
        return Err(("400 Bad Request", "malformed HTTP request line"));
    }
    let (path, validated_query) = match raw_target.split_once('?') {
        Some((p, q)) => {
            if q.len() > MAX_GATEWAY_QUERY_BYTES
                || !q.bytes().all(is_safe_gateway_query_byte)
                || q.contains("..")
            {
                return Err(("400 Bad Request", "invalid or oversized HTTP query string"));
            }
            let q_opt = if q.is_empty() {
                None
            } else {
                Some(q.to_string())
            };
            (p.to_string(), q_opt)
        }
        None => (raw_target.to_string(), None),
    };

    let mut content_length: Option<usize> = None;
    let mut content_type: Option<String> = None;
    let mut host: Option<String> = None;
    let mut origin: Option<String> = None;
    let mut sec_fetch_site: Option<String> = None;
    let mut header_count = 0usize;
    for line in lines {
        if line.is_empty() {
            return Err(("400 Bad Request", "unexpected empty line inside HTTP headers"));
        }
        header_count += 1;
        if header_count > MAX_GATEWAY_HEADER_COUNT {
            return Err((
                "431 Request Header Fields Too Large",
                "too many HTTP header fields",
            ));
        }
        let Some((k, v)) = line.split_once(':') else {
            return Err(("400 Bad Request", "malformed HTTP header line"));
        };
        // M-24: RFC 9112 forbids whitespace before ':' (`Header : val`) and non-tchar header names!
        if k.is_empty() || !k.bytes().all(is_http_tchar) {
            return Err(("400 Bad Request", "invalid HTTP header name (RFC 9112)"));
        }
        if v.bytes().any(|b| (b < 0x20 && b != b'\t') || b == 0x7F) {
            return Err(("400 Bad Request", "control byte in HTTP header value"));
        }
        if k.eq_ignore_ascii_case("transfer-encoding") {
            return Err((
                "400 Bad Request",
                "Transfer-Encoding is not supported (request smuggling prevention)",
            ));
        }
        if k.eq_ignore_ascii_case("content-type") {
            if content_type.is_some() {
                return Err(("400 Bad Request", "L-07: duplicate Content-Type header rejected"));
            }
            content_type = Some(v.trim().to_string());
        } else if k.eq_ignore_ascii_case("host") {
            if host.is_some() {
                return Err(("400 Bad Request", "L-07: duplicate Host header rejected"));
            }
            host = Some(v.trim().to_string());
        } else if k.eq_ignore_ascii_case("origin") {
            if origin.is_some() {
                return Err(("400 Bad Request", "L-07: duplicate Origin header rejected"));
            }
            origin = Some(v.trim().to_string());
        } else if k.eq_ignore_ascii_case("sec-fetch-site") {
            if sec_fetch_site.is_some() {
                return Err(("400 Bad Request", "L-07: duplicate Sec-Fetch-Site header rejected"));
            }
            sec_fetch_site = Some(v.trim().to_string());
        }
        if k.eq_ignore_ascii_case("content-length") {
            if content_length.is_some() {
                return Err((
                    "400 Bad Request",
                    "duplicate Content-Length header rejected",
                ));
            }
            let cl_trim = v.trim();
            // M-24: Strict ASCII decimal digits only (reject leading '+' or signs!).
            if cl_trim.is_empty() || !cl_trim.bytes().all(|b| b.is_ascii_digit()) {
                return Err(("400 Bad Request", "invalid Content-Length (digits only)"));
            }
            let parsed = cl_trim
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

    // L-07: RFC 9112 requires a non-empty Host header on all HTTP/1.1 requests.
    if http_ver == "HTTP/1.1" && host.as_deref().is_none_or(|h| h.is_empty()) {
        return Err(("400 Bad Request", "L-07: HTTP/1.1 request missing Host header"));
    }

    // L-1: Validate `Host` header against loopback / local socket / configured allowlist
    // (`VRNM_GATEWAY_ALLOWED_HOSTS`) to defeat DNS-rebinding bypasses of browser Origin checks!
    if let Some(ref raw_host) = host {
        let h_trim = raw_host.trim();
        let host_only = if h_trim.starts_with('[') {
            h_trim
                .split_once(']')
                .map(|(inside, _)| &inside[1..])
                .unwrap_or(h_trim)
        } else if let Some((h, _port)) = h_trim.rsplit_once(':') {
            if h.contains(':') {
                h_trim
            } else {
                h
            }
        } else {
            h_trim
        };
        let is_loopback_host = host_only.eq_ignore_ascii_case("localhost")
            || host_only
                .parse::<std::net::IpAddr>()
                .is_ok_and(|ip| ip.is_loopback());
        let matches_local_sock = stream.local_addr().ok().is_some_and(|la| {
            host_only
                .parse::<std::net::IpAddr>()
                .is_ok_and(|ip| ip == la.ip())
        });
        let matches_env_allowlist = std::env::var("VRNM_GATEWAY_ALLOWED_HOSTS")
            .ok()
            .is_some_and(|list| {
                list.split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .any(|allowed| {
                        allowed.eq_ignore_ascii_case(h_trim)
                            || allowed.eq_ignore_ascii_case(host_only)
                    })
            });
        if !is_loopback_host && !matches_local_sock && !matches_env_allowlist {
            return Err((
                "403 Forbidden",
                "L-1: DNS-rebinding protection rejected disallowed Host header",
            ));
        }
    }

    // H-36: Enforce CSRF defenses on all mutating POST requests before routing!
    if method == "POST" {
        if let Some(ref sfs) = sec_fetch_site
            && sfs.eq_ignore_ascii_case("cross-site")
        {
            return Err(("403 Forbidden", "cross-site POST request rejected"));
        }
        if let Some(ref orig) = origin
            && !orig.is_empty()
        {
            let allowed_env = std::env::var("VRNM_CORS_ORIGIN").ok();
            let env_match = allowed_env.as_deref().is_some_and(|a| a == orig.as_str());
            let same_host = host.as_deref().is_some_and(|h| {
                orig.eq_ignore_ascii_case(&format!("http://{h}"))
                    || orig.eq_ignore_ascii_case(&format!("https://{h}"))
            });
            if !env_match && !same_host {
                return Err(("403 Forbidden", "cross-origin POST request rejected"));
            }
        }
        let ct_media = content_type
            .as_deref()
            .and_then(|ct| ct.split(';').next())
            .map(|m| m.trim().to_ascii_lowercase());
        if ct_media.as_deref() != Some("application/json") {
            return Err((
                "415 Unsupported Media Type",
                "POST requests require Content-Type: application/json",
            ));
        }
    }
    Ok((method, path, validated_query, body))
}

fn handle_gateway_conn(state: &Arc<Mutex<StatelessGatewayState>>, stream: &mut TcpStream) {
    let (method, path, query, body) = match read_gateway_http_request(stream) {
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
    let upstream_read_target = match query.as_deref() {
        Some(q) => format!("{path}?{q}"),
        None => path.clone(),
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
            concat!(
                "{\"status\":\"ok\",\"version\":\"",
                env!("CARGO_PKG_VERSION"),
                "\",\"mode\":\"stateless-rpc-gateway\",\"custodial_keys\":false}"
            )
            .to_string(),
        ),
        ("GET", "/status") | ("GET", "/finality/status") => {
            let guard = lock_recover(state);
            ("200 OK", "application/json", guard.status_json())
        }
        ("GET", "/p2p/peers") | ("GET", "/p2p/headers") | ("GET", "/validators") => {
            // H-36: Block untrusted upstream read routes with 503 when Emergency Safety Freeze is active!
            let (frozen, upstreams) = {
                let guard = lock_recover(state);
                (
                    guard.light_client.is_safety_frozen(),
                    guard.upstream_nodes.clone(),
                )
            };
            if frozen && path != "/p2p/peers" {
                (
                    "503 Service Unavailable",
                    "application/json",
                    "{\"error\":\"EMERGENCY SAFETY FREEZE active: refusing read query\",\"safety_frozen\":true}"
                        .to_string(),
                )
            } else {
                match query_first_healthy_nodes(&upstreams, &upstream_read_target) {
                    Ok((200, b)) => ("200 OK", "application/json", b),
                    Ok((_, b)) => ("502 Bad Gateway", "application/json", b),
                    Err(e) => (
                        "502 Bad Gateway",
                        "application/json",
                        format!("{{\"error\":\"{}\"}}", json_escape(&e)),
                    ),
                }
            }
        }
        ("GET", p) if p.starts_with("/account/") || p.starts_with("/balance/") => {
            // L-07: Strictly validate path suffix to prevent upstream path-traversal, percent
            // encoding tricks, fragment/query smuggling, or oversized proxy paths.
            let suffix = p
                .strip_prefix("/account/")
                .or_else(|| p.strip_prefix("/balance/"))
                .unwrap_or("");
            let suffix_valid = !suffix.is_empty()
                && suffix.len() <= 128
                && suffix
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'));
            if !suffix_valid {
                (
                    "400 Bad Request",
                    "application/json",
                    "{\"error\":\"L-07: invalid account or balance path identifier\"}".to_string(),
                )
            } else {
                // H-36: Block account/balance read queries with 503 when Emergency Safety Freeze is active!
                let (frozen, upstreams) = {
                    let guard = lock_recover(state);
                    (
                        guard.light_client.is_safety_frozen(),
                        guard.upstream_nodes.clone(),
                    )
                };
                if frozen {
                    (
                        "503 Service Unavailable",
                        "application/json",
                        "{\"error\":\"EMERGENCY SAFETY FREEZE active: refusing account/balance read\",\"safety_frozen\":true}"
                            .to_string(),
                    )
                } else {
                    match query_first_healthy_nodes(&upstreams, &upstream_read_target) {
                        Ok((200, b)) => ("200 OK", "application/json", b),
                        Ok((_, b)) => ("502 Bad Gateway", "application/json", b),
                        Err(e) => (
                            "502 Bad Gateway",
                            "application/json",
                            format!("{{\"error\":\"{}\"}}", json_escape(&e)),
                        ),
                    }
                }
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
            } else if path == "/fraud/submit" {
                // H-36 & M-21: Parse top-level JSON strictly rejecting duplicate keys (closing parser
                // differential vs p2p_node.rs), reconstruct/verify BOTH `proof_hex` AND
                // `header_a_hex + header_b_hex` locally into `guard.light_client`, and re-serialize
                // verified proofs via `EquivocationProof::to_compact_bytes()` into `{"proof_hex":"..."}`
                // before relaying to upstream P2pNodes at `/p2p/fraud`.
                let parsed_proof: Result<(FraudProof, Option<String>), &'static str> = match parse_top_level_json_no_dups(trimmed) {
                    Err(e) => Err(e),
                    Ok(obj) => {
                        let peer_addr = obj.strings.get("peer_addr").cloned();
                        if let Some(p_hex) = obj.strings.get("proof_hex") {
                            match decode_hex_strict_gateway(p_hex) {
                                Some(raw) => match EquivocationProof::from_compact_bytes(&raw) {
                                    Some(ep) => Ok((FraudProof::Equivocation(ep), peer_addr)),
                                    None => Err("proof_hex is not a valid EquivocationProof"),
                                },
                                None => Err("invalid hex in proof_hex"),
                            }
                        } else if let (Some(ha_hex), Some(hb_hex)) = (
                            obj.strings.get("header_a_hex"),
                            obj.strings.get("header_b_hex"),
                        ) {
                            let ha_raw = decode_hex_strict_gateway(ha_hex)
                                .ok_or("invalid hex in header_a_hex");
                            let hb_raw = decode_hex_strict_gateway(hb_hex)
                                .ok_or("invalid hex in header_b_hex");
                            let vid_res = obj
                                .u64s
                                .get("validator_id")
                                .copied()
                                .ok_or("header_a_hex+header_b_hex requires integer validator_id");
                            let sig_a_res = obj
                                .strings
                                .get("sig_a_hex")
                                .and_then(|s| decode_hex_strict_gateway(s))
                                .ok_or("header_a_hex+header_b_hex requires valid sig_a_hex");
                            let sig_b_res = obj
                                .strings
                                .get("sig_b_hex")
                                .and_then(|s| decode_hex_strict_gateway(s))
                                .ok_or("header_a_hex+header_b_hex requires valid sig_b_hex");
                            match (ha_raw, hb_raw, vid_res, sig_a_res, sig_b_res) {
                                (Ok(ha_b), Ok(hb_b), Ok(vid), Ok(sa_b), Ok(sb_b)) => {
                                    match (
                                        BlockHeader::from_slice(&ha_b),
                                        BlockHeader::from_slice(&hb_b),
                                    ) {
                                        (Some(ha), Some(hb)) => {
                                            let phase = obj
                                                .u64s
                                                .get("phase")
                                                .and_then(|&v| u8::try_from(v).ok())
                                                .and_then(VotePhase::from_u8)
                                                .unwrap_or(VotePhase::Commit);
                                            let phase_b = obj
                                                .u64s
                                                .get("phase_b")
                                                .and_then(|&v| u8::try_from(v).ok())
                                                .and_then(VotePhase::from_u8);
                                            let ep = EquivocationProof {
                                                validator_id: vid,
                                                height: ha.height,
                                                view_a: ha.view,
                                                view_b: hb.view,
                                                phase,
                                                phase_b,
                                                header_a: ha,
                                                sig_a: ValidatorVoteSig {
                                                    validator_id: vid,
                                                    ots_sig_bytes: sa_b,
                                                    uss_tag: None,
                                                },
                                                header_b: hb,
                                                sig_b: ValidatorVoteSig {
                                                    validator_id: vid,
                                                    ots_sig_bytes: sb_b,
                                                    uss_tag: None,
                                                },
                                            };
                                            Ok((FraudProof::Equivocation(ep), peer_addr))
                                        }
                                        _ => Err("malformed BlockHeader in header_a_hex or header_b_hex"),
                                    }
                                }
                                (Err(e), _, _, _, _)
                                | (_, Err(e), _, _, _)
                                | (_, _, Err(e), _, _)
                                | (_, _, _, Err(e), _)
                                | (_, _, _, _, Err(e)) => Err(e),
                            }
                        } else {
                            Err(
                                "fraud submission must include valid JSON string field proof_hex or verifiable header_a_hex+header_b_hex+sig_a_hex+sig_b_hex+validator_id",
                            )
                        }
                    }
                };

                match parsed_proof {
                    Err(msg) => (
                        "400 Bad Request",
                        "application/json",
                        format!("{{\"error\":\"{}\"}}", json_escape(msg)),
                    ),
                    Ok((fp, peer_addr)) => {
                        // M-21: Canonicalize verified EquivocationProof to `{"proof_hex":"..."}`
                        // so upstream P2pNodes at `/p2p/fraud` accept expanded submissions cleanly!
                        let relay_body_res: Result<String, String> = match &fp {
                            FraudProof::Equivocation(ep) => ep
                                .to_compact_bytes()
                                .map(|compact| {
                                    let compact_hex = encode_hex_gateway(&compact);
                                    if let Some(ref pa) = peer_addr {
                                        format!(
                                            "{{\"proof_hex\":\"{}\",\"peer_addr\":\"{}\"}}",
                                            compact_hex,
                                            json_escape(pa)
                                        )
                                    } else {
                                        format!("{{\"proof_hex\":\"{compact_hex}\"}}")
                                    }
                                })
                                .map_err(|e| format!("failed to encode compact EquivocationProof: {e}")),
                            _ => Ok(body.clone()),
                        };
                        match relay_body_res {
                            Err(msg) => (
                                "400 Bad Request",
                                "application/json",
                                format!("{{\"error\":\"{}\"}}", json_escape(&msg)),
                            ),
                            Ok(relay_body) => {
                                let pid = fp.proof_id();
                                let eq_vid = match &fp {
                                    FraudProof::Equivocation(ep) => Some(ep.validator_id),
                                    _ => None,
                                };
                                let mut local_ingested = false;
                                let mut already_processed = false;
                                let mut missing_key_err = false;
                                let mut auth_sig_err: Option<String> = None;
                                let mut local_err: Option<String> = None;
                                // M-02: Clone ONLY the target validator's public key under the
                                // mutex, then run expensive WOTS+ `ep.verify()` COMPLETELY OUTSIDE
                                // the global gateway mutex so invalid proof floods never stall
                                // concurrent /health, /status, or /tx/signed routes!
                                let (has_key, verify_reg_opt) = {
                                    let guard = lock_recover(state);
                                    match &fp {
                                        FraudProof::Equivocation(ep) => {
                                            if let Some(pk) =
                                                guard.auth_registry.ots_keys.get(&ep.validator_id)
                                            {
                                                let mut temp_reg = ValidatorAuthRegistry::new();
                                                temp_reg.register_public_key(pk.clone());
                                                (true, Some(temp_reg))
                                            } else {
                                                (false, None)
                                            }
                                        }
                                        _ => (!guard.auth_registry.ots_keys.is_empty(), None),
                                    }
                                };
                                // C-13: Strict fail-closed! NEVER skip LightClient verification or
                                // blindly relay unverified fraud proofs when validator key is missing!
                                if !has_key {
                                    missing_key_err = true;
                                } else if let (FraudProof::Equivocation(ep), Some(temp_reg)) =
                                    (&fp, verify_reg_opt.as_ref())
                                {
                                    // H-18 & M-02: Verify cryptographic WOTS+ signatures OUTSIDE
                                    // the global mutex before mutating LightClient!
                                    if let Err(e) = ep.verify(temp_reg) {
                                        auth_sig_err = Some(e.to_string());
                                    }
                                }

                                let upstreams = if missing_key_err || auth_sig_err.is_some() {
                                    Vec::new()
                                } else {
                                    let mut guard = lock_recover(state);
                                    let st_mut = &mut *guard;
                                    // Re-check key presence in case of concurrent committee rotation.
                                    let still_has_key = match &fp {
                                        FraudProof::Equivocation(ep) => {
                                            st_mut.auth_registry.has_validator(ep.validator_id)
                                        }
                                        _ => !st_mut.auth_registry.ots_keys.is_empty(),
                                    };
                                    if !still_has_key {
                                        missing_key_err = true;
                                    } else {
                                        match st_mut
                                            .light_client
                                            .apply_fraud_proof(fp, &st_mut.auth_registry)
                                        {
                                            Ok(FraudAction::AlreadyProcessed) => {
                                                // H-7, MED-03 & M-02: Short-circuit if this proof_id
                                                // OR this already-slashed validator was previously
                                                // accepted by >= 1 upstream node, preventing distinct
                                                // proof_id or post-eviction upstream amplification!
                                                already_processed = st_mut
                                                    .relayed_fraud_ids
                                                    .contains(&pid)
                                                    || eq_vid.is_some_and(|v| {
                                                        st_mut
                                                            .relayed_slashed_validators
                                                            .contains(&v)
                                                    });
                                                local_ingested = true;
                                            }
                                            Ok(_) => {
                                                st_mut.state_version =
                                                    st_mut.state_version.wrapping_add(1);
                                                local_ingested = true;
                                            }
                                            Err(e) => {
                                                local_err = Some(e.to_string());
                                            }
                                        }
                                    }
                                    guard.upstream_nodes.clone()
                                };

                                if missing_key_err {
                                    (
                                        "401 Unauthorized",
                                        "application/json",
                                        "{\"error\":\"validator public key not registered in gateway auth_registry; refusing unverified fraud submission\"}"
                                            .to_string(),
                                    )
                                } else if let Some(err_msg) = auth_sig_err {
                                    (
                                        "401 Unauthorized",
                                        "application/json",
                                        format!(
                                            "{{\"error\":\"H-18: cryptographic fraud signature verification failed: {}\"}}",
                                            json_escape(&err_msg)
                                        ),
                                    )
                                } else if let Some(err_msg) = local_err {
                                    (
                                        "400 Bad Request",
                                        "application/json",
                                        format!(
                                            "{{\"error\":\"local light-client fraud verification failed: {}\"}}",
                                            json_escape(&err_msg)
                                        ),
                                    )
                                } else if already_processed {
                                    (
                                        "200 OK",
                                        "application/json",
                                        "{\"status\":\"already_processed\",\"local_light_client_verified\":true,\"attempted_nodes\":0,\"accepted_nodes\":0}"
                                            .to_string(),
                                    )
                                } else {
                                    let rcpt = multi_broadcast_json_nodes(&upstreams, target, &relay_body);
                                    if rcpt.accepted_nodes > 0 {
                                        let mut guard = lock_recover(state);
                                        if guard.relayed_fraud_ids.len() >= 16_384
                                            && let Some(&first) = guard.relayed_fraud_ids.iter().next()
                                        {
                                            guard.relayed_fraud_ids.remove(&first);
                                        }
                                        guard.relayed_fraud_ids.insert(pid);
                                        if let Some(vid) = eq_vid {
                                            guard.relayed_slashed_validators.insert(vid);
                                        }
                                        guard.fraud_relayed_count =
                                            guard.fraud_relayed_count.saturating_add(1);
                                        (
                                            "200 OK",
                                            "application/json",
                                            format!(
                                                "{{\"status\":\"relayed\",\"local_light_client_verified\":{},\"attempted_nodes\":{},\"accepted_nodes\":{}}}",
                                                local_ingested, rcpt.attempted_nodes, rcpt.accepted_nodes
                                            ),
                                        )
                                    } else {
                                        // M-21 & H-7: Never falsely report 200 OK "relayed" or mark
                                        // `relayed_fraud_ids` when 0 upstreams accepted!
                                        (
                                            "502 Bad Gateway",
                                            "application/json",
                                            format!(
                                                "{{\"error\":\"upstream relay failed: zero P2P nodes accepted fraud proof\",\"status\":\"upstream_rejected\",\"local_light_client_verified\":{},\"attempted_nodes\":{},\"accepted_nodes\":0}}",
                                                local_ingested, rcpt.attempted_nodes
                                            ),
                                        )
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                // H-29: Check freeze status & clone upstreams, then DROP Mutex BEFORE blocking TCP I/O!
                let (frozen, upstreams) = {
                    let guard = lock_recover(state);
                    (
                        guard.light_client.is_safety_frozen(),
                        guard.upstream_nodes.clone(),
                    )
                };
                if frozen {
                    (
                        "503 Service Unavailable",
                        "application/json",
                        "{\"error\":\"EMERGENCY SAFETY FREEZE active: refusing tx broadcast\"}"
                            .to_string(),
                    )
                } else {
                    // MED-03: Parse and structurally validate `SignedTx` BEFORE fanning out to
                    // upstream P2P nodes so invalid JSON/garbage payloads cannot pin worker slots.
                    let validated_tx = parse_top_level_json_no_dups(trimmed).and_then(|obj| {
                        let tx_hex = obj
                            .strings
                            .get("signed_tx_hex")
                            .ok_or("POST /tx/signed requires JSON string field signed_tx_hex")?;
                        let raw = decode_hex_strict_gateway(tx_hex)
                            .ok_or("invalid hex in signed_tx_hex")?;
                        SignedTx::from_bytes(&raw)
                            .map_err(|_| "malformed SignedTx binary payload in signed_tx_hex")?;
                        Ok(())
                    });
                    if let Err(err_msg) = validated_tx {
                        (
                            "400 Bad Request",
                            "application/json",
                            format!("{{\"error\":\"{}\"}}", json_escape(err_msg)),
                        )
                    } else {
                        let rcpt = multi_broadcast_json_nodes(&upstreams, target, &body);
                        if rcpt.accepted_nodes > 0 {
                            let mut guard = lock_recover(state);
                            guard.broadcast_count = guard.broadcast_count.saturating_add(1);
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
    use crate::p2p_node::{BlockSealKey, P2pNode, P2pNodeConfig, http_post_json};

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

        let gw_keys: Vec<HashOtsPublicKey> = (0..4u64)
            .map(|vid| {
                crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                    vid,
                    [0x70 + vid as u8; 32],
                    4,
                )
                .public_key()
            })
            .collect();
        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: vec![p2p.local_addr().to_string()],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            gw_keys,
        )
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

        // H-29 & M-24: Reject Transfer-Encoding, duplicate Content-Length, leading '+',
        // whitespace before ':', control chars, and malformed headers!
        for smuggle in [
            "POST /tx/signed HTTP/1.1\r\nTransfer-Encoding: chunked\r\nContent-Length: 4\r\n\r\n0\r\n\r\n",
            "POST /tx/signed HTTP/1.1\r\nContent-Length: 2\r\nContent-Length: 4\r\n\r\n{}",
            "POST /tx/signed HTTP/1.1\r\nContent-Length : 2\r\n\r\n{}",
            "POST /tx/signed HTTP/1.1\r\nContent-Length: +2\r\n\r\n{}",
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

    #[test]
    fn test_h24_m24_gateway_fraud_freeze_and_strict_json_validation() {
        use crate::safety_finality::{HashOtsValidatorKey, VotePhase};

        let k0 = HashOtsValidatorKey::from_seed_with_height(0, [0xA0; 32], 4);
        let k1 = HashOtsValidatorKey::from_seed_with_height(1, [0xA1; 32], 4);
        let k2 = HashOtsValidatorKey::from_seed_with_height(2, [0xA2; 32], 4);
        let k3 = HashOtsValidatorKey::from_seed_with_height(3, [0xA3; 32], 4);
        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: Vec::new(),
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            vec![
                k0.public_key(),
                k1.public_key(),
                k2.public_key(),
                k3.public_key(),
            ],
        )
        .expect("bind gateway");
        gw.start().expect("start gateway");
        let gw_addr = gw.local_addr().to_string();

        // M-24: Fake substring `"proof_hex"` inside an unrelated string value MUST be rejected with 400!
        let (st_bad, _) = http_post_json(
            &gw_addr,
            "/fraud/submit",
            "{\"note\":\"contains \\\"proof_hex\\\" as value\"}",
        )
        .unwrap();
        assert_eq!(st_bad, 400);

        // H-24: Submitting valid equivocation proofs for 2 of 4 validators (>= f+1) triggers
        // Emergency Safety Freeze locally on LightClient, blocking POST /tx/signed with 503!
        for (vid, sk) in [(0u64, &k0), (1u64, &k1)] {
            let ha = BlockHeader {
                height: 1,
                view: 0,
                epoch: 1,
                shard_id: 0,
                proposer_id: 0,
                prev_header_hash: [0u8; 32],
                tx_root: [0x11; 32],
                state_root: [0x11; 32],
                nullifier_root: [0u8; 32],
                validator_set_root: [0u8; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 1_700_000_000,
            };
            let mut hb = ha.clone();
            hb.state_root = [0x22; 32];
            let sa = sk.sign_message(&ha.vote_sign_bytes(VotePhase::Commit));
            let sb = sk.sign_message(&hb.vote_sign_bytes(VotePhase::Commit));
            let ep = EquivocationProof {
                validator_id: vid,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: Some(VotePhase::Commit),
                header_a: ha,
                header_b: hb,
                sig_a: sa,
                sig_b: sb,
            };
            let hex_proof: String = ep
                .to_compact_bytes()
                .expect("compact bytes")
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            let (st_f, body_f) = http_post_json(
                &gw_addr,
                "/fraud/submit",
                &format!("{{\"proof_hex\":\"{hex_proof}\"}}"),
            )
            .unwrap();
            // M-21: With zero upstream P2P nodes accepting, gateway returns 502 while still
            // locally verifying and applying the fraud proof into LightClient!
            assert_eq!(st_f, 502, "expected 502 with zero upstreams: {body_f}");
            assert!(body_f.contains("\"local_light_client_verified\":true"));
            assert!(body_f.contains("\"accepted_nodes\":0"));
        }

        let (st_tx, body_tx) = http_post_json(&gw_addr, "/tx/signed", "{\"tx\":\"dummy\"}").unwrap();
        assert_eq!(st_tx, 503, "frozen gateway must refuse /tx/signed: {body_tx}");
        assert!(body_tx.contains("EMERGENCY SAFETY FREEZE"));

        gw.stop();
    }

    #[test]
    fn test_h36_gateway_csrf_wrapped_headers_sync_fraud_freeze_and_read_503() {
        use crate::safety_finality::HashOtsValidatorKey;

        let k0 = HashOtsValidatorKey::from_seed_with_height(0, [0xD0; 32], 4);
        let k1 = HashOtsValidatorKey::from_seed_with_height(1, [0xD1; 32], 4);
        let k2 = HashOtsValidatorKey::from_seed_with_height(2, [0xD2; 32], 4);
        let k3 = HashOtsValidatorKey::from_seed_with_height(3, [0xD3; 32], 4);
        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                upstream_nodes: vec!["127.0.0.1:1".to_string()],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            vec![
                k0.public_key(),
                k1.public_key(),
                k2.public_key(),
                k3.public_key(),
            ],
        )
        .expect("bind gateway");

        // 1. H-36: sync_headers_from_json must parse wrapped {"headers":[...]} JSON objects!
        let h1 = BlockHeader {
            shard_id: 0,
            height: 1,
            view: 0,
            epoch: 0,
            proposer_id: 0,
            timestamp_secs: 1_700_000_000,
            prev_header_hash: [0u8; 32],
            state_root: [0x11; 32],
            tx_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            validator_set_root: [0x44; 32],
            total_minted: 1_000,
            total_burned: 0,
            circulating_supply: 1_000,
        };
        let vote_bytes = h1.vote_sign_bytes(VotePhase::HeaderFinality);
        let qc1 = QuorumCertificate {
            height: 1,
            view: 0,
            header_hash: h1.header_hash(),
            phase: VotePhase::HeaderFinality,
            signatures: vec![
                k0.sign_message(&vote_bytes),
                k1.sign_message(&vote_bytes),
                k2.sign_message(&vote_bytes),
            ],
        };
        let to_hex = |b: &[u8]| -> String { b.iter().map(|x| format!("{x:02x}")).collect() };
        let wrapped_json = format!(
            "{{\"headers\":[{{\"header_hex\":\"{}\",\"qc_hex\":\"{}\"}}]}}",
            to_hex(&h1.to_bytes()),
            to_hex(&qc1.to_bytes()),
        );
        let synced = lock_recover(&gw.state).sync_headers_from_json(&wrapped_json);
        assert_eq!(synced, 1, "H-36: wrapped headers JSON must ingest 1 verified header");

        gw.start().expect("start gateway");
        let gw_addr = gw.local_addr().to_string();

        // 2. H-36: text/plain POST -> 415; Sec-Fetch-Site: cross-site -> 403.
        {
            let mut s = TcpStream::connect(gw.local_addr()).unwrap();
            s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
            s.write_all(b"POST /fraud/submit HTTP/1.1\r\nHost: localhost\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\n{}")
                .unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            assert!(resp.starts_with("HTTP/1.1 415"), "H-36: gateway text/plain must return 415: {resp}");
        }
        {
            let mut s = TcpStream::connect(gw.local_addr()).unwrap();
            s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
            s.write_all(b"POST /fraud/submit HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nSec-Fetch-Site: cross-site\r\nContent-Length: 2\r\n\r\n{}")
                .unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            assert!(resp.starts_with("HTTP/1.1 403"), "H-36: gateway cross-site must return 403: {resp}");
        }

        // 3. H-36: Duplicate top-level JSON keys in POST /fraud/submit -> 400!
        let (st_dup, _) = http_post_json(
            &gw_addr,
            "/fraud/submit",
            r#"{"proof_hex":"00","proof_hex":"11"}"#,
        )
        .unwrap();
        assert_eq!(st_dup, 400, "H-36: duplicate JSON keys must return 400");

        // 4. H-36: header_a_hex + header_b_hex submission verifies locally & triggers freeze,
        //          and ALL read routes (/p2p/headers, /validators, /account/1, /balance/1) return 503!
        let mut h_alt = h1.clone();
        h_alt.height = 2;
        let mut h_conflict = h_alt.clone();
        h_conflict.state_root = [0x99; 32];
        for (vid, sk) in [(0u64, &k0), (1u64, &k1)] {
            let sa = sk.sign_message(&h_alt.vote_sign_bytes(VotePhase::Commit));
            let sb = sk.sign_message(&h_conflict.vote_sign_bytes(VotePhase::Commit));
            let payload = format!(
                "{{\"validator_id\":{},\"phase\":3,\"header_a_hex\":\"{}\",\"header_b_hex\":\"{}\",\"sig_a_hex\":\"{}\",\"sig_b_hex\":\"{}\"}}",
                vid,
                to_hex(&h_alt.to_bytes()),
                to_hex(&h_conflict.to_bytes()),
                to_hex(&sa.ots_sig_bytes),
                to_hex(&sb.ots_sig_bytes),
            );
            let (st_f, body_f) = http_post_json(&gw_addr, "/fraud/submit", &payload).unwrap();
            // M-21: Unreachable upstream (127.0.0.1:1) yields 502, while local LightClient still freezes.
            assert_eq!(st_f, 502, "M-21 expected 502 when upstream unreachable: {body_f}");
            assert!(body_f.contains("\"local_light_client_verified\":true"));
            assert!(body_f.contains("\"accepted_nodes\":0"));
        }

        for path in ["/p2p/headers", "/validators", "/account/1", "/balance/1"] {
            let (st_r, body_r) = http_get(&gw_addr, path).unwrap();
            assert_eq!(
                st_r, 503,
                "H-36: frozen gateway read route {path} must return 503: {body_r}"
            );
        }

        gw.stop();
    }

    #[test]
    fn test_c13_gateway_never_boots_empty_and_rejects_unregistered_fraud_401() {
        use crate::safety_finality::HashOtsValidatorKey;

        // 1. bind / bind_with_validator_keys MUST reject empty keys AND publicly derivable devnet keys (H-31)!
        let err_empty = StatelessRpcGateway::bind_with_validator_keys(
            RpcGatewayConfig::default(),
            Vec::new(),
        );
        assert!(
            err_empty.is_err(),
            "C-13/H-31: gateway bind must fail closed on empty keys"
        );
        let err_devnet = StatelessRpcGateway::bind(
            RpcGatewayConfig::default(),
            crate::testnet_server::devnet_genesis_validator_pubkeys(4),
        );
        assert!(
            err_devnet.is_err(),
            "H-31: gateway bind must reject publicly derivable devnet validator keys"
        );

        // 2. Explicit operator validator keys bind cleanly (4 validators).
        let op_keys: Vec<HashOtsPublicKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0xB0 + vid as u8; 32], 4).public_key())
            .collect();
        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: Vec::new(),
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            op_keys,
        )
        .expect("bind gateway");
        assert_eq!(
            gw.state().lock().unwrap().auth_registry.ots_keys.len(),
            4,
            "C-13: gateway must never boot with an empty ValidatorAuthRegistry"
        );
        gw.start().expect("start gateway");
        let gw_addr = gw.local_addr().to_string();

        // 3. Fraud proof for an UNREGISTERED validator (vid = 99) MUST fail closed with 401
        //    and NEVER be relayed!
        let k99 = HashOtsValidatorKey::from_seed_with_height(99, [0x99; 32], 4);
        let ha = BlockHeader {
            height: 1,
            view: 0,
            epoch: 1,
            shard_id: 0,
            proposer_id: 0,
            prev_header_hash: [0u8; 32],
            tx_root: [0x11; 32],
            state_root: [0x11; 32],
            nullifier_root: [0u8; 32],
            validator_set_root: [0u8; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_000,
        };
        let mut hb = ha.clone();
        hb.state_root = [0x22; 32];
        let ep = EquivocationProof {
            validator_id: 99,
            height: 1,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: Some(VotePhase::Commit),
            sig_a: k99.sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
            sig_b: k99.sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
            header_a: ha,
            header_b: hb,
        };
        let hex_proof: String = ep
            .to_compact_bytes()
            .unwrap()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let (st_unreg, body_unreg) = http_post_json(
            &gw_addr,
            "/fraud/submit",
            &format!("{{\"proof_hex\":\"{hex_proof}\"}}"),
        )
        .unwrap();
        assert_eq!(
            st_unreg, 401,
            "C-13: fraud proof for unregistered validator must return 401: {body_unreg}"
        );
        assert_eq!(
            gw.state().lock().unwrap().fraud_relayed_count,
            0,
            "C-13: unverified fraud proof must NEVER be relayed"
        );
        gw.stop();
    }

    #[test]
    fn test_m21_expanded_fraud_reserializes_to_compact_proof_hex_and_surfaces_502_on_zero_accept() {
        use crate::p2p_node::{P2pNode, P2pNodeConfig};
        use crate::safety_finality::HashOtsValidatorKey;

        let k0 = HashOtsValidatorKey::from_seed_with_height(0, [0xE0; 32], 4);
        let k1 = HashOtsValidatorKey::from_seed_with_height(1, [0xE1; 32], 4);
        let k2 = HashOtsValidatorKey::from_seed_with_height(2, [0xE2; 32], 4);
        let k3 = HashOtsValidatorKey::from_seed_with_height(3, [0xE3; 32], 4);
        let pks = vec![
            k0.public_key(),
            k1.public_key(),
            k2.public_key(),
            k3.public_key(),
        ];

        // Spin up a real live P2pNode upstream with matching validator public keys.
        let p2p = P2pNode::bind(P2pNodeConfig {
            node_id: 1,
            bind_addr: "127.0.0.1:0".to_string(),
            advertise_addr: String::new(),
            seeds: Vec::new(),
            gossip_interval_ms: 500,
            cluster_seal_key: None,
        })
        .expect("bind upstream p2p");
        p2p.state()
            .lock()
            .unwrap()
            .set_validator_pubkeys(pks.clone())
            .expect("set p2p keys");
        p2p.start().expect("start upstream p2p");
        let p2p_addr = p2p.local_addr().to_string();

        let gw = StatelessRpcGateway::bind_with_validator_keys(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                upstream_nodes: vec![p2p_addr],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            pks,
        )
        .expect("bind gateway");
        gw.start().expect("start gateway");
        let gw_addr = gw.local_addr().to_string();

        let ha = BlockHeader {
            shard_id: 0,
            height: 1,
            view: 0,
            epoch: 1,
            proposer_id: 0,
            timestamp_secs: 1_700_000_000,
            prev_header_hash: [0u8; 32],
            state_root: [0xAA; 32],
            tx_root: [0x11; 32],
            nullifier_root: [0x22; 32],
            validator_set_root: [0x33; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
        };
        let mut hb = ha.clone();
        hb.state_root = [0xBB; 32];

        // Submit 2 expanded header_a_hex + header_b_hex equivocation proofs (V0 & V1) through gateway.
        for (vid, sk) in [(0u64, &k0), (1u64, &k1)] {
            let sa = sk.sign_message(&ha.vote_sign_bytes(VotePhase::Commit));
            let sb = sk.sign_message(&hb.vote_sign_bytes(VotePhase::Commit));
            let payload = format!(
                "{{\"validator_id\":{},\"phase\":3,\"header_a_hex\":\"{}\",\"header_b_hex\":\"{}\",\"sig_a_hex\":\"{}\",\"sig_b_hex\":\"{}\"}}",
                vid,
                encode_hex_gateway(&ha.to_bytes()),
                encode_hex_gateway(&hb.to_bytes()),
                encode_hex_gateway(&sa.ots_sig_bytes),
                encode_hex_gateway(&sb.ots_sig_bytes),
            );
            let (st, body) = http_post_json(&gw_addr, "/fraud/submit", &payload).unwrap();
            assert_eq!(
                st, 200,
                "M-21: expanded fraud proof must re-serialize to proof_hex and relay with 200 OK: {body}"
            );
            assert!(body.contains("\"status\":\"relayed\""));
            assert!(body.contains("\"accepted_nodes\":1"));
        }

        // Verify the upstream P2pNode actually ingested both proofs, slashed V0 & V1, and froze!
        {
            let st = p2p.state();
            let guard = st.lock().unwrap();
            assert!(
                guard.finality_guard.is_safety_frozen(),
                "M-21: upstream P2pNode must enter Emergency Safety Freeze after expanded fraud relay"
            );
            assert!(guard.finality_guard.slashed_equivocators().contains(&0));
            assert!(guard.finality_guard.slashed_equivocators().contains(&1));
            assert_eq!(guard.fraud_proof_log.len(), 2);
        }

        gw.stop();
        p2p.stop();
    }

    #[test]
    fn test_h30_light_client_resizes_on_10_validator_committee_and_m26_failover() {
        use crate::safety_finality::HashOtsValidatorKey;
        use std::io::{Read, Write};
        use std::net::TcpListener;

        // 1. H-30: Binding with 4 keys then upgrading to 10 validator keys via set_validator_pubkeys
        //    MUST resize LightClient quorum from 3-of-4 to 7-of-10!
        let ten_keys: Vec<HashOtsValidatorKey> = (0..10u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x40 + vid as u8; 32], 4))
            .collect();
        let four_pks: Vec<HashOtsPublicKey> = ten_keys[..4].iter().map(|k| k.public_key()).collect();
        let ten_pks: Vec<HashOtsPublicKey> = ten_keys.iter().map(|k| k.public_key()).collect();

        // Spawn two raw upstream HTTP servers for M-26:
        // Upstream #1 truncates response body before Content-Length; Upstream #2 returns valid JSON.
        let servers_running = Arc::new(AtomicBool::new(true));
        let bad_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        bad_listener.set_nonblocking(true).unwrap();
        let bad_addr = bad_listener.local_addr().unwrap().to_string();
        let bad_flag = Arc::clone(&servers_running);
        let bad_handle = std::thread::spawn(move || {
            while bad_flag.load(Ordering::Relaxed) {
                match bad_listener.accept() {
                    Ok((mut s, _)) => {
                        let _ = s.set_read_timeout(Some(Duration::from_millis(500)));
                        let mut buf = [0u8; 512];
                        let _ = s.read(&mut buf);
                        let _ = s.write_all(
                            b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 40\r\n\r\n{\"truncated\":1",
                        );
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        std::thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let good_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        good_listener.set_nonblocking(true).unwrap();
        let good_addr = good_listener.local_addr().unwrap().to_string();
        let good_flag = Arc::clone(&servers_running);
        let good_handle = std::thread::spawn(move || {
            while good_flag.load(Ordering::Relaxed) {
                match good_listener.accept() {
                    Ok((mut s, _)) => {
                        let _ = s.set_read_timeout(Some(Duration::from_millis(500)));
                        let mut buf = [0u8; 512];
                        let _ = s.read(&mut buf);
                        let body = r#"{"account_id":7,"balance":1234}"#;
                        let resp = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
                            body.len(),
                            body
                        );
                        let _ = s.write_all(resp.as_bytes());
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        std::thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: vec![bad_addr, good_addr],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            four_pks,
        )
        .expect("bind gateway");

        // Upgrade validator set to N=10 and prove 3-of-10 QC fails while 7-of-10 succeeds!
        {
            let st_arc = gw.state();
            let mut st = st_arc.lock().unwrap();
            st.set_validator_pubkeys(ten_pks).expect("set 10 pubkeys");
            let h1 = BlockHeader {
                shard_id: 0,
                height: 1,
                view: 0,
                epoch: 1,
                proposer_id: 0,
                timestamp_secs: 1_700_000_000,
                prev_header_hash: [0u8; 32],
                state_root: [0x11; 32],
                tx_root: [0x22; 32],
                nullifier_root: [0x33; 32],
                validator_set_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
            };
            let msg = h1.vote_sign_bytes(VotePhase::Commit);
            let qc_3 = QuorumCertificate {
                height: 1,
                view: 0,
                phase: VotePhase::Commit,
                header_hash: h1.header_hash(),
                signatures: (0..3).map(|i| ten_keys[i].sign_message(&msg)).collect(),
            };
            let StatelessGatewayState {
                light_client,
                auth_registry,
                ..
            } = &mut *st;
            assert!(
                light_client.verify_and_accept_header(&h1, &qc_3, auth_registry).is_err(),
                "H-30: 3-of-10 QC must fail after LightClient resizes to N=10"
            );
            let qc_7 = QuorumCertificate {
                height: 1,
                view: 0,
                phase: VotePhase::Commit,
                header_hash: h1.header_hash(),
                signatures: (0..7).map(|i| ten_keys[i].sign_message(&msg)).collect(),
            };
            light_client
                .verify_and_accept_header(&h1, &qc_7, auth_registry)
                .expect("H-30: 7-of-10 QC must succeed on N=10 LightClient");
        }

        // 2. M-26: Gateway /balance/7 must reject truncated upstream #1 and fail over to upstream #2!
        gw.start().expect("start gateway");
        let gw_addr = gw.local_addr().to_string();
        let (status, body) = http_get(&gw_addr, "/balance/7").unwrap();
        assert_eq!(status, 200, "M-26: gateway must fail over from truncated upstream #1 to healthy #2: {body}");
        assert!(body.contains("1234"), "M-26: expected body from upstream #2, got: {body}");

        gw.stop();
        servers_running.store(false, Ordering::Relaxed);
        let _ = bad_handle.join();
        let _ = good_handle.join();
    }

    #[test]
    fn test_r9_high15_paginated_headers_med02_failover_and_med03_validation() {
        use crate::safety_finality::HashOtsValidatorKey;

        let keys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x90 + vid as u8; 32], 8))
            .collect();
        let pks: Vec<HashOtsPublicKey> = keys.iter().map(|k| k.public_key()).collect();

        // Build 105 chained certified headers (> 100!) served in pages of 50 via `?from=<h>`.
        let mut hdr_entries: Vec<(u64, String)> = Vec::with_capacity(105);
        let mut prev_hash = [0u8; 32];
        for h in 1..=105u64 {
            let hdr = BlockHeader {
                shard_id: 0,
                height: h,
                view: 0,
                epoch: 1,
                proposer_id: 0,
                timestamp_secs: 1_700_000_000 + h,
                prev_header_hash: prev_hash,
                state_root: [h as u8; 32],
                tx_root: [0x11; 32],
                nullifier_root: [0x22; 32],
                validator_set_root: [0x33; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
            };
            let msg = hdr.vote_sign_bytes(VotePhase::HeaderFinality);
            let qc = QuorumCertificate {
                height: h,
                view: 0,
                phase: VotePhase::HeaderFinality,
                header_hash: hdr.header_hash(),
                signatures: (0..3).map(|i| keys[i].sign_message(&msg)).collect(),
            };
            prev_hash = hdr.header_hash();
            hdr_entries.push((
                h,
                format!(
                    "{{\"header_hex\":\"{}\",\"qc_hex\":\"{}\"}}",
                    encode_hex_gateway(&hdr.to_bytes()),
                    encode_hex_gateway(&qc.to_bytes())
                ),
            ));
        }

        let running = Arc::new(AtomicBool::new(true));
        // Upstream #1 always returns HTTP 503 (tests MED-02 failover!).
        let err503_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        err503_listener.set_nonblocking(true).unwrap();
        let err503_addr = err503_listener.local_addr().unwrap().to_string();
        let r1 = Arc::clone(&running);
        let h1 = thread::spawn(move || {
            while r1.load(Ordering::Relaxed) {
                if let Ok((mut s, _)) = err503_listener.accept() {
                    let mut buf = [0u8; 512];
                    let _ = s.read(&mut buf);
                    let body = r#"{"error":"frozen"}"#;
                    let _ = s.write_all(
                        format!(
                            "HTTP/1.1 503 Service Unavailable\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
                            body.len(),
                            body
                        )
                        .as_bytes(),
                    );
                } else {
                    thread::sleep(Duration::from_millis(5));
                }
            }
        });

        // Upstream #2 serves paginated `/p2p/headers?from=<N>` (50 per page) and healthy `/balance/9`.
        let good_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        good_listener.set_nonblocking(true).unwrap();
        let good_addr = good_listener.local_addr().unwrap().to_string();
        let r2 = Arc::clone(&running);
        let h2 = thread::spawn(move || {
            while r2.load(Ordering::Relaxed) {
                if let Ok((mut s, _)) = good_listener.accept() {
                    let mut buf = [0u8; 1024];
                    let n = s.read(&mut buf).unwrap_or(0);
                    let req = String::from_utf8_lossy(&buf[..n]);
                    let target = req.split_whitespace().nth(1).unwrap_or("/");
                    let body = if target.starts_with("/p2p/headers") {
                        let from_h = target
                            .split("from=")
                            .nth(1)
                            .and_then(|v| v.split('&').next())
                            .and_then(|v| v.parse::<u64>().ok())
                            .unwrap_or(1);
                        let page: Vec<&str> = hdr_entries
                            .iter()
                            .filter(|(h, _)| *h >= from_h)
                            .take(50)
                            .map(|(_, j)| j.as_str())
                            .collect();
                        format!("[{}]", page.join(","))
                    } else {
                        r#"{"account_id":9,"balance":4242}"#.to_string()
                    };
                    let _ = s.write_all(
                        format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
                            body.len(),
                            body
                        )
                        .as_bytes(),
                    );
                } else {
                    thread::sleep(Duration::from_millis(5));
                }
            }
        });

        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: vec![err503_addr, good_addr],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            pks,
        )
        .unwrap();

        // HIGH-15: Paginated header sync must advance past height 100 all the way to 105!
        let synced = gw.sync_upstream_headers_once();
        assert_eq!(synced, 105, "HIGH-15: paginated sync must sync all 105 headers");
        assert_eq!(gw.state().lock().unwrap().light_client.tip_height(), 105);

        gw.start().unwrap();
        let gw_addr = gw.local_addr().to_string();

        // MED-02: HTTP 503 on upstream #1 must fail over cleanly to healthy upstream #2!
        let (st_bal, body_bal) = http_get(&gw_addr, "/balance/9").unwrap();
        assert_eq!(st_bal, 200, "MED-02: 503 upstream must fail over to healthy #2: {body_bal}");
        assert!(body_bal.contains("4242"));

        // HIGH-15: Query parameter `?from=101` must be preserved when proxying `/p2p/headers`!
        let (st_hdr, body_hdr) = http_get(&gw_addr, "/p2p/headers?from=101").unwrap();
        assert_eq!(st_hdr, 200);
        assert!(body_hdr.starts_with('[') && body_hdr.contains("header_hex"));

        // MED-03: Garbage POST /tx/signed must return 400 BEFORE fanning out to upstreams!
        let (st_bad_tx, _) = http_post_json(&gw_addr, "/tx/signed", r#"{"x":1}"#).unwrap();
        assert_eq!(st_bad_tx, 400, "MED-03: invalid SignedTx must be rejected with 400");

        gw.stop();
        running.store(false, Ordering::Relaxed);
        let _ = h1.join();
        let _ = h2.join();
    }

    #[test]
    fn test_r10_h7_l1_fraud_retry_after_502_and_dns_rebinding_host_block() {
        use crate::safety_finality::HashOtsValidatorKey;

        let vk0 = HashOtsValidatorKey::from_seed_with_height(0, [0x71; 32], 4);
        let vk1 = HashOtsValidatorKey::from_seed_with_height(1, [0x72; 32], 4);
        let vk2 = HashOtsValidatorKey::from_seed_with_height(2, [0x73; 32], 4);
        let vk3 = HashOtsValidatorKey::from_seed_with_height(3, [0x74; 32], 4);
        let pks = vec![
            vk0.public_key(),
            vk1.public_key(),
            vk2.public_key(),
            vk3.public_key(),
        ];

        // Bind a dead port first, then bring an upstream up on a live port after a 502!
        let dead_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let dead_addr = dead_listener.local_addr().unwrap().to_string();
        drop(dead_listener);

        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: vec![dead_addr],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            pks,
        )
        .unwrap();
        gw.start().unwrap();
        let gw_addr = gw.local_addr().to_string();

        // L-1: Disallowed external Host header (DNS rebinding) must be rejected with 403 Forbidden!
        {
            let mut s = TcpStream::connect(&gw_addr).unwrap();
            let req = "GET /health HTTP/1.1\r\nHost: evil.rebind.attacker:8081\r\nConnection: close\r\n\r\n";
            s.write_all(req.as_bytes()).unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            assert!(
                resp.starts_with("HTTP/1.1 403"),
                "L-1: DNS-rebinding Host header must return 403, got: {resp}"
            );
        }

        // H-7: Build a valid EquivocationProof; first POST fails with 502 (dead upstream).
        let ha = BlockHeader {
            shard_id: 0,
            height: 2,
            view: 0,
            epoch: 1,
            proposer_id: 0,
            timestamp_secs: 1_700_000_000,
            prev_header_hash: [0u8; 32],
            state_root: [0x11; 32],
            tx_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            validator_set_root: [0x44; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
        };
        let mut hb = ha.clone();
        hb.state_root = [0x99; 32];
        let ep = EquivocationProof {
            validator_id: 0,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: Some(VotePhase::Commit),
            sig_a: vk0.sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
            sig_b: vk0.sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
            header_a: ha,
            header_b: hb,
        };
        let ep_hex: String = ep
            .to_compact_bytes()
            .unwrap()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let body = format!("{{\"proof_hex\":\"{ep_hex}\"}}");

        let (st1, _) = http_post_json(&gw_addr, "/fraud/submit", &body).unwrap();
        assert_eq!(st1, 502, "H-7: dead upstream must return 502");

        // Now attach a live mock upstream accepting POST /p2p/fraud and retry the EXACT SAME proof!
        let live_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let live_addr = live_listener.local_addr().unwrap().to_string();
        let h_up = thread::spawn(move || {
            if let Ok((mut s, _)) = live_listener.accept() {
                let mut buf = [0u8; 4096];
                let _ = s.read(&mut buf);
                let ok_body = r#"{"status":"accepted"}"#;
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                    ok_body.len(),
                    ok_body
                );
                let _ = s.write_all(resp.as_bytes());
            }
        });
        gw.state().lock().unwrap().upstream_nodes = vec![live_addr];

        let (st2, b2) = http_post_json(&gw_addr, "/fraud/submit", &body).unwrap();
        assert_eq!(st2, 200, "H-7: retry after 502 must relay cleanly, got {b2}");
        assert!(
            b2.contains("\"status\":\"relayed\"") && b2.contains("\"accepted_nodes\":1"),
            "H-7: retry after 502 must NOT be poisoned as already_processed: {b2}"
        );

        // Third submission (now that it WAS relayed) short-circuits as already_processed!
        let (st3, b3) = http_post_json(&gw_addr, "/fraud/submit", &body).unwrap();
        assert_eq!(st3, 200);
        assert!(b3.contains("\"status\":\"already_processed\""));

        let _ = h_up.join();
        gw.stop();
    }

    #[test]
    fn test_r11_gateway_h17_h18_m14_m15_l07_regressions() {
        use crate::safety_finality::HashOtsValidatorKey;

        let vk0 = HashOtsValidatorKey::from_seed_with_height(0, [0x61; 32], 4);
        let vk1 = HashOtsValidatorKey::from_seed_with_height(1, [0x62; 32], 4);
        let vk2 = HashOtsValidatorKey::from_seed_with_height(2, [0x63; 32], 4);
        let vk3 = HashOtsValidatorKey::from_seed_with_height(3, [0x64; 32], 4);
        let pks = vec![
            vk0.public_key(),
            vk1.public_key(),
            vk2.public_key(),
            vk3.public_key(),
        ];

        // Track how many times our upstream receives POST /p2p/fraud (proves H-18 never amplifies!).
        let upstream_hits = Arc::new(AtomicUsize::new(0));
        let hits_clone = Arc::clone(&upstream_hits);
        let up_running = Arc::new(AtomicBool::new(true));
        let up_flag = Arc::clone(&up_running);
        let up_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        up_listener.set_nonblocking(true).unwrap();
        let up_addr = up_listener.local_addr().unwrap().to_string();
        let up_handle = thread::spawn(move || {
            while up_flag.load(Ordering::Relaxed) {
                match up_listener.accept() {
                    Ok((mut s, _)) => {
                        let mut buf = [0u8; 4096];
                        let n = s.read(&mut buf).unwrap_or(0);
                        let req = String::from_utf8_lossy(&buf[..n]);
                        if req.starts_with("POST /p2p/fraud") {
                            hits_clone.fetch_add(1, Ordering::SeqCst);
                        }
                        let body = r#"{"status":"accepted"}"#;
                        let resp = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                            body.len(),
                            body
                        );
                        let _ = s.write_all(resp.as_bytes());
                    }
                    Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: vec![up_addr],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            pks,
        )
        .unwrap();

        // L-07: Post-bind set_validator_pubkeys and try_register_validator_pubkey MUST reject
        // publicly derivable devnet genesis keys!
        let devnet_pks = crate::testnet_server::devnet_genesis_validator_pubkeys(4);
        assert!(
            gw.set_validator_pubkeys(devnet_pks.clone()).is_err(),
            "L-07: post-bind set_validator_pubkeys must reject devnet genesis keys"
        );
        assert!(
            gw.try_register_validator_pubkey(devnet_pks[0].clone()).is_err(),
            "L-07: try_register_validator_pubkey must reject devnet genesis keys"
        );

        gw.set_rate_limit(1000);
        gw.start().unwrap();
        let gw_addr = gw.local_addr().to_string();

        // M-15: Verify GET / and GET /health emit X-Frame-Options, Referrer-Policy, Cache-Control,
        // and nonce-bound Content-Security-Policy!
        {
            let mut s = TcpStream::connect(&gw_addr).unwrap();
            s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
            s.write_all(format!("GET / HTTP/1.1\r\nHost: {gw_addr}\r\nConnection: close\r\n\r\n").as_bytes())
                .unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            assert!(resp.starts_with("HTTP/1.1 200 OK"));
            assert!(resp.contains("X-Frame-Options: DENY"), "M-15 missing X-Frame-Options");
            assert!(resp.contains("Referrer-Policy: no-referrer"), "M-15 missing Referrer-Policy");
            assert!(resp.contains("Cache-Control: no-store"), "M-15 missing Cache-Control");
            assert!(
                resp.contains("Content-Security-Policy: default-src 'self'; script-src 'nonce-"),
                "M-15 missing nonce-bound CSP on HTML response"
            );
            assert!(resp.contains("<script nonce=\""), "M-15 missing script nonce attribute");
        }
        {
            let mut s = TcpStream::connect(&gw_addr).unwrap();
            s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
            s.write_all(format!("GET /health HTTP/1.1\r\nHost: {gw_addr}\r\nConnection: close\r\n\r\n").as_bytes())
                .unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            assert!(resp.contains("X-Frame-Options: DENY"));
            assert!(resp.contains("Content-Security-Policy: default-src 'none'"));
            assert!(resp.contains(env!("CARGO_PKG_VERSION")));
        }

        // L-07: Missing Host on HTTP/1.1, duplicate Host, and path traversal on /account/* -> 400!
        for bad_req in [
            "GET /health HTTP/1.1\r\nConnection: close\r\n\r\n".to_string(),
            format!("GET /health HTTP/1.1\r\nHost: {gw_addr}\r\nHost: {gw_addr}\r\nConnection: close\r\n\r\n"),
            format!("GET /account/../../p2p/peers HTTP/1.1\r\nHost: {gw_addr}\r\nConnection: close\r\n\r\n"),
            format!("GET /balance/foo%2fbar HTTP/1.1\r\nHost: {gw_addr}\r\nConnection: close\r\n\r\n"),
        ] {
            let mut s = TcpStream::connect(&gw_addr).unwrap();
            s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
            s.write_all(bad_req.as_bytes()).unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            assert!(
                resp.starts_with("HTTP/1.1 400"),
                "L-07: bad request must return 400, got: {resp}"
            );
        }

        // H-18: First submit a VALID equivocation proof for validator 0 (slashes V0 locally + relays once).
        let ha = BlockHeader {
            shard_id: 0,
            height: 1,
            view: 0,
            epoch: 1,
            proposer_id: 0,
            timestamp_secs: 1_700_000_000,
            prev_header_hash: [0u8; 32],
            state_root: [0x11; 32],
            tx_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            validator_set_root: [0x44; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
        };
        let mut hb = ha.clone();
        hb.state_root = [0x99; 32];
        let valid_ep = EquivocationProof {
            validator_id: 0,
            height: 1,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: Some(VotePhase::Commit),
            sig_a: vk0.sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
            sig_b: vk0.sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
            header_a: ha.clone(),
            header_b: hb.clone(),
        };
        let valid_hex = encode_hex_gateway(&valid_ep.to_compact_bytes().unwrap());
        let (st_ok, _) = http_post_json(
            &gw_addr,
            "/fraud/submit",
            &format!("{{\"proof_hex\":\"{valid_hex}\"}}"),
        )
        .unwrap();
        assert_eq!(st_ok, 200);
        assert_eq!(upstream_hits.load(Ordering::SeqCst), 1);

        // Now submit a FORGED equivocation proof for ALREADY-SLASHED validator 0 (unique proof_id,
        // garbage signatures)! MUST return 401 locally and NEVER relay upstream!
        let mut forged_hb = hb.clone();
        forged_hb.state_root = [0xEE; 32];
        let forged_ep = EquivocationProof {
            validator_id: 0,
            height: 1,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: Some(VotePhase::Commit),
            sig_a: ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: vec![0xDE; 64],
                uss_tag: None,
            },
            sig_b: ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: vec![0xAD; 64],
                uss_tag: None,
            },
            header_a: ha,
            header_b: forged_hb,
        };
        let forged_hex = encode_hex_gateway(&forged_ep.to_compact_bytes().unwrap());
        let (st_forged, body_forged) = http_post_json(
            &gw_addr,
            "/fraud/submit",
            &format!("{{\"proof_hex\":\"{forged_hex}\"}}"),
        )
        .unwrap();
        assert_eq!(
            st_forged, 401,
            "H-18: forged fraud proof for already-slashed validator must return 401: {body_forged}"
        );
        assert_eq!(
            upstream_hits.load(Ordering::SeqCst),
            1,
            "H-18: forged fraud proof must NEVER be relayed upstream"
        );

        // H-17: Hold MAX_GATEWAY_CONNS_PER_IP slow connections from 127.0.0.1 and verify the
        // (MAX_GATEWAY_CONNS_PER_IP + 1)-th connection is rejected immediately with 503!
        let mut held = Vec::new();
        for _ in 0..MAX_GATEWAY_CONNS_PER_IP {
            let mut s = TcpStream::connect(&gw_addr).unwrap();
            let _ = s.write_all(b"GET /health "); // incomplete request line holds slot open
            held.push(s);
        }
        thread::sleep(Duration::from_millis(80));
        {
            let mut extra = TcpStream::connect(&gw_addr).unwrap();
            extra.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
            let _ = extra.write_all(
                format!("GET /health HTTP/1.1\r\nHost: {gw_addr}\r\nConnection: close\r\n\r\n")
                    .as_bytes(),
            );
            let mut resp = String::new();
            let _ = extra.read_to_string(&mut resp);
            assert!(
                resp.starts_with("HTTP/1.1 503"),
                "H-17: per-IP cap ({MAX_GATEWAY_CONNS_PER_IP}) must reject excess concurrent conn with 503, got: {resp}"
            );
        }
        drop(held);

        // M-14: parse_headers_from_json_bounded enforces MAX_HEADERS_PER_SYNC_PAGE cap cleanly.
        let mut spam_json = String::from("[");
        for i in 0..200 {
            if i > 0 {
                spam_json.push(',');
            }
            spam_json.push_str(r#"{"header_hex":"00","qc_hex":"00"}"#);
        }
        spam_json.push(']');
        assert!(parse_headers_from_json_bounded(&spam_json, MAX_HEADERS_PER_SYNC_PAGE).is_empty());

        gw.stop();
        up_running.store(false, Ordering::Relaxed);
        let _ = up_handle.join();
    }

    #[test]
    fn test_r12_rpc_gateway_m01_m02_regressions() {
        use crate::safety_finality::{EquivocationProof, HashOtsValidatorKey};

        // 1. M-01: Concurrent same-size committee rotation & checkpoint pin during in-flight
        //    sync_upstream_headers_paginated must NEVER be clobbered by stale staged_lc!
        let old_keys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0xA0 + vid as u8; 32], 5))
            .collect();
        let old_pks: Vec<HashOtsPublicKey> = old_keys.iter().map(|k| k.public_key()).collect();
        let new_keys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0xB0 + vid as u8; 32], 5))
            .collect();
        let new_pks: Vec<HashOtsPublicKey> = new_keys.iter().map(|k| k.public_key()).collect();

        let h1 = BlockHeader {
            shard_id: 0,
            height: 1,
            view: 0,
            epoch: 1,
            proposer_id: 0,
            timestamp_secs: 1_700_000_001,
            prev_header_hash: [0u8; 32],
            state_root: [0x11; 32],
            tx_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            validator_set_root: [0x44; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
        };
        let msg = h1.vote_sign_bytes(VotePhase::HeaderFinality);
        let old_qc = QuorumCertificate {
            height: 1,
            view: 0,
            phase: VotePhase::HeaderFinality,
            header_hash: h1.header_hash(),
            signatures: (0..3).map(|i| old_keys[i].sign_message(&msg)).collect(),
        };
        let old_hdr_body = format!(
            "[{{\"header_hex\":\"{}\",\"qc_hex\":\"{}\"}}]",
            encode_hex_gateway(&h1.to_bytes()),
            encode_hex_gateway(&old_qc.to_bytes()),
        );

        let sync_hit = Arc::new(AtomicBool::new(false));
        let release_sync = Arc::new(AtomicBool::new(false));
        let up_running = Arc::new(AtomicBool::new(true));
        let slow_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        slow_listener.set_nonblocking(true).unwrap();
        let slow_addr = slow_listener.local_addr().unwrap().to_string();

        let sync_hit_t = Arc::clone(&sync_hit);
        let release_sync_t = Arc::clone(&release_sync);
        let up_running_t = Arc::clone(&up_running);
        let body_t = old_hdr_body;
        let slow_handle = thread::spawn(move || {
            while up_running_t.load(Ordering::Relaxed) {
                if let Ok((mut s, _)) = slow_listener.accept() {
                    let mut buf = [0u8; 1024];
                    let _ = s.read(&mut buf);
                    sync_hit_t.store(true, Ordering::Release);
                    while !release_sync_t.load(Ordering::Acquire) && up_running_t.load(Ordering::Relaxed) {
                        thread::sleep(Duration::from_millis(5));
                    }
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
                        body_t.len(),
                        body_t
                    );
                    let _ = s.write_all(resp.as_bytes());
                } else {
                    thread::sleep(Duration::from_millis(5));
                }
            }
        });

        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: vec![slow_addr],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            old_pks,
        )
        .unwrap();
        let state_arc = gw.state();
        let state_sync = Arc::clone(&state_arc);
        let sync_thread = thread::spawn(move || sync_upstream_headers_paginated(&state_sync, None));

        // Wait until sync has snapshotted old_pks and is blocked in upstream HTTP GET.
        let wait_start = Instant::now();
        while !sync_hit.load(Ordering::Acquire) {
            assert!(wait_start.elapsed() < Duration::from_secs(3));
            thread::sleep(Duration::from_millis(5));
        }
        // Perform a SAME-SIZE (4 -> 4) committee key rotation AND pin a checkpoint mid-sync!
        let cp = SubjectiveCheckpoint {
            height: 5,
            header_hash: [0x55; 32],
            state_root: [0x66; 32],
            validator_set_root: [0u8; 32],
        };
        {
            let mut g = state_arc.lock().unwrap();
            let v_before = g.state_version();
            g.set_validator_pubkeys(new_pks.clone()).unwrap();
            g.pin_checkpoint(cp.clone()).unwrap();
            assert!(g.state_version() >= v_before + 2);
        }
        release_sync.store(true, Ordering::Release);
        let synced = sync_thread.join().unwrap();
        assert_eq!(
            synced, 0,
            "M-01: old-committee headers must not be accepted after same-size key rotation"
        );
        {
            let g = state_arc.lock().unwrap();
            assert_eq!(
                g.light_client.tip_height(),
                0,
                "M-01: stale staged_lc must never overwrite rotated LightClient"
            );
            assert!(
                g.light_client.guard().checkpoints().contains_key(&5),
                "M-01: concurrent pinned checkpoint must survive in-flight sync"
            );
        }
        up_running.store(false, Ordering::Relaxed);
        let _ = slow_handle.join();

        // 2. M-02: Distinct valid EquivocationProof for an already-slashed & already-relayed
        //    validator must short-circuit locally without upstream fanout amplification!
        let upstream_hits = Arc::new(AtomicUsize::new(0));
        let m02_running = Arc::new(AtomicBool::new(true));
        let up_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        up_listener.set_nonblocking(true).unwrap();
        let up_addr = up_listener.local_addr().unwrap().to_string();
        let hits_t = Arc::clone(&upstream_hits);
        let run_t = Arc::clone(&m02_running);
        let up_handle = thread::spawn(move || {
            while run_t.load(Ordering::Relaxed) {
                if let Ok((mut s, _)) = up_listener.accept() {
                    let mut buf = [0u8; 4096];
                    let n = s.read(&mut buf).unwrap_or(0);
                    let req = String::from_utf8_lossy(&buf[..n]);
                    if req.starts_with("POST /p2p/fraud") {
                        hits_t.fetch_add(1, Ordering::SeqCst);
                    }
                    let body = if req.starts_with("GET /p2p/headers") {
                        "[]"
                    } else {
                        r#"{"status":"ok"}"#
                    };
                    let _ = s.write_all(
                        format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
                            body.len(),
                            body
                        )
                        .as_bytes(),
                    );
                } else {
                    thread::sleep(Duration::from_millis(5));
                }
            }
        });

        let gw2 = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: vec![up_addr],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            new_pks,
        )
        .unwrap();
        gw2.start().unwrap();
        let gw2_addr = gw2.local_addr().to_string();

        let make_eq_hex = |height: u64, sr_b: u8| -> String {
            let mut ha = h1.clone();
            ha.height = height;
            let mut hb = ha.clone();
            hb.state_root = [sr_b; 32];
            let ep = EquivocationProof {
                validator_id: 0,
                height,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: Some(VotePhase::Commit),
                sig_a: new_keys[0].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                sig_b: new_keys[0].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                header_b: hb,
            };
            encode_hex_gateway(&ep.to_compact_bytes().unwrap())
        };

        let hex1 = make_eq_hex(1, 0xAA);
        let (st1, body1) = http_post_json(
            &gw2_addr,
            "/fraud/submit",
            &format!("{{\"proof_hex\":\"{hex1}\"}}"),
        )
        .unwrap();
        assert_eq!(st1, 200, "first valid equivocation proof failed: {body1}");
        assert_eq!(upstream_hits.load(Ordering::SeqCst), 1);

        // Distinct valid proof for the SAME already-slashed validator 0 (brand new proof_id)!
        let hex2 = make_eq_hex(2, 0xBB);
        let (st2, body2) = http_post_json(
            &gw2_addr,
            "/fraud/submit",
            &format!("{{\"proof_hex\":\"{hex2}\"}}"),
        )
        .unwrap();
        assert_eq!(st2, 200, "second proof for already-slashed validator failed: {body2}");
        assert!(
            body2.contains("\"status\":\"already_processed\""),
            "M-02: distinct proof for already-slashed validator must short-circuit: {body2}"
        );
        assert_eq!(
            upstream_hits.load(Ordering::SeqCst),
            1,
            "M-02: must NOT amplify upstream fanout for already-relayed slashed validator"
        );

        gw2.stop();
        m02_running.store(false, Ordering::Relaxed);
        let _ = up_handle.join();
    }

    #[test]
    fn test_r14_c08_h15_m10_rpc_gateway_regressions() {
        use crate::safety_finality::HashOtsValidatorKey;

        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x51 + id as u8; 32], 5))
            .collect();
        let pks: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();

        let make_hdr = |height: u64, prev: [u8; 32], sr: u8| BlockHeader {
            shard_id: 0,
            height,
            epoch: 0,
            view: height,
            proposer_id: 0,
            prev_header_hash: prev,
            tx_root: [0x11u8; 32],
            state_root: [sr; 32],
            validator_set_root: [0x22u8; 32],
            nullifier_root: [0u8; 32],
            total_minted: 1_000_000,
            total_burned: 0,
            circulating_supply: 1_000_000,
            timestamp_secs: 1_700_000_000 + height,
        };
        let make_qc = |hdr: &BlockHeader, signers: &[usize]| -> QuorumCertificate {
            let msg = hdr.vote_sign_bytes(VotePhase::Commit);
            QuorumCertificate {
                height: hdr.height,
                view: hdr.view,
                header_hash: hdr.header_hash(),
                phase: VotePhase::Commit,
                signatures: signers.iter().map(|&i| vkeys[i].sign_message(&msg)).collect(),
            }
        };

        // 1. H-15: bind and set_validator_pubkeys MUST reject < 4 distinct validator keys!
        assert!(
            StatelessRpcGateway::bind(
                RpcGatewayConfig {
                    bind_addr: "127.0.0.1:0".into(),
                    upstream_nodes: Vec::new(),
                    committee_size: 4,
                    checkpoints: Vec::new(),
                },
                pks[0..3].to_vec(),
            )
            .is_err(),
            "H-15: bind must reject < 4 distinct validator keys"
        );

        // 2. C-08: Upstream serving conflicting QC at locked height 1 (when verified_batch is
        //    EMPTY!) MUST commit Emergency Safety Freeze and extracted equivocation proofs!
        let h1_a = make_hdr(1, [0u8; 32], 0xAA);
        let qc1_a = make_qc(&h1_a, &[0, 1, 2]);
        let h1_b = make_hdr(1, [0u8; 32], 0xBB);
        let qc1_b = make_qc(&h1_b, &[0, 1, 3]); // V0 & V1 equivocated (> f = 1 -> SafetyFreeze!)

        let conflict_body = format!(
            "{{\"headers\":[{{\"header_hex\":\"{}\",\"qc_hex\":\"{}\"}}]}}",
            encode_hex_gateway(&h1_b.to_bytes()),
            encode_hex_gateway(&qc1_b.to_bytes()),
        );
        let up_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let up_addr = up_listener.local_addr().unwrap().to_string();
        up_listener.set_nonblocking(true).unwrap();
        let up_running = Arc::new(AtomicBool::new(true));
        let up_flag = Arc::clone(&up_running);
        let body_clone = conflict_body.clone();
        let up_handle = thread::spawn(move || {
            while up_flag.load(Ordering::Relaxed) {
                if let Ok((mut s, _)) = up_listener.accept() {
                    let mut buf = [0u8; 2048];
                    let _ = s.read(&mut buf);
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
                        body_clone.len(),
                        body_clone
                    );
                    let _ = s.write_all(resp.as_bytes());
                } else {
                    thread::sleep(Duration::from_millis(5));
                }
            }
        });

        let gw = StatelessRpcGateway::bind(
            RpcGatewayConfig {
                bind_addr: "127.0.0.1:0".into(),
                upstream_nodes: vec![up_addr.clone()],
                committee_size: 4,
                checkpoints: Vec::new(),
            },
            pks.clone(),
        )
        .unwrap();
        // Lock height 1 with h1_a first.
        {
            let st_arc = gw.state();
            let mut st = st_arc.lock().unwrap();
            let reg_clone = {
                let mut r = ValidatorAuthRegistry::new();
                for pk in st.auth_registry.ots_keys.values() {
                    r.register_public_key(pk.clone());
                }
                r
            };
            st.light_client
                .verify_and_accept_header(&h1_a, &qc1_a, &reg_clone)
                .unwrap();
            assert_eq!(st.light_client.tip_height(), 1);
            assert!(!st.light_client.is_safety_frozen());
        }
        // Trigger paginated sync: upstream returns conflicting (h1_b, qc1_b) at height 1!
        let _ = gw.sync_upstream_headers_once();
        {
            let st_arc = gw.state();
            let st = st_arc.lock().unwrap();
            assert!(
                st.light_client.is_safety_frozen(),
                "C-08: conflicting QC during sync_upstream_headers_paginated MUST latch Emergency Safety Freeze!"
            );
            assert!(
                st.light_client.guard().slashed_equivocators().len() >= 2,
                "C-08: extracted equivocators must be committed to live light_client!"
            );
            assert!(
                !st.light_client.guard().fraud_log().is_empty(),
                "C-08: extracted EquivocationProofs must be persisted in fraud_log!"
            );
        }

        // 3. H-15: Rotating validator keys (even removing slashed equivocators 0 & 1!) MUST NEVER
        //    unfreeze Emergency Safety Freeze or wipe locked headers/tip_height!
        let rotated_keys: Vec<HashOtsPublicKey> = (10..14u64)
            .map(|id| {
                HashOtsValidatorKey::from_seed_with_height(id, [0x90 + id as u8; 32], 5)
                    .public_key()
            })
            .collect();
        gw.set_validator_pubkeys(rotated_keys).unwrap();
        {
            let st_arc = gw.state();
            let st = st_arc.lock().unwrap();
            assert!(
                st.light_client.is_safety_frozen(),
                "H-15: set_validator_pubkeys MUST NOT silently unfreeze Emergency Safety Freeze!"
            );
            assert_eq!(
                st.light_client.tip_height(),
                1,
                "H-15: set_validator_pubkeys MUST preserve locked headers and tip_height!"
            );
            assert!(
                st.light_client.guard().slashed_equivocators().len() >= 2,
                "H-15: set_validator_pubkeys MUST preserve slashed_equivocators!"
            );
        }

        // 4. M-10: Network::Testnet configures chain_id == 1001 and survives key rotation, while
        //    pin_checkpoint_with_supply is exposed on StatelessGatewayState.
        #[cfg(not(feature = "mainnet"))]
        {
            let mut st_test = StatelessGatewayState::new_for_network(
                &RpcGatewayConfig::default(),
                Network::Testnet,
            )
            .unwrap();
            assert_eq!(st_test.network(), Network::Testnet);
            assert_eq!(st_test.chain_id(), Network::Testnet.chain_id());
            st_test.set_validator_pubkeys(pks.clone()).unwrap();
            assert_eq!(st_test.chain_id(), Network::Testnet.chain_id());
            let cp = SubjectiveCheckpoint {
                height: 1,
                header_hash: h1_a.header_hash(),
                state_root: h1_a.state_root,
                validator_set_root: h1_a.validator_set_root,
            };
            st_test
                .pin_checkpoint_with_supply(cp, 0, 1_000_000)
                .expect("H-15: pin_checkpoint_with_supply must succeed");
        }

        gw.stop();
        up_running.store(false, Ordering::Relaxed);
        let _ = up_handle.join();
    }
}
