//! Permissionless Anti-Eclipse P2P Mesh, Kademlia XOR Routing, Subnet Diversity,
//! Challenge-Response Handshakes, Ban Scoring & Priority Fraud-Proof Gossip for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code.
//!
//! Defends against:
//! - **Peer-Table Eclipse Attacks**: Separates unverified `NewTable` gossip from dial-back-verified
//!   `TriedTable`, strictly isolates Outbound slots (including persisted Anchor peers) from Inbound
//!   connections so unsolicited `/p2p/announce` floods can NEVER evict honest outbound peers.
//! - **Subnet Sybil Dominance**: Enforces multi-tier IP-prefix diversity (`max_outbound_per_v4_16`,
//!   `max_inbound_per_v4_24`, `max_outbound_per_v6_32`, `max_inbound_per_v6_48`) plus Kademlia
//!   256-bucket XOR distance placement on `NodeId`.
//! - **Spoofed Announcements & Unauthenticated Spam**: Requires challenge-response `PeerHandshake`
//!   before promoting a peer into `TriedTable` and scores misbehavior via [`PeerBanManager`].
//! - **Censorship of Fraud / Equivocation Alerts**: Dedicated highest-priority
//!   [`GossipTopic::FraudProof`] lane bypasses normal transaction throttling.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::net::{IpAddr, ToSocketAddrs};
use std::sync::{Mutex, OnceLock};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::safety_finality::{
    ConsensusAuthVerifier, Digest32, ValidatorVoteSig, ct_eq_32, domain_digest_256,
};
use crate::tokenomics::ValidatorId;

/// 256-bit deterministic peer identity derived from a node's public identity root.
pub type NodeId = Digest32;

/// Default maximum peers retained in the unverified `NewTable`.
pub const DEFAULT_MAX_NEW_PEERS: usize = 256;

/// Default maximum peers retained in the verified `TriedTable`.
pub const DEFAULT_MAX_TRIED_PEERS: usize = 128;

/// Default maximum peers per Kademlia XOR distance bucket (`k = 8`).
pub const KADEMLIA_BUCKET_K: usize = 8;

/// Default target randomized diverse outbound peer count.
pub const DEFAULT_MAX_OUTBOUND_SLOTS: usize = 12;

/// Default maximum simultaneous inbound peer slots (strictly isolated from outbound).
pub const DEFAULT_MAX_INBOUND_SLOTS: usize = 32;

/// Default ban threshold score (reaching `>= 100` triggers a 24-hour ban).
pub const DEFAULT_BAN_THRESHOLD: u32 = 100;

/// Default ban duration in seconds (24 hours).
pub const DEFAULT_BAN_DURATION_SECS: u64 = 24 * 60 * 60;

/// Default deduplication ring capacity for gossip message IDs.
pub const DEFAULT_GOSSIP_DEDUP_CAP: usize = 4_096;

/// Default maximum handshake challenge age in seconds (M-22 freshness window).
pub const MAX_HANDSHAKE_AGE_SECS: u64 = 60;

/// Default maximum clock skew/age for authenticated gossip envelopes in seconds (M-22).
pub const MAX_GOSSIP_SKEW_SECS: u64 = 120;

// ============================================================================
// Subnet Prefix Extraction & Diversity Policy
// ============================================================================

/// Multi-tier IP prefix diversity policy defeating Sybil/eclipse attacks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SubnetDiversityPolicy {
    /// Maximum outbound peers sharing the same IPv4 `/16` prefix (default `1`).
    pub max_outbound_per_v4_16: usize,
    /// Maximum inbound peers sharing the same IPv4 `/24` prefix (default `2`).
    pub max_inbound_per_v4_24: usize,
    /// Maximum verified `TriedTable` peers sharing the same IPv4 `/16` prefix (default `2`).
    pub max_tried_per_v4_16: usize,
    /// Maximum outbound peers sharing the same IPv6 `/32` prefix (default `1`).
    pub max_outbound_per_v6_32: usize,
    /// Maximum inbound peers sharing the same IPv6 `/48` prefix (default `2`).
    pub max_inbound_per_v6_48: usize,
    /// Permit multiple loopback (`127.0.0.0/8`, `::1`, `localhost`) peers for local tests/devnets.
    pub allow_loopback_multi: bool,
}

impl Default for SubnetDiversityPolicy {
    fn default() -> Self {
        Self {
            max_outbound_per_v4_16: 1,
            max_inbound_per_v4_24: 2,
            max_tried_per_v4_16: 2,
            max_outbound_per_v6_32: 1,
            max_inbound_per_v6_48: 2,
            // M-15: Fail-closed in production (default false); local devnets opt in explicitly.
            allow_loopback_multi: false,
        }
    }
}

impl SubnetDiversityPolicy {
    /// Local multi-node loopback policy for devnets and integration tests.
    pub fn loopback_dev() -> Self {
        Self {
            allow_loopback_multi: true,
            ..Self::default()
        }
    }
}

/// Coarse (`/16` IPv4, `/32` IPv6) and fine (`/24` IPv4, `/48` IPv6) subnet keys.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoarsePrefix {
    V4Slash16([u8; 2]),
    V6Slash32([u16; 2]),
    Host(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FinePrefix {
    V4Slash24([u8; 3]),
    V6Slash48([u16; 3]),
    Host(String),
}

/// Extract host string from `host:port` or `[ipv6]:port`.
pub fn extract_host(addr: &str) -> Option<&str> {
    let trimmed = addr.trim();
    if let Some(rest) = trimmed.strip_prefix('[') {
        rest.split_once("]:").map(|(h, _)| h)
    } else {
        trimmed.rsplit_once(':').map(|(h, _)| h)
    }
}

/// Canonicalize an IP address (unwrapping IPv4-mapped IPv6 addresses to IPv4).
#[inline]
pub fn canonicalize_ip(ip: IpAddr) -> IpAddr {
    match ip {
        IpAddr::V6(v6) => v6.to_ipv4_mapped().map_or(IpAddr::V6(v6), IpAddr::V4),
        IpAddr::V4(v4) => IpAddr::V4(v4),
    }
}

const PEER_IP_CACHE_MAX_ENTRIES: usize = 4_096;
const PEER_IP_CACHE_TTL_SECS: u64 = 300;

fn peer_ip_cache_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn peer_ip_cache() -> &'static Mutex<BTreeMap<String, (IpAddr, u64)>> {
    static CACHE: OnceLock<Mutex<BTreeMap<String, (IpAddr, u64)>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(BTreeMap::new()))
}

/// Cache a pre-resolved canonical `IpAddr` for `host` (called OUTSIDE global state locks, M-15).
pub fn cache_resolved_peer_ip(addr: &str, ip: IpAddr) {
    let Some(host) = extract_host(addr) else {
        return;
    };
    let key = host.to_ascii_lowercase();
    let now = peer_ip_cache_now();
    let mut cache = peer_ip_cache().lock().unwrap_or_else(|e| e.into_inner());
    if cache.len() >= PEER_IP_CACHE_MAX_ENTRIES && !cache.contains_key(&key) {
        let cutoff = now.saturating_sub(PEER_IP_CACHE_TTL_SECS);
        cache.retain(|_, &mut (_, ts)| ts >= cutoff);
        if cache.len() >= PEER_IP_CACHE_MAX_ENTRIES
            && let Some(first_key) = cache.keys().next().cloned()
        {
            cache.remove(&first_key);
        }
    }
    cache.insert(key, (canonicalize_ip(ip), now));
}

/// Non-blocking IP lookup: parses literal IPs or consults the pre-resolved IP cache without
/// EVER blocking on DNS inside a global state `Mutex` lock (M-15).
pub fn cached_or_literal_peer_ip(addr: &str) -> Option<IpAddr> {
    let host = extract_host(addr)?;
    if let Ok(ip) = host.parse::<IpAddr>() {
        return Some(canonicalize_ip(ip));
    }
    if host.eq_ignore_ascii_case("localhost") {
        return Some(IpAddr::V4(std::net::Ipv4Addr::LOCALHOST));
    }
    let key = host.to_ascii_lowercase();
    let now = peer_ip_cache_now();
    let cache = peer_ip_cache().lock().unwrap_or_else(|e| e.into_inner());
    cache.get(&key).and_then(|&(ip, ts)| {
        if now.saturating_sub(ts) <= PEER_IP_CACHE_TTL_SECS {
            Some(ip)
        } else {
            None
        }
    })
}

/// Resolve a `host:port` peer address to ALL canonical deduplicated `IpAddr`s returned by DNS
/// (preventing multi-A-record TOCTOU bypasses where record #1 is a decoy and record #2 is an
/// attacker/banned IP, `H-09`). Call OUTSIDE global state `Mutex` locks!
pub fn resolve_peer_ips_all(addr: &str) -> Vec<IpAddr> {
    let trimmed = addr.trim();
    if let Some(host) = extract_host(trimmed)
        && let Ok(ip) = host.parse::<IpAddr>()
    {
        return vec![canonicalize_ip(ip)];
    }
    let mut out = Vec::new();
    if let Ok(iter) = trimmed.to_socket_addrs() {
        for sa in iter {
            let ip = canonicalize_ip(sa.ip());
            if !out.contains(&ip) {
                out.push(ip);
            }
        }
    }
    if let Some(&first) = out.first() {
        cache_resolved_peer_ip(trimmed, first);
    }
    out
}

/// Resolve a `host:port` peer address to its canonical `IpAddr` and populate the non-blocking
/// IP cache. Call this OUTSIDE global state `Mutex` locks before admitting DNS peers (M-15).
pub fn resolve_peer_ip(addr: &str) -> Option<IpAddr> {
    if let Some(ip) = cached_or_literal_peer_ip(addr) {
        return Some(ip);
    }
    resolve_peer_ips_all(addr).into_iter().next()
}

/// Returns `true` if `addr` is syntactically or cached-resolved to a loopback host (non-blocking).
pub fn is_loopback_addr(addr: &str) -> bool {
    let Some(host) = extract_host(addr) else {
        return false;
    };
    if host.eq_ignore_ascii_case("localhost") {
        return true;
    }
    cached_or_literal_peer_ip(addr).is_some_and(|ip| ip.is_loopback())
}

/// Extract coarse subnet prefix (`/16` for IPv4, `/32` for IPv6) directly from a canonical `IpAddr` (H-29).
pub fn coarse_prefix_for_ip(ip: IpAddr, allow_loopback_multi: bool) -> Option<CoarsePrefix> {
    let ip = canonicalize_ip(ip);
    if allow_loopback_multi && ip.is_loopback() {
        return None;
    }
    match ip {
        IpAddr::V4(v4) => {
            let o = v4.octets();
            Some(CoarsePrefix::V4Slash16([o[0], o[1]]))
        }
        IpAddr::V6(v6) => {
            let s = v6.segments();
            Some(CoarsePrefix::V6Slash32([s[0], s[1]]))
        }
    }
}

/// Extract fine subnet prefix (`/24` for IPv4, `/48` for IPv6) directly from a canonical `IpAddr` (H-29).
pub fn fine_prefix_for_ip(ip: IpAddr, allow_loopback_multi: bool) -> Option<FinePrefix> {
    let ip = canonicalize_ip(ip);
    if allow_loopback_multi && ip.is_loopback() {
        return None;
    }
    match ip {
        IpAddr::V4(v4) => {
            let o = v4.octets();
            Some(FinePrefix::V4Slash24([o[0], o[1], o[2]]))
        }
        IpAddr::V6(v6) => {
            let s = v6.segments();
            Some(FinePrefix::V6Slash48([s[0], s[1], s[2]]))
        }
    }
}

/// Cap any ban/host key strictly to `<= 256` bytes so `PeerBanManager::to_bytes` /
/// `load_from_bytes` never fail closed on long DNS hostnames with ports (`L-3`).
fn cap_key_256(key: String) -> String {
    if key.len() <= 256 {
        return key;
    }
    let digest = domain_digest_256(b"VRNM_P2P_LONG_KEY_V1", &[key.as_bytes()]);
    let mut out = String::with_capacity(5 + 64);
    out.push_str("sha3:");
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// Extract coarse subnet prefix (`/16` for IPv4, `/32` for IPv6), preferring a permanently stored
/// `resolved_ip` over `peer_ip_cache` so TTL expiry or cache eviction never bypasses diversity (H-29).
///
/// Returns `Ok(None)` ONLY for loopback exemptions (`allow_loopback_multi`), and `Err(...)` for
/// malformed/portless peer addresses so callers fail closed instead of bypassing diversity (`L-2`).
pub fn coarse_prefix_of_peer(
    addr: &str,
    resolved_ip: Option<IpAddr>,
    allow_loopback_multi: bool,
) -> Result<Option<CoarsePrefix>, String> {
    if let Some(ip) = resolved_ip {
        return Ok(coarse_prefix_for_ip(ip, allow_loopback_multi));
    }
    let host = extract_host(addr)
        .ok_or_else(|| format!("L-2: malformed or portless peer address '{addr}'"))?;
    if allow_loopback_multi && is_loopback_addr(addr) {
        return Ok(None);
    }
    if let Some(ip) = cached_or_literal_peer_ip(addr) {
        return Ok(coarse_prefix_for_ip(ip, allow_loopback_multi));
    }
    Ok(Some(CoarsePrefix::Host(cap_key_256(host.to_ascii_lowercase()))))
}

/// Extract fine subnet prefix (`/24` for IPv4, `/48` for IPv6), preferring a permanently stored
/// `resolved_ip` over `peer_ip_cache` so TTL expiry or cache eviction never bypasses diversity (H-29).
///
/// Returns `Ok(None)` ONLY for loopback exemptions (`allow_loopback_multi`), and `Err(...)` for
/// malformed/portless peer addresses so callers fail closed instead of bypassing diversity (`L-2`).
pub fn fine_prefix_of_peer(
    addr: &str,
    resolved_ip: Option<IpAddr>,
    allow_loopback_multi: bool,
) -> Result<Option<FinePrefix>, String> {
    if let Some(ip) = resolved_ip {
        return Ok(fine_prefix_for_ip(ip, allow_loopback_multi));
    }
    let host = extract_host(addr)
        .ok_or_else(|| format!("L-2: malformed or portless peer address '{addr}'"))?;
    if allow_loopback_multi && is_loopback_addr(addr) {
        return Ok(None);
    }
    if let Some(ip) = cached_or_literal_peer_ip(addr) {
        return Ok(fine_prefix_for_ip(ip, allow_loopback_multi));
    }
    Ok(Some(FinePrefix::Host(cap_key_256(host.to_ascii_lowercase()))))
}

/// Extract coarse subnet prefix (`/16` for IPv4, `/32` for IPv6) for outbound/tried diversity.
/// Uses literal IP or cached pre-resolved IP (never blocks on DNS inside locks, M-15, L-2).
pub fn coarse_prefix_of(
    addr: &str,
    allow_loopback_multi: bool,
) -> Result<Option<CoarsePrefix>, String> {
    coarse_prefix_of_peer(addr, None, allow_loopback_multi)
}

/// Extract fine subnet prefix (`/24` for IPv4, `/48` for IPv6) for inbound diversity & ban cooldown.
/// Uses literal IP or cached pre-resolved IP (never blocks on DNS inside locks, M-15, L-2).
pub fn fine_prefix_of(
    addr: &str,
    allow_loopback_multi: bool,
) -> Result<Option<FinePrefix>, String> {
    fine_prefix_of_peer(addr, None, allow_loopback_multi)
}

/// Compute Kademlia XOR distance bucket index (`0..=255`, where `0` = MSB differs, `255` = identical).
pub fn kademlia_bucket_index(a: &NodeId, b: &NodeId) -> usize {
    for byte_idx in 0..32 {
        let diff = a[byte_idx] ^ b[byte_idx];
        if diff != 0 {
            return byte_idx * 8 + (diff.leading_zeros() as usize);
        }
    }
    255
}

/// Derive a deterministic `NodeId` from a peer's advertised address and optional public key root.
pub fn derive_node_id(pub_key_or_label: &[u8], numeric_id: u64) -> NodeId {
    domain_digest_256(
        b"VRNM_NODE_ID_V1",
        &[pub_key_or_label, &numeric_id.to_le_bytes()],
    )
}

// ============================================================================
// Challenge-Response Peer Handshake
// ============================================================================

/// Liveness & identity challenge sent by a node before promoting a peer to `TriedTable`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandshakeChallenge {
    pub challenger_id: NodeId,
    pub nonce: [u8; 32],
    pub timestamp_secs: u64,
}

impl HandshakeChallenge {
    pub fn canonical_bytes(&self, responder_id: &NodeId, advertise_addr: &str) -> Vec<u8> {
        let mut out = Vec::with_capacity(96 + advertise_addr.len());
        out.extend_from_slice(b"VRNM_HANDSHAKE_V1");
        out.extend_from_slice(&self.challenger_id);
        out.extend_from_slice(&self.nonce);
        out.extend_from_slice(&self.timestamp_secs.to_le_bytes());
        out.extend_from_slice(responder_id);
        out.extend_from_slice(advertise_addr.as_bytes());
        out
    }
}

/// Signed response proving live control of `responder_id` and `advertise_addr`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandshakeResponse {
    pub responder_id: NodeId,
    pub advertise_addr: String,
    pub challenge_nonce: [u8; 32],
    pub validator_id: Option<ValidatorId>,
    pub vote_sig: Option<ValidatorVoteSig>,
    pub identity_proof_digest: Digest32,
}

impl HandshakeResponse {
    /// Verify a peer's handshake response against `challenge` (and `verifier` if validator-backed),
    /// enforcing challenge timestamp freshness within `max_age_secs` (M-22).
    pub fn verify_with_freshness(
        &self,
        challenge: &HandshakeChallenge,
        verifier: Option<&dyn ConsensusAuthVerifier>,
        now_secs: u64,
        max_age_secs: u64,
    ) -> Result<(), String> {
        if now_secs.abs_diff(challenge.timestamp_secs) > max_age_secs {
            return Err("handshake challenge timestamp expired or skewed".to_string());
        }
        self.verify(challenge, verifier)
    }

    /// Shared nonce, digest, and validator-signature verification core (M-22).
    fn verify_core(
        &self,
        challenge: &HandshakeChallenge,
        verifier: Option<&dyn ConsensusAuthVerifier>,
        allow_non_validator_sig: bool,
    ) -> Result<Vec<u8>, String> {
        if !ct_eq_32(&self.challenge_nonce, &challenge.nonce) {
            return Err("handshake nonce mismatch".to_string());
        }
        let msg = challenge.canonical_bytes(&self.responder_id, &self.advertise_addr);
        let expected_digest = domain_digest_256(b"VRNM_HS_RESP_V1", &[&msg]);
        if !ct_eq_32(&self.identity_proof_digest, &expected_digest) {
            return Err("handshake identity digest mismatch".to_string());
        }
        if let Some(vid) = self.validator_id {
            let sig = self
                .vote_sig
                .as_ref()
                .ok_or_else(|| format!("validator {vid} handshake missing required signature"))?;
            let v = verifier.ok_or_else(|| {
                format!("validator {vid} handshake cannot be verified without ConsensusAuthVerifier")
            })?;
            if !v.verify_validator_vote(vid, &msg, sig) {
                return Err(format!("validator {vid} failed handshake signature check"));
            }
        } else if !allow_non_validator_sig {
            return Err(
                "HIGH-12: unauthenticated handshake response (validator_id=None) rejected; require validator signature or verify_authenticated_peer"
                    .to_string(),
            );
        }
        Ok(msg)
    }

    /// Verify a peer's handshake response against `challenge` AND enforce cryptographic identity
    /// proof (`validator_id + vote_sig` verified by `ConsensusAuthVerifier` OR self-authenticated
    /// `HashOtsPublicKey` whose `derive_node_id(&pk.merkle_root, pk.validator_id) == responder_id`, M-22).
    pub fn verify_authenticated_peer(
        &self,
        challenge: &HandshakeChallenge,
        verifier: Option<&dyn ConsensusAuthVerifier>,
        peer_ots_pk: Option<&crate::safety_finality::HashOtsPublicKey>,
        now_secs: u64,
        max_age_secs: u64,
    ) -> Result<(), String> {
        if now_secs.abs_diff(challenge.timestamp_secs) > max_age_secs {
            return Err("handshake challenge timestamp expired or skewed".to_string());
        }
        let msg = self.verify_core(challenge, verifier, true)?;
        if self.validator_id.is_some() {
            return Ok(());
        }
        let Some(pk) = peer_ots_pk else {
            return Err("non-validator handshake requires peer OTS public key".to_string());
        };
        let expected_id = derive_node_id(&pk.merkle_root, pk.validator_id);
        if !ct_eq_32(&self.responder_id, &expected_id) {
            return Err("responder_id does not match peer OTS public key".to_string());
        }
        let Some(sig) = self.vote_sig.as_ref() else {
            return Err("non-validator handshake missing peer OTS signature".to_string());
        };
        let mut reg = crate::safety_finality::ValidatorAuthRegistry::new();
        reg.register_public_key(pk.clone());
        if !reg.verify_validator_vote(pk.validator_id, &msg, sig) {
            return Err("peer OTS handshake signature verification failed".to_string());
        }
        Ok(())
    }

    /// Verify a peer's handshake response against `challenge` (and `verifier` if validator-backed).
    pub fn verify(
        &self,
        challenge: &HandshakeChallenge,
        verifier: Option<&dyn ConsensusAuthVerifier>,
    ) -> Result<(), String> {
        self.verify_core(challenge, verifier, false)?;
        Ok(())
    }

    /// Construct an authenticated handshake response for `challenge`.
    pub fn build(
        challenge: &HandshakeChallenge,
        responder_id: NodeId,
        advertise_addr: String,
        validator_id: Option<ValidatorId>,
        vote_sig: Option<ValidatorVoteSig>,
    ) -> Self {
        let msg = challenge.canonical_bytes(&responder_id, &advertise_addr);
        let identity_proof_digest = domain_digest_256(b"VRNM_HS_RESP_V1", &[&msg]);
        Self {
            responder_id,
            advertise_addr,
            challenge_nonce: challenge.nonce,
            validator_id,
            vote_sig,
            identity_proof_digest,
        }
    }
}

// ============================================================================
// Deterministic Misbehavior Ban Scoring (`PeerBanManager`)
// ============================================================================

/// Categorized P2P misbehavior offenses and their deterministic ban-score penalties.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BanReason {
    /// Sent an invalid block header, bad QC, or supply-violating block (`+100`: instant ban).
    InvalidBlockHeader,
    /// Double-signing / equivocation detected (`+100`: instant ban).
    Equivocation,
    /// Claimed a spoofed/unverifiable chain height or forged sync payload (`+60`).
    SpoofedSyncHeight,
    /// Submitted an invalid or forged fraud proof (`+50`).
    InvalidFraudProof,
    /// Failed authentication / handshake challenge (`+25`).
    AuthFailure,
    /// Rate-limit or spam abuse (`+20`).
    RateLimitAbuse,
    /// Malformed envelope or protocol framing (`+10`).
    MalformedMessage,
}

impl BanReason {
    #[inline]
    pub const fn penalty(self) -> u32 {
        match self {
            Self::InvalidBlockHeader | Self::Equivocation => 100,
            Self::SpoofedSyncHeight => 60,
            Self::InvalidFraudProof => 50,
            Self::AuthFailure => 25,
            Self::RateLimitAbuse => 20,
            Self::MalformedMessage => 10,
        }
    }
}

/// Maximum tracked peer entries in [`PeerBanManager`] (bounds RAM under Sybil spam, M-14).
pub const MAX_BAN_TRACKED_PEERS: usize = 16_384;

/// Number of distinct peer bans within one fine subnet (`/24` v4, `/48` v6) before the
/// entire subnet is automatically blocked (M-14).
pub const SUBNET_BAN_STRIKE_THRESHOLD: u32 = 4;

/// Normalize a peer address into a canonical ban key, preferring a permanently stored `resolved_ip`
/// over the transient `peer_ip_cache` (H-29).
fn normalize_ban_key_with_ip(
    peer_addr: &str,
    resolved_ip: Option<IpAddr>,
    allow_loopback_multi: bool,
) -> String {
    let eff_ip = resolved_ip
        .map(canonicalize_ip)
        .or_else(|| cached_or_literal_peer_ip(peer_addr));
    if allow_loopback_multi
        && (eff_ip.is_some_and(|ip| ip.is_loopback()) || is_loopback_addr(peer_addr))
    {
        return cap_key_256(peer_addr.trim().to_ascii_lowercase());
    }
    if let Some(ip) = eff_ip {
        return cap_key_256(ip.to_string());
    }
    if let Some(host) = extract_host(peer_addr) {
        return cap_key_256(host.to_ascii_lowercase());
    }
    cap_key_256(peer_addr.trim().to_ascii_lowercase())
}

fn normalize_ban_key(peer_addr: &str, allow_loopback_multi: bool) -> String {
    normalize_ban_key_with_ip(peer_addr, None, allow_loopback_multi)
}

/// Deterministic per-peer and per-subnet ban manager with bounded memory, expiring subnet
/// strikes, and oldest-expiry/LRU eviction (M-22).
#[derive(Debug, Clone)]
pub struct PeerBanManager {
    ban_threshold: u32,
    ban_duration_secs: u64,
    scores: BTreeMap<String, u32>,
    /// Tracks last offense timestamp per key for LRU eviction (never lexicographic IP eviction, M-22).
    last_offense_secs: BTreeMap<String, u64>,
    banned_until: BTreeMap<String, u64>,
    /// Per-subnet `(strike_count, expires_at_secs)` so transient subnet strikes expire cleanly (M-22).
    subnet_strikes: BTreeMap<FinePrefix, (u32, u64)>,
    /// M-14: Distinct actively banned peer keys per `FinePrefix` (`peer_key -> expiry_secs`) so
    /// re-banning 1-2 staggered IPs after expiry can NEVER accumulate premature `/24` or `/48`
    /// subnet-wide bans (`SUBNET_BAN_STRIKE_THRESHOLD = 4` requires 4 distinct active peers).
    subnet_strike_peers: BTreeMap<FinePrefix, BTreeMap<String, u64>>,
    allow_loopback_multi: bool,
}

impl Default for PeerBanManager {
    fn default() -> Self {
        Self::new(DEFAULT_BAN_THRESHOLD, DEFAULT_BAN_DURATION_SECS, false)
    }
}

impl PeerBanManager {
    pub fn new(ban_threshold: u32, ban_duration_secs: u64, allow_loopback_multi: bool) -> Self {
        Self {
            ban_threshold: ban_threshold.max(1),
            ban_duration_secs: ban_duration_secs.max(1),
            scores: BTreeMap::new(),
            last_offense_secs: BTreeMap::new(),
            banned_until: BTreeMap::new(),
            subnet_strikes: BTreeMap::new(),
            subnet_strike_peers: BTreeMap::new(),
            allow_loopback_multi,
        }
    }

    /// Update loopback multi-peer policy (M-15).
    pub fn set_allow_loopback_multi(&mut self, allow: bool) {
        self.allow_loopback_multi = allow;
    }

    /// Record a misbehavior offense for `peer_addr`. Returns `true` if the peer is now banned.
    pub fn record_offense(&mut self, peer_addr: &str, reason: BanReason, now_secs: u64) -> bool {
        self.record_offense_with_ip(peer_addr, None, reason, now_secs)
    }

    /// Record a misbehavior offense using a permanently stored `resolved_ip` (H-29).
    pub fn record_offense_with_ip(
        &mut self,
        peer_addr: &str,
        resolved_ip: Option<IpAddr>,
        reason: BanReason,
        now_secs: u64,
    ) -> bool {
        let key = normalize_ban_key_with_ip(peer_addr, resolved_ip, self.allow_loopback_multi);
        if self.scores.len() >= MAX_BAN_TRACKED_PEERS && !self.scores.contains_key(&key) {
            self.prune_expired(now_secs);
            if self.scores.len() >= MAX_BAN_TRACKED_PEERS {
                // M-22: Evict oldest-touched non-banned score first, else earliest-expiring ban (LRU),
                // NEVER the lexicographically smallest IP!
                let evict = self
                    .scores
                    .keys()
                    .filter(|k| !self.banned_until.contains_key(*k))
                    .min_by_key(|k| self.last_offense_secs.get(*k).copied().unwrap_or(0))
                    .cloned()
                    .or_else(|| {
                        self.banned_until
                            .iter()
                            .min_by_key(|(_, until)| **until)
                            .map(|(k, _)| k.clone())
                    });
                if let Some(evict) = evict {
                    self.scores.remove(&evict);
                    self.last_offense_secs.remove(&evict);
                    self.banned_until.remove(&evict);
                }
            }
        }
        // M-14: If this peer's prior ban has expired (`now_secs >= until`), clear the expired ban
        // AND reset its score to 0 so a single minor offense (+10) after ban expiry NEVER triggers
        // an instant re-ban or inflates subnet strike counts!
        let mut was_banned = false;
        if let Some(&until) = self.banned_until.get(&key) {
            if now_secs < until {
                was_banned = true;
            } else {
                self.banned_until.remove(&key);
                self.scores.remove(&key);
            }
        }
        self.last_offense_secs.insert(key.clone(), now_secs);
        let entry = self.scores.entry(key.clone()).or_insert(0);
        *entry = entry.saturating_add(reason.penalty());
        if *entry >= self.ban_threshold {
            let expiry = now_secs.saturating_add(self.ban_duration_secs);
            self.banned_until.insert(key.clone(), expiry);
            if !was_banned {
                let prefix_opt = match fine_prefix_of_peer(
                    peer_addr,
                    resolved_ip,
                    self.allow_loopback_multi,
                ) {
                    Ok(opt) => opt,
                    Err(_) => Some(FinePrefix::Host(key.clone())),
                };
                if let Some(prefix) = prefix_opt {
                    if self.subnet_strikes.len() >= MAX_BAN_TRACKED_PEERS
                        && !self.subnet_strikes.contains_key(&prefix)
                    {
                        if let Some(oldest_k) = self
                            .subnet_strikes
                            .iter()
                            .min_by_key(|(_, (_, exp))| *exp)
                            .map(|(k, _)| k.clone())
                        {
                            self.subnet_strikes.remove(&oldest_k);
                            self.subnet_strike_peers.remove(&oldest_k);
                        }
                    }
                    // M-14: Track DISTINCT actively banned peer keys per FinePrefix (pruning
                    // expired peers first) instead of blindly incrementing a raw counter.
                    let peers_map = self.subnet_strike_peers.entry(prefix.clone()).or_default();
                    peers_map.retain(|_, exp| now_secs < *exp);
                    peers_map.insert(key, expiry);
                    let distinct_count = peers_map.len() as u32;
                    let max_exp = peers_map.values().copied().max().unwrap_or(expiry);
                    self.subnet_strikes.insert(prefix, (distinct_count, max_exp));
                }
            }
            true
        } else {
            false
        }
    }

    /// True if `peer_addr` (by IP/normalized key) or its fine subnet (`>= 4` unexpired strikes) is banned.
    pub fn is_banned(&self, peer_addr: &str, now_secs: u64) -> bool {
        self.is_banned_with_ip(peer_addr, None, now_secs)
    }

    /// Check ban status using a permanently stored `resolved_ip` so `peer_ip_cache` eviction
    /// cannot bypass IP or subnet bans on DNS peers (H-29).
    pub fn is_banned_with_ip(
        &self,
        peer_addr: &str,
        resolved_ip: Option<IpAddr>,
        now_secs: u64,
    ) -> bool {
        let key = normalize_ban_key_with_ip(peer_addr, resolved_ip, self.allow_loopback_multi);
        if self
            .banned_until
            .get(&key)
            .is_some_and(|&until| now_secs < until)
        {
            return true;
        }
        let prefix_opt = match fine_prefix_of_peer(
            peer_addr,
            resolved_ip,
            self.allow_loopback_multi,
        ) {
            Ok(opt) => opt,
            Err(_) => Some(FinePrefix::Host(key)),
        };
        if let Some(prefix) = prefix_opt
            && self
                .subnet_strikes
                .get(&prefix)
                .is_some_and(|&(s, exp)| now_secs < exp && s >= SUBNET_BAN_STRIKE_THRESHOLD)
        {
            return true;
        }
        false
    }

    /// M-03: Returns `true` ONLY when the peer's `/24` (IPv4) or `/48` (IPv6) subnet prefix has
    /// reached `SUBNET_BAN_STRIKE_THRESHOLD` active strikes.
    pub fn is_subnet_banned_with_ip(
        &self,
        peer_addr: &str,
        resolved_ip: Option<IpAddr>,
        now_secs: u64,
    ) -> bool {
        let Ok(Some(prefix)) =
            fine_prefix_of_peer(peer_addr, resolved_ip, self.allow_loopback_multi)
        else {
            return false;
        };
        self.subnet_strikes
            .get(&prefix)
            .is_some_and(|&(s, exp)| now_secs < exp && s >= SUBNET_BAN_STRIKE_THRESHOLD)
    }

    /// Current accumulated misbehavior score for `peer_addr`.
    pub fn score_of(&self, peer_addr: &str) -> u32 {
        let key = normalize_ban_key(peer_addr, self.allow_loopback_multi);
        self.scores.get(&key).copied().unwrap_or(0)
    }

    /// Number of banned peers currently recorded.
    pub fn active_ban_count(&self, now_secs: u64) -> usize {
        self.banned_until
            .values()
            .filter(|&&until| now_secs < until)
            .count()
    }

    /// Number of subnet bans recorded for `peer_addr`'s fine subnet prefix.
    pub fn subnet_ban_strikes(&self, peer_addr: &str) -> u32 {
        fine_prefix_of(peer_addr, self.allow_loopback_multi)
            .ok()
            .flatten()
            .and_then(|p| self.subnet_strikes.get(&p).map(|&(s, _)| s))
            .unwrap_or(0)
    }

    /// Purge expired bans and expired subnet strikes to keep memory bounded (M-22).
    pub fn prune_expired(&mut self, now_secs: u64) {
        let expired: Vec<String> = self
            .banned_until
            .iter()
            .filter(|&(_, &until)| now_secs >= until)
            .map(|(k, _)| k.clone())
            .collect();
        for k in expired {
            self.banned_until.remove(&k);
            self.scores.remove(&k);
            self.last_offense_secs.remove(&k);
        }
        self.subnet_strikes.retain(|_, &mut (_, exp)| now_secs < exp);
        self.subnet_strike_peers.retain(|_, peers| {
            peers.retain(|_, exp| now_secs < *exp);
            !peers.is_empty()
        });
    }

    /// Serialize ban scores, active bans, and subnet strikes into a bounded binary format (`VP2PBAN1`)
    /// for crash-safe MAC-authenticated persistence across `P2pNode` restarts (H-28).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            64 + self.scores.len() * 32
                + self.banned_until.len() * 32
                + self.subnet_strikes.len() * 24,
        );
        out.extend_from_slice(b"VP2PBAN1");
        out.extend_from_slice(&(self.scores.len() as u32).to_le_bytes());
        for (k, &score) in &self.scores {
            let kb = k.as_bytes();
            out.extend_from_slice(&(kb.len() as u32).to_le_bytes());
            out.extend_from_slice(kb);
            out.extend_from_slice(&score.to_le_bytes());
        }
        out.extend_from_slice(&(self.last_offense_secs.len() as u32).to_le_bytes());
        for (k, &ts) in &self.last_offense_secs {
            let kb = k.as_bytes();
            out.extend_from_slice(&(kb.len() as u32).to_le_bytes());
            out.extend_from_slice(kb);
            out.extend_from_slice(&ts.to_le_bytes());
        }
        out.extend_from_slice(&(self.banned_until.len() as u32).to_le_bytes());
        for (k, &until) in &self.banned_until {
            let kb = k.as_bytes();
            out.extend_from_slice(&(kb.len() as u32).to_le_bytes());
            out.extend_from_slice(kb);
            out.extend_from_slice(&until.to_le_bytes());
        }
        out.extend_from_slice(&(self.subnet_strikes.len() as u32).to_le_bytes());
        for (prefix, &(strikes, exp)) in &self.subnet_strikes {
            match prefix {
                FinePrefix::V4Slash24(o) => {
                    out.push(0u8);
                    out.extend_from_slice(o);
                }
                FinePrefix::V6Slash48(s) => {
                    out.push(1u8);
                    for seg in s {
                        out.extend_from_slice(&seg.to_le_bytes());
                    }
                }
                FinePrefix::Host(h) => {
                    out.push(2u8);
                    let hb = h.as_bytes();
                    out.extend_from_slice(&(hb.len() as u32).to_le_bytes());
                    out.extend_from_slice(hb);
                }
            }
            out.extend_from_slice(&strikes.to_le_bytes());
            out.extend_from_slice(&exp.to_le_bytes());
        }
        out
    }

    /// Restore ban scores, active bans, and subnet strikes from bytes produced by [`Self::to_bytes`]
    /// (H-28). Fails closed on corrupt magic, length bounds, or trailing bytes.
    pub fn load_from_bytes(&mut self, bytes: &[u8]) -> Result<(), String> {
        if bytes.len() < 8 || &bytes[0..8] != b"VP2PBAN1" {
            return Err("invalid PeerBanManager magic (expected VP2PBAN1)".to_string());
        }
        let mut off = 8usize;
        let read_u32 = |off: &mut usize| -> Result<u32, String> {
            if *off + 4 > bytes.len() {
                return Err("truncated PeerBanManager u32".to_string());
            }
            let v = u32::from_le_bytes(bytes[*off..*off + 4].try_into().unwrap());
            *off += 4;
            Ok(v)
        };
        let read_u64 = |off: &mut usize| -> Result<u64, String> {
            if *off + 8 > bytes.len() {
                return Err("truncated PeerBanManager u64".to_string());
            }
            let v = u64::from_le_bytes(bytes[*off..*off + 8].try_into().unwrap());
            *off += 8;
            Ok(v)
        };
        let read_str = |off: &mut usize| -> Result<String, String> {
            let len = read_u32(off)? as usize;
            if len > 256 || *off + len > bytes.len() {
                return Err("invalid PeerBanManager string length".to_string());
            }
            let s = std::str::from_utf8(&bytes[*off..*off + len])
                .map_err(|_| "invalid UTF-8 in PeerBanManager".to_string())?
                .to_string();
            *off += len;
            Ok(s)
        };

        let scores_cnt = read_u32(&mut off)? as usize;
        if scores_cnt > MAX_BAN_TRACKED_PEERS {
            return Err("PeerBanManager scores count exceeds cap".to_string());
        }
        let mut new_scores = BTreeMap::new();
        for _ in 0..scores_cnt {
            let k = read_str(&mut off)?;
            let score = read_u32(&mut off)?;
            new_scores.insert(k, score);
        }

        let last_cnt = read_u32(&mut off)? as usize;
        if last_cnt > MAX_BAN_TRACKED_PEERS {
            return Err("PeerBanManager last_offense count exceeds cap".to_string());
        }
        let mut new_last = BTreeMap::new();
        for _ in 0..last_cnt {
            let k = read_str(&mut off)?;
            let ts = read_u64(&mut off)?;
            new_last.insert(k, ts);
        }

        let ban_cnt = read_u32(&mut off)? as usize;
        if ban_cnt > MAX_BAN_TRACKED_PEERS {
            return Err("PeerBanManager banned_until count exceeds cap".to_string());
        }
        let mut new_banned = BTreeMap::new();
        for _ in 0..ban_cnt {
            let k = read_str(&mut off)?;
            let until = read_u64(&mut off)?;
            new_banned.insert(k, until);
        }

        let subnet_cnt = read_u32(&mut off)? as usize;
        if subnet_cnt > MAX_BAN_TRACKED_PEERS {
            return Err("PeerBanManager subnet_strikes count exceeds cap".to_string());
        }
        let mut new_subnets = BTreeMap::new();
        for _ in 0..subnet_cnt {
            if off >= bytes.len() {
                return Err("truncated PeerBanManager subnet tag".to_string());
            }
            let tag = bytes[off];
            off += 1;
            let prefix = match tag {
                0 => {
                    if off + 3 > bytes.len() {
                        return Err("truncated PeerBanManager V4Slash24".to_string());
                    }
                    let o = [bytes[off], bytes[off + 1], bytes[off + 2]];
                    off += 3;
                    FinePrefix::V4Slash24(o)
                }
                1 => {
                    if off + 6 > bytes.len() {
                        return Err("truncated PeerBanManager V6Slash48".to_string());
                    }
                    let s0 = u16::from_le_bytes([bytes[off], bytes[off + 1]]);
                    let s1 = u16::from_le_bytes([bytes[off + 2], bytes[off + 3]]);
                    let s2 = u16::from_le_bytes([bytes[off + 4], bytes[off + 5]]);
                    off += 6;
                    FinePrefix::V6Slash48([s0, s1, s2])
                }
                2 => FinePrefix::Host(read_str(&mut off)?),
                _ => return Err("unknown PeerBanManager subnet tag".to_string()),
            };
            let strikes = read_u32(&mut off)?;
            let exp = read_u64(&mut off)?;
            new_subnets.insert(prefix, (strikes, exp));
        }

        if off != bytes.len() {
            return Err("trailing bytes in PeerBanManager state".to_string());
        }

        self.scores = new_scores;
        self.last_offense_secs = new_last;
        self.banned_until = new_banned;
        self.subnet_strikes = new_subnets;
        self.subnet_strike_peers.clear();
        for (k, &until) in &self.banned_until {
            let ip_opt = k.parse::<IpAddr>().ok();
            let prefix_opt = match fine_prefix_of_peer(k, ip_opt, self.allow_loopback_multi) {
                Ok(opt) => opt,
                Err(_) => Some(FinePrefix::Host(k.clone())),
            };
            if let Some(prefix) = prefix_opt {
                self.subnet_strike_peers
                    .entry(prefix)
                    .or_default()
                    .insert(k.clone(), until);
            }
        }
        Ok(())
    }
}

// ============================================================================
// Anti-Eclipse Peer Table (Kademlia XOR Buckets + Tried/New + Outbound/Inbound)
// ============================================================================

/// Verified or candidate peer descriptor in [`AntiEclipsePeerTable`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MeshPeer {
    pub node_id: NodeId,
    pub addr: String,
    /// Permanently stored canonical resolved `IpAddr` for this peer so subnet diversity and IP
    /// bans never fall back to raw hostnames on `peer_ip_cache` TTL expiry or eviction (H-29).
    pub resolved_ip: Option<IpAddr>,
    pub validator_id: Option<ValidatorId>,
    pub verified_height: u64,
    pub verified_tip_hash: Digest32,
    pub last_seen_secs: u64,
    pub dialback_verified: bool,
    pub is_anchor: bool,
}

/// Anti-eclipse peer manager separating:
/// - `anchors`: operator-persisted honest anchor peers (never evicted by gossip),
/// - `outbound`: active outbound peers with strict `/16` (IPv4) & `/32` (IPv6) diversity,
/// - `inbound`: active inbound peers with strict `/24` (IPv4) & `/48` (IPv6) caps,
/// - `tried_table`: dial-back-verified peers indexed in Kademlia XOR distance buckets,
/// - `new_table`: unverified gossiped addresses (bounded, freely evictable, never displacing `tried`
///   or `outbound`).
#[derive(Debug, Clone)]
pub struct AntiEclipsePeerTable {
    self_id: NodeId,
    policy: SubnetDiversityPolicy,
    max_outbound: usize,
    max_inbound: usize,
    max_tried: usize,
    max_new: usize,
    anchors: BTreeSet<String>,
    outbound: BTreeMap<String, MeshPeer>,
    inbound: BTreeMap<String, MeshPeer>,
    tried: BTreeMap<String, MeshPeer>,
    new_table: BTreeMap<String, MeshPeer>,
    /// Kademlia XOR distance buckets (`bucket_idx -> set of tried peer addrs`, max `KADEMLIA_BUCKET_K`).
    k_buckets: BTreeMap<usize, BTreeSet<String>>,
}

impl AntiEclipsePeerTable {
    pub fn new(self_id: NodeId, policy: SubnetDiversityPolicy) -> Self {
        Self {
            self_id,
            policy,
            max_outbound: DEFAULT_MAX_OUTBOUND_SLOTS,
            max_inbound: DEFAULT_MAX_INBOUND_SLOTS,
            max_tried: DEFAULT_MAX_TRIED_PEERS,
            max_new: DEFAULT_MAX_NEW_PEERS,
            anchors: BTreeSet::new(),
            outbound: BTreeMap::new(),
            inbound: BTreeMap::new(),
            tried: BTreeMap::new(),
            new_table: BTreeMap::new(),
            k_buckets: BTreeMap::new(),
        }
    }

    pub fn with_limits(
        mut self,
        max_outbound: usize,
        max_inbound: usize,
        max_tried: usize,
        max_new: usize,
    ) -> Self {
        self.max_outbound = max_outbound.max(1);
        self.max_inbound = max_inbound.max(1);
        self.max_tried = max_tried.max(1);
        self.max_new = max_new.max(1);
        self
    }

    pub fn contains_new(&self, addr: &str) -> bool {
        self.new_table.contains_key(addr)
    }

    pub fn get_new(&self, addr: &str) -> Option<&MeshPeer> {
        self.new_table.get(addr)
    }

    pub fn is_tried_anchor(&self, addr: &str) -> bool {
        self.anchors.contains(addr) || self.tried.get(addr).is_some_and(|p| p.is_anchor)
    }

    /// Pin an anchor peer (survives gossip floods and restart rotation).
    /// L-12: Removes any prior `tried` / `k_buckets` slot first if `node_id` changed.
    pub fn pin_anchor(&mut self, mut peer: MeshPeer) {
        if peer.resolved_ip.is_none() {
            peer.resolved_ip = cached_or_literal_peer_ip(&peer.addr);
        }
        peer.is_anchor = true;
        peer.dialback_verified = true;
        let addr = peer.addr.clone();
        self.anchors.insert(addr.clone());
        self.remove_from_tried(&addr);
        self.insert_into_tried_unchecked(peer.clone());
        self.outbound.insert(addr, peer);
    }

    /// H-17: Returns `true` if `addr` is tracked in any active peer table (`new_table`, `tried`,
    /// `inbound`, `outbound`, or `anchors`).
    pub fn contains_addr(&self, addr: &str) -> bool {
        self.new_table.contains_key(addr)
            || self.tried.contains_key(addr)
            || self.inbound.contains_key(addr)
            || self.outbound.contains_key(addr)
            || self.anchors.contains(addr)
    }

    /// Insert an unverified gossiped/announced peer into `NewTable` ONLY.
    ///
    /// Unsolicited announcements can NEVER enter `TriedTable` or evict `outbound` / `anchors`.
    pub fn insert_unverified(
        &mut self,
        peer: MeshPeer,
        bans: &PeerBanManager,
        now_secs: u64,
    ) -> Result<bool, String> {
        self.insert_unverified_returning_evicted(peer, bans, now_secs)
            .map(|(is_new, _)| is_new)
    }

    /// H-17: Variant of [`Self::insert_unverified`] that also returns any evicted `new_table`
    /// address so callers (`P2pNodeState`) can immediately prune `peer_resolved_ips` without
    /// unbounded memory leaks.
    pub fn insert_unverified_returning_evicted(
        &mut self,
        mut peer: MeshPeer,
        bans: &PeerBanManager,
        now_secs: u64,
    ) -> Result<(bool, Option<String>), String> {
        // M-04: Preserve any previously stored `resolved_ip` across table entries so expiring
        // `peer_ip_cache` never overwrites a known IP with `None`!
        if peer.resolved_ip.is_none() {
            peer.resolved_ip = self
                .new_table
                .get(&peer.addr)
                .and_then(|p| p.resolved_ip)
                .or_else(|| self.tried.get(&peer.addr).and_then(|p| p.resolved_ip))
                .or_else(|| self.inbound.get(&peer.addr).and_then(|p| p.resolved_ip))
                .or_else(|| self.outbound.get(&peer.addr).and_then(|p| p.resolved_ip))
                .or_else(|| cached_or_literal_peer_ip(&peer.addr));
        }
        if bans.is_banned_with_ip(&peer.addr, peer.resolved_ip, now_secs) {
            return Err("peer is banned".to_string());
        }
        if ct_eq_32(&peer.node_id, &self.self_id) {
            return Ok((false, None));
        }
        if self.tried.contains_key(&peer.addr) {
            return Ok((false, None));
        }
        peer.dialback_verified = false;
        peer.is_anchor = false;

        let mut evicted_addr = None;
        // Enforce fine subnet cap even inside NewTable using permanently stored resolved_ip (H-29, L-19, L-2).
        if !self.new_table.contains_key(&peer.addr) {
            if let Some(fine) =
                fine_prefix_of_peer(&peer.addr, peer.resolved_ip, self.policy.allow_loopback_multi)?
            {
                let cap = match fine {
                    FinePrefix::V6Slash48(_) => self.policy.max_inbound_per_v6_48,
                    _ => self.policy.max_inbound_per_v4_24,
                };
                let same_fine = self
                    .new_table
                    .iter()
                    .filter(|(a, p)| {
                        fine_prefix_of_peer(a, p.resolved_ip, self.policy.allow_loopback_multi)
                            .ok()
                            .flatten()
                            .as_ref()
                            == Some(&fine)
                    })
                    .count();
                if same_fine >= cap {
                    return Err("new_table per-subnet diversity cap reached".to_string());
                }
            }
            if self.new_table.len() >= self.max_new
                && let Some(oldest) = self
                    .new_table
                    .iter()
                    .min_by_key(|(_, p)| p.last_seen_secs)
                    .map(|(k, _)| k.clone())
            {
                self.new_table.remove(&oldest);
                evicted_addr = Some(oldest);
            }
        }
        let is_new = self.new_table.insert(peer.addr.clone(), peer).is_none();
        Ok((is_new, evicted_addr))
    }

    /// Promote a peer to `TriedTable` AFTER successful outbound dial-back + [`HandshakeResponse`].
    /// Enforces Kademlia bucket capacity (`KADEMLIA_BUCKET_K`) and coarse `/16` diversity caps,
    /// and cleans up stale `k_buckets` membership if an existing `addr` rotates `node_id` (M-22).
    pub fn promote_verified_dialback(
        &mut self,
        mut peer: MeshPeer,
        bans: &PeerBanManager,
        now_secs: u64,
    ) -> Result<bool, String> {
        if peer.resolved_ip.is_none() {
            peer.resolved_ip = self
                .new_table
                .get(&peer.addr)
                .and_then(|p| p.resolved_ip)
                .or_else(|| self.tried.get(&peer.addr).and_then(|p| p.resolved_ip))
                .or_else(|| cached_or_literal_peer_ip(&peer.addr));
        }
        if bans.is_banned_with_ip(&peer.addr, peer.resolved_ip, now_secs) {
            return Err("peer is banned".to_string());
        }
        if ct_eq_32(&peer.node_id, &self.self_id) {
            return Ok(false);
        }
        peer.dialback_verified = true;
        peer.last_seen_secs = now_secs;
        // L-02: Preserve pinned anchor status across re-promotions so callers passing
        // `is_anchor: false` can never strip eviction protection from a pinned anchor peer!
        peer.is_anchor |= self.anchors.contains(&peer.addr);

        let already_tried = self.tried.contains_key(&peer.addr);
        if already_tried {
            let old_node_id = self.tried[&peer.addr].node_id;
            if old_node_id != peer.node_id {
                let old_bucket = kademlia_bucket_index(&self.self_id, &old_node_id);
                let new_bucket = kademlia_bucket_index(&self.self_id, &peer.node_id);
                if old_bucket != new_bucket
                    && self
                        .k_buckets
                        .get(&new_bucket)
                        .is_some_and(|b| b.len() >= KADEMLIA_BUCKET_K)
                {
                    return Err(format!(
                        "Kademlia XOR bucket {new_bucket} full (k={KADEMLIA_BUCKET_K})"
                    ));
                }
                // M-22: Remove old addr entry from its previous k_bucket before re-inserting!
                self.remove_from_tried(&peer.addr);
            }
        } else {
            if let Some(coarse) = coarse_prefix_of_peer(
                &peer.addr,
                peer.resolved_ip,
                self.policy.allow_loopback_multi,
            )? {
                let same_16 = self
                    .tried
                    .iter()
                    .filter(|(a, p)| {
                        coarse_prefix_of_peer(a, p.resolved_ip, self.policy.allow_loopback_multi)
                            .ok()
                            .flatten()
                            .as_ref()
                            == Some(&coarse)
                    })
                    .count();
                if same_16 >= self.policy.max_tried_per_v4_16 {
                    return Err(format!(
                        "eclipse protection: coarse /16 tried cap ({}) reached",
                        self.policy.max_tried_per_v4_16
                    ));
                }
            }

            let bucket_idx = kademlia_bucket_index(&self.self_id, &peer.node_id);
            if self
                .k_buckets
                .get(&bucket_idx)
                .is_some_and(|b| b.len() >= KADEMLIA_BUCKET_K)
            {
                return Err(format!(
                    "Kademlia XOR bucket {bucket_idx} full (k={KADEMLIA_BUCKET_K})"
                ));
            }

            if self.tried.len() >= self.max_tried {
                // Evict stalest non-anchor, non-outbound tried peer (L-02: check self.anchors too).
                let evict_cand = self
                    .tried
                    .iter()
                    .filter(|(addr, p)| {
                        !p.is_anchor
                            && !self.anchors.contains(*addr)
                            && !self.outbound.contains_key(*addr)
                    })
                    .min_by_key(|(_, p)| p.last_seen_secs)
                    .map(|(k, _)| k.clone());
                match evict_cand {
                    Some(k) => self.remove_from_tried(&k),
                    None => return Err("tried peer table full with active outbound/anchor peers".to_string()),
                }
            }
        }

        self.new_table.remove(&peer.addr);
        // L-12: Refresh `self.outbound` if this peer is already in `outbound` so `outbound` never
        // retains a stale `MeshPeer` copy (e.g. old `node_id`, `resolved_ip`, or `verified_height`).
        if self.outbound.contains_key(&peer.addr) {
            self.outbound.insert(peer.addr.clone(), peer.clone());
        }
        self.insert_into_tried_unchecked(peer);
        Ok(!already_tried)
    }

    /// Admit an inbound connection into the strictly isolated `inbound` slot pool.
    /// NEVER affects `outbound` or `anchors`.
    pub fn admit_inbound(
        &mut self,
        mut peer: MeshPeer,
        bans: &PeerBanManager,
        now_secs: u64,
    ) -> Result<(), String> {
        // M-04: Preserve any previously stored `resolved_ip` across table entries so expiring
        // `peer_ip_cache` never overwrites a known IP with `None`!
        if peer.resolved_ip.is_none() {
            peer.resolved_ip = self
                .inbound
                .get(&peer.addr)
                .and_then(|p| p.resolved_ip)
                .or_else(|| self.tried.get(&peer.addr).and_then(|p| p.resolved_ip))
                .or_else(|| self.new_table.get(&peer.addr).and_then(|p| p.resolved_ip))
                .or_else(|| self.outbound.get(&peer.addr).and_then(|p| p.resolved_ip))
                .or_else(|| cached_or_literal_peer_ip(&peer.addr));
        }
        if bans.is_banned_with_ip(&peer.addr, peer.resolved_ip, now_secs) {
            return Err("inbound peer is banned".to_string());
        }
        if self.inbound.contains_key(&peer.addr) {
            self.inbound.insert(peer.addr.clone(), peer);
            return Ok(());
        }
        if let Some(fine) =
            fine_prefix_of_peer(&peer.addr, peer.resolved_ip, self.policy.allow_loopback_multi)?
        {
            let cap = match fine {
                FinePrefix::V6Slash48(_) => self.policy.max_inbound_per_v6_48,
                _ => self.policy.max_inbound_per_v4_24,
            };
            let same_subnet = self
                .inbound
                .iter()
                .filter(|(a, p)| {
                    fine_prefix_of_peer(a, p.resolved_ip, self.policy.allow_loopback_multi)
                        .ok()
                        .flatten()
                        .as_ref()
                        == Some(&fine)
                })
                .count();
            if same_subnet >= cap {
                return Err(format!(
                    "eclipse protection: inbound per-subnet cap ({cap}) exceeded"
                ));
            }
        }
        if self.inbound.len() >= self.max_inbound {
            return Err("inbound connection slots full".to_string());
        }
        self.inbound.insert(peer.addr.clone(), peer);
        Ok(())
    }

    /// Attempt to add a verified `TriedTable` peer as an active outbound connection while strictly
    /// enforcing coarse `/16` (IPv4) / `/32` (IPv6) diversity (`max_outbound_per_v4_16`).
    pub fn connect_outbound(&mut self, addr: &str) -> Result<(), String> {
        if self.outbound.contains_key(addr) {
            return Ok(());
        }
        let Some(peer) = self.tried.get(addr).cloned() else {
            return Err("peer must be dial-back verified in TriedTable before outbound slot".to_string());
        };
        if self.outbound.len() >= self.max_outbound {
            return Err("outbound peer slots full".to_string());
        }
        if let Some(coarse) =
            coarse_prefix_of_peer(addr, peer.resolved_ip, self.policy.allow_loopback_multi)?
        {
            let cap = match coarse {
                CoarsePrefix::V6Slash32(_) => self.policy.max_outbound_per_v6_32,
                _ => self.policy.max_outbound_per_v4_16,
            };
            let same_coarse = self
                .outbound
                .iter()
                .filter(|(a, p)| {
                    coarse_prefix_of_peer(a, p.resolved_ip, self.policy.allow_loopback_multi)
                        .ok()
                        .flatten()
                        .as_ref()
                        == Some(&coarse)
                })
                .count();
            if same_coarse >= cap {
                return Err(format!(
                    "eclipse protection: outbound coarse-prefix cap ({cap}) exceeded"
                ));
            }
        }
        self.outbound.insert(addr.to_string(), peer);
        Ok(())
    }

    /// Deterministically select up to `limit` diverse verified peers for Peer Exchange (PEX)
    /// using `entropy_seed` so gossip never dumps the table in a predictable order.
    pub fn sample_pex_subset(&self, limit: usize, entropy_seed: u64) -> Vec<MeshPeer> {
        let mut all: Vec<MeshPeer> = self.tried.values().cloned().collect();
        // Deterministic Fisher-Yates shuffle keyed by entropy_seed (zero bias / zero external RNG).
        let mut s = entropy_seed ^ 0x9E37_79B9_7F4A_7C15;
        for i in (1..all.len()).rev() {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let j = (s as usize) % (i + 1);
            all.swap(i, j);
        }
        let mut chosen = Vec::with_capacity(limit.min(all.len()));
        let mut seen_coarse = BTreeSet::new();
        for p in all {
            if chosen.len() >= limit {
                break;
            }
            if let Ok(Some(c)) =
                coarse_prefix_of_peer(&p.addr, p.resolved_ip, self.policy.allow_loopback_multi)
                && !seen_coarse.insert(c)
            {
                continue;
            }
            chosen.push(p);
        }
        chosen
    }

    /// Remove ONLY a single stale unverified address from `new_table` without touching `tried`,
    /// `outbound`, `inbound`, or other honest peers in the same `/24` or `/48` subnet (H-32).
    pub fn remove_unverified_addr(&mut self, addr: &str) {
        self.new_table.remove(addr);
    }

    /// HIGH-2: Disconnect a dead or evicted peer from active `outbound` slots without penalizing
    /// subnet neighbors, freeing the outbound slot immediately.
    pub fn disconnect_outbound(&mut self, addr: &str) -> bool {
        self.outbound.remove(addr).is_some()
    }

    /// HIGH-2 / H-04: Evict a persistently unreachable non-anchor peer from `outbound`, `inbound`,
    /// `new_table`, `tried`, and Kademlia `k_buckets` (via `remove_from_tried`) so dead addresses
    /// can NEVER wedge outbound slots or leak ghost entries in `k_buckets`! Anchors are preserved.
    pub fn remove_unreachable(&mut self, addr: &str) {
        self.outbound.remove(addr);
        self.inbound.remove(addr);
        self.new_table.remove(addr);
        if !self.is_tried_anchor(addr) {
            self.remove_from_tried(addr);
        }
    }

    /// Remove a banned peer AND any non-anchor entries sharing its exact resolved IP (without
    /// collateral `/24` or `/48` subnet eviction on a single strike, `M-03`).
    pub fn evict_banned(&mut self, addr: &str) {
        self.evict_banned_inner(addr, None, false);
    }

    /// M-03: Remove a banned peer (and exact-IP aliases), purging same-`/24` (IPv4) / `/48` (IPv6)
    /// non-anchor neighbors ONLY when `bans` has reached `SUBNET_BAN_STRIKE_THRESHOLD` (4 strikes)
    /// for that subnet!
    pub fn evict_banned_with_manager(
        &mut self,
        addr: &str,
        bans: &PeerBanManager,
        now_secs: u64,
    ) {
        self.evict_banned_with_manager_and_ip(addr, None, bans, now_secs);
    }

    /// L-11: Variant of [`Self::evict_banned_with_manager`] accepting `effective_ip` (the live
    /// `connected_ip` observed at ban time) so DNS peers that drifted to a different IP still
    /// trigger exact-IP alias and subnet eviction!
    pub fn evict_banned_with_manager_and_ip(
        &mut self,
        addr: &str,
        effective_ip: Option<IpAddr>,
        bans: &PeerBanManager,
        now_secs: u64,
    ) {
        let target_ip = effective_ip
            .map(canonicalize_ip)
            .or_else(|| {
                self.new_table
                    .get(addr)
                    .or_else(|| self.tried.get(addr))
                    .or_else(|| self.inbound.get(addr))
                    .or_else(|| self.outbound.get(addr))
                    .and_then(|p| p.resolved_ip)
            })
            .or_else(|| cached_or_literal_peer_ip(addr));
        let subnet_banned = bans.is_subnet_banned_with_ip(addr, target_ip, now_secs);
        self.evict_banned_inner(addr, target_ip, subnet_banned);
    }

    fn evict_banned_inner(&mut self, addr: &str, effective_ip: Option<IpAddr>, purge_subnet: bool) {
        let target_ip = effective_ip
            .map(canonicalize_ip)
            .or_else(|| {
                self.new_table
                    .get(addr)
                    .or_else(|| self.tried.get(addr))
                    .or_else(|| self.inbound.get(addr))
                    .or_else(|| self.outbound.get(addr))
                    .and_then(|p| p.resolved_ip)
            })
            .or_else(|| cached_or_literal_peer_ip(addr));
        let target_fine = if purge_subnet {
            fine_prefix_of_peer(addr, target_ip, self.policy.allow_loopback_multi)
                .ok()
                .flatten()
        } else {
            None
        };
        let matches = |candidate: &str, cand_ip: Option<IpAddr>| -> bool {
            if candidate == addr {
                return true;
            }
            let eff_cand_ip = cand_ip.or_else(|| cached_or_literal_peer_ip(candidate));
            if let Some(tip) = target_ip
                && eff_cand_ip == Some(tip)
            {
                return true;
            }
            if purge_subnet
                && let Some(ref tf) = target_fine
                && fine_prefix_of_peer(candidate, eff_cand_ip, self.policy.allow_loopback_multi)
                    .ok()
                    .flatten()
                    .as_ref()
                    == Some(tf)
            {
                return true;
            }
            false
        };
        let new_drop: Vec<String> = self
            .new_table
            .iter()
            .filter(|(a, p)| matches(a, p.resolved_ip))
            .map(|(a, _)| a.clone())
            .collect();
        for a in new_drop {
            self.new_table.remove(&a);
        }
        let in_drop: Vec<String> = self
            .inbound
            .iter()
            .filter(|(a, p)| matches(a, p.resolved_ip))
            .map(|(a, _)| a.clone())
            .collect();
        for a in in_drop {
            self.inbound.remove(&a);
        }
        // H-06: Always evict the explicitly banned `addr` even if it was pinned as an anchor,
        // while still protecting unrelated honest anchors from collateral subnet eviction.
        self.anchors.remove(addr);
        let out_drop: Vec<String> = self
            .outbound
            .iter()
            .filter(|(a, p)| a.as_str() == addr || (!self.anchors.contains(*a) && matches(a, p.resolved_ip)))
            .map(|(a, _)| a.clone())
            .collect();
        for a in out_drop {
            self.outbound.remove(&a);
        }
        let tried_drop: Vec<String> = self
            .tried
            .iter()
            .filter(|(a, p)| a.as_str() == addr || (!self.anchors.contains(*a) && matches(a, p.resolved_ip)))
            .map(|(a, _)| a.clone())
            .collect();
        for a in tried_drop {
            self.remove_from_tried(&a);
        }
    }

    /// Update the table's loopback multi-peer policy (M-15).
    pub fn set_allow_loopback_multi(&mut self, allow: bool) {
        self.policy.allow_loopback_multi = allow;
    }

    pub fn outbound_peers(&self) -> Vec<&MeshPeer> {
        self.outbound.values().collect()
    }

    pub fn inbound_count(&self) -> usize {
        self.inbound.len()
    }

    pub fn outbound_count(&self) -> usize {
        self.outbound.len()
    }

    pub fn tried_count(&self) -> usize {
        self.tried.len()
    }

    pub fn new_count(&self) -> usize {
        self.new_table.len()
    }

    pub fn anchor_count(&self) -> usize {
        self.anchors.len()
    }

    pub fn contains_outbound(&self, addr: &str) -> bool {
        self.outbound.contains_key(addr)
    }

    pub fn contains_tried(&self, addr: &str) -> bool {
        self.tried.contains_key(addr)
    }

    fn insert_into_tried_unchecked(&mut self, peer: MeshPeer) {
        let bucket_idx = kademlia_bucket_index(&self.self_id, &peer.node_id);
        self.k_buckets
            .entry(bucket_idx)
            .or_default()
            .insert(peer.addr.clone());
        self.tried.insert(peer.addr.clone(), peer);
    }

    fn remove_from_tried(&mut self, addr: &str) {
        if let Some(old) = self.tried.remove(addr) {
            let bucket_idx = kademlia_bucket_index(&self.self_id, &old.node_id);
            if let Some(b) = self.k_buckets.get_mut(&bucket_idx) {
                b.remove(addr);
                if b.is_empty() {
                    self.k_buckets.remove(&bucket_idx);
                }
            }
        }
    }
}

// ============================================================================
// Authenticated Gossip Envelopes & Priority Fraud Lane
// ============================================================================

/// Gossip topic with strict priority ordering (`FraudProof` always preempts normal traffic).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum GossipTopic {
    /// Highest priority: 1-of-N equivocation & invalid-state fraud proofs.
    FraudProof = 0,
    /// BFT consensus votes and quorum certificates.
    ConsensusVote = 1,
    /// Block proposals and finalized headers.
    BlockProposal = 2,
    /// Signed user transactions.
    TxBroadcast = 3,
    /// Peer Exchange (PEX) announcements.
    PeerExchange = 4,
}

/// Authenticated gossip envelope transmitted across the Vernam P2P mesh.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthenticatedGossipEnvelope {
    pub topic: GossipTopic,
    pub msg_id: Digest32,
    pub sender_id: NodeId,
    pub validator_id: Option<ValidatorId>,
    pub timestamp_secs: u64,
    pub payload: Vec<u8>,
    pub sender_sig: Option<ValidatorVoteSig>,
}

impl AuthenticatedGossipEnvelope {
    /// Compute canonical message ID binding topic, sender, timestamp, and payload.
    pub fn compute_msg_id(
        topic: GossipTopic,
        sender_id: &NodeId,
        timestamp_secs: u64,
        payload: &[u8],
    ) -> Digest32 {
        domain_digest_256(
            b"VRNM_GOSSIP_MSG_V1",
            &[&[topic as u8], sender_id, &timestamp_secs.to_le_bytes(), payload],
        )
    }

    /// Construct a new envelope (with optional validator consensus signature).
    pub fn new(
        topic: GossipTopic,
        sender_id: NodeId,
        validator_id: Option<ValidatorId>,
        timestamp_secs: u64,
        payload: Vec<u8>,
        sender_sig: Option<ValidatorVoteSig>,
    ) -> Self {
        let msg_id = Self::compute_msg_id(topic, &sender_id, timestamp_secs, &payload);
        Self {
            topic,
            msg_id,
            sender_id,
            validator_id,
            timestamp_secs,
            payload,
            sender_sig,
        }
    }

    /// Verify msg_id integrity, timestamp freshness (`<= max_skew_secs`), and fail-closed
    /// validator consensus signature (H-27, M-22).
    pub fn verify_with_freshness(
        &self,
        verifier: Option<&dyn ConsensusAuthVerifier>,
        now_secs: u64,
        max_skew_secs: u64,
    ) -> bool {
        if now_secs.abs_diff(self.timestamp_secs) > max_skew_secs {
            return false;
        }
        self.verify(verifier)
    }

    /// Verify msg_id integrity and fail-closed validator consensus signature (H-27).
    pub fn verify(&self, verifier: Option<&dyn ConsensusAuthVerifier>) -> bool {
        let expected = Self::compute_msg_id(
            self.topic,
            &self.sender_id,
            self.timestamp_secs,
            &self.payload,
        );
        if !ct_eq_32(&self.msg_id, &expected) {
            return false;
        }
        let requires_validator_sig = matches!(
            self.topic,
            GossipTopic::ConsensusVote | GossipTopic::BlockProposal
        ) || self.validator_id.is_some();
        if requires_validator_sig {
            let (Some(vid), Some(sig), Some(v)) = (self.validator_id, &self.sender_sig, verifier)
            else {
                return false;
            };
            return v.verify_validator_vote(vid, &self.msg_id, sig);
        }
        if self.sender_sig.is_some() {
            return false;
        }
        true
    }
}

/// Bounded FIFO deduplicator preventing gossip storms with O(1) lookup.
#[derive(Debug, Clone)]
pub struct GossipDeduplicator {
    cap: usize,
    set: BTreeSet<Digest32>,
    order: VecDeque<Digest32>,
}

impl GossipDeduplicator {
    pub fn new(cap: usize) -> Self {
        Self {
            cap: cap.max(1),
            set: BTreeSet::new(),
            order: VecDeque::with_capacity(cap.max(1)),
        }
    }

    /// Returns `true` if `msg_id` is brand new (and records it), `false` if already seen.
    pub fn mark_if_new(&mut self, msg_id: Digest32) -> bool {
        if !self.set.insert(msg_id) {
            return false;
        }
        if self.order.len() >= self.cap
            && let Some(oldest) = self.order.pop_front()
        {
            self.set.remove(&oldest);
        }
        self.order.push_back(msg_id);
        true
    }
}

// ============================================================================
// Adversarial & Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry};

    fn make_peer(id_num: u64, addr: &str) -> MeshPeer {
        MeshPeer {
            node_id: derive_node_id(addr.as_bytes(), id_num),
            addr: addr.to_string(),
            resolved_ip: cached_or_literal_peer_ip(addr),
            validator_id: None,
            verified_height: 0,
            verified_tip_hash: [0u8; 32],
            last_seen_secs: 1_700_000_000,
            dialback_verified: false,
            is_anchor: false,
        }
    }

    #[test]
    fn test_16x_slash24_subnet_eclipse_attack_blocked() {
        let self_id = derive_node_id(b"honest-node", 0);
        let mut table = AntiEclipsePeerTable::new(self_id, SubnetDiversityPolicy::default());
        let bans = PeerBanManager::default();
        let now = 1_700_000_000u64;

        // Honest node pins 2 diverse anchors and connects 4 diverse honest outbound peers.
        table.pin_anchor(make_peer(1, "198.51.100.10:8080"));
        table.pin_anchor(make_peer(2, "203.0.113.10:8080"));
        for i in 0..4u64 {
            let addr = format!("10.{}.1.10:8080", i + 1);
            let p = make_peer(10 + i, &addr);
            table.promote_verified_dialback(p, &bans, now).unwrap();
            table.connect_outbound(&addr).unwrap();
        }
        assert_eq!(table.outbound_count(), 6);

        // Attacker floods 16 `/24` subnets x 4 peers = 64 peers inside the same `/16` (`45.77.x.y`)
        // AND tries to eclipse both NewTable, TriedTable, Inbound, and Outbound!
        let mut outbound_accepted_from_attacker_16 = 0usize;
        let mut tried_accepted_from_attacker_16 = 0usize;
        for s in 0..16u8 {
            for host in 1..=4u8 {
                let addr = format!("45.77.{s}.{host}:8080");
                let p = make_peer(1000 + (s as u64) * 10 + host as u64, &addr);
                let _ = table.insert_unverified(p.clone(), &bans, now);
                if table.promote_verified_dialback(p.clone(), &bans, now).is_ok() {
                    tried_accepted_from_attacker_16 += 1;
                    if table.connect_outbound(&addr).is_ok() {
                        outbound_accepted_from_attacker_16 += 1;
                    }
                }
                let _ = table.admit_inbound(p, &bans, now);
            }
        }

        // Strict `/16` cap: at most 1 outbound and 2 tried from attacker's entire `/16`!
        assert!(
            outbound_accepted_from_attacker_16 <= 1,
            "attacker /16 must get <= 1 outbound slot, got {outbound_accepted_from_attacker_16}"
        );
        assert!(
            tried_accepted_from_attacker_16 <= 2,
            "attacker /16 must get <= 2 tried slots, got {tried_accepted_from_attacker_16}"
        );
        // All 6 original honest outbound/anchor peers MUST remain untouched!
        assert!(table.contains_outbound("198.51.100.10:8080"));
        assert!(table.contains_outbound("203.0.113.10:8080"));
        for i in 0..4u64 {
            assert!(table.contains_outbound(&format!("10.{}.1.10:8080", i + 1)));
        }
    }

    #[test]
    fn test_peer_ban_manager_and_handshake_verification() {
        let mut bans = PeerBanManager::default();
        let now = 1_700_000_000u64;
        assert!(!bans.is_banned("45.77.1.1:8080", now));
        assert!(!bans.record_offense("45.77.1.1:8080", BanReason::AuthFailure, now));
        assert_eq!(bans.score_of("45.77.1.1:8080"), 25);
        assert!(bans.record_offense("45.77.1.1:8080", BanReason::InvalidBlockHeader, now));
        assert!(bans.is_banned("45.77.1.1:8080", now + 10));
        assert!(!bans.is_banned("45.77.1.1:8080", now + DEFAULT_BAN_DURATION_SECS + 1));

        // Verify challenge-response handshake with real validator OTS signature.
        let sk = HashOtsValidatorKey::from_seed(7, [0x42; 32]);
        let mut reg = ValidatorAuthRegistry::new();
        reg.register_public_key(sk.public_key());

        let challenge = HandshakeChallenge {
            challenger_id: derive_node_id(b"challenger", 1),
            nonce: [0xAB; 32],
            timestamp_secs: now,
        };
        let responder_id = derive_node_id(b"responder", 7);
        let msg = challenge.canonical_bytes(&responder_id, "198.51.100.7:8080");
        let sig = sk.sign_message(&msg);
        let resp = HandshakeResponse::build(
            &challenge,
            responder_id,
            "198.51.100.7:8080".to_string(),
            Some(7),
            Some(sig),
        );
        assert!(resp.verify(&challenge, Some(&reg)).is_ok());

        // Tampered advertise_addr fails verification!
        let mut forged = resp.clone();
        forged.advertise_addr = "198.51.100.99:8080".to_string();
        assert!(forged.verify(&challenge, Some(&reg)).is_err());

        // H-27: Handshake claiming validator_id without signature or without verifier MUST fail closed!
        let mut unsigned_val = resp.clone();
        unsigned_val.vote_sig = None;
        assert!(unsigned_val.verify(&challenge, Some(&reg)).is_err());
        assert!(resp.verify(&challenge, None).is_err());

        // H-27: ConsensusVote/BlockProposal gossip without signature or verifier MUST fail closed!
        let unsigned_vote = AuthenticatedGossipEnvelope::new(
            GossipTopic::ConsensusVote,
            responder_id,
            Some(7),
            now,
            b"vote".to_vec(),
            None,
        );
        assert!(!unsigned_vote.verify(Some(&reg)));
        assert!(!unsigned_vote.verify(None));
        let unattributed_block = AuthenticatedGossipEnvelope::new(
            GossipTopic::BlockProposal,
            responder_id,
            None,
            now,
            b"blk".to_vec(),
            None,
        );
        assert!(!unattributed_block.verify(Some(&reg)));

        // M-14: IP-normalized ban persists across source ports and >=4 subnet bans block the /24!
        assert!(
            bans.is_banned("45.77.1.1:54321", now + 10),
            "port rotation must not evade IP ban"
        );
        for host in 2..=4u8 {
            bans.record_offense(
                &format!("45.77.1.{host}:8080"),
                BanReason::InvalidBlockHeader,
                now,
            );
        }
        assert!(
            bans.is_banned("45.77.1.200:8080", now + 10),
            "subnet with >= 4 banned hosts must be auto-blocked"
        );
        // M-22: Subnet strikes MUST expire cleanly after ban_duration_secs!
        assert!(
            !bans.is_banned("45.77.1.200:8080", now + DEFAULT_BAN_DURATION_SECS + 1),
            "M-22: expired subnet strikes must not permanently block /24"
        );

        // M-22: Handshake & gossip freshness MUST reject stale timestamps!
        assert!(resp
            .verify_with_freshness(&challenge, Some(&reg), now + MAX_HANDSHAKE_AGE_SECS + 5, MAX_HANDSHAKE_AGE_SECS)
            .is_err());
        let valid_vote_msg = AuthenticatedGossipEnvelope::compute_msg_id(
            GossipTopic::TxBroadcast,
            &responder_id,
            now,
            b"tx",
        );
        let fresh_env = AuthenticatedGossipEnvelope {
            topic: GossipTopic::TxBroadcast,
            msg_id: valid_vote_msg,
            sender_id: responder_id,
            validator_id: None,
            timestamp_secs: now,
            payload: b"tx".to_vec(),
            sender_sig: None,
        };
        assert!(fresh_env.verify_with_freshness(None, now + 10, MAX_GOSSIP_SKEW_SECS));
        assert!(!fresh_env.verify_with_freshness(None, now + MAX_GOSSIP_SKEW_SECS + 10, MAX_GOSSIP_SKEW_SECS));

        // M-22: Rotating node_id for an already-tried addr MUST clean up old k_bucket!
        let self_id = derive_node_id(b"self-node", 0);
        let mut tbl = AntiEclipsePeerTable::new(self_id, SubnetDiversityPolicy::default());
        let mut p1 = make_peer(100, "203.0.113.55:8080");
        p1.node_id = [0x01u8; 32];
        let old_b = kademlia_bucket_index(&self_id, &p1.node_id);
        tbl.promote_verified_dialback(p1.clone(), &bans, now).unwrap();
        assert!(tbl.k_buckets.get(&old_b).is_some_and(|b| b.contains("203.0.113.55:8080")));
        let mut p1_rot = p1;
        p1_rot.node_id = [0xFEu8; 32];
        let new_b = kademlia_bucket_index(&self_id, &p1_rot.node_id);
        assert_ne!(old_b, new_b);
        tbl.promote_verified_dialback(p1_rot, &bans, now + 5).unwrap();
        assert!(
            !tbl.k_buckets.get(&old_b).is_some_and(|b| b.contains("203.0.113.55:8080")),
            "M-22: stale addr must be evicted from old k_bucket on node_id rotation"
        );
        assert!(tbl.k_buckets.get(&new_b).is_some_and(|b| b.contains("203.0.113.55:8080")));

        // L-19: IPv6 /48 cap in insert_unverified uses max_inbound_per_v6_48 (not v4 /24 cap)!
        let mut pol = SubnetDiversityPolicy::default();
        pol.max_inbound_per_v4_24 = 5;
        pol.max_inbound_per_v6_48 = 1;
        let mut v6_tbl = AntiEclipsePeerTable::new(self_id, pol);
        assert!(v6_tbl
            .insert_unverified(make_peer(201, "[2001:db8:abcd::1]:8080"), &bans, now)
            .is_ok());
        assert!(
            v6_tbl
                .insert_unverified(make_peer(202, "[2001:db8:abcd::2]:8080"), &bans, now)
                .is_err(),
            "L-19: insert_unverified must enforce max_inbound_per_v6_48 on IPv6 /48 peers"
        );

        // M-22: Non-validator peer handshake MUST succeed under verify_authenticated_peer with OTS key.
        let peer_kp =
            crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(42, [0x42u8; 32], 3);
        let peer_pk = peer_kp.public_key();
        let peer_node_id = derive_node_id(&peer_pk.merkle_root, peer_pk.validator_id);
        let ch = HandshakeChallenge {
            challenger_id: self_id,
            nonce: [0x5Au8; 32],
            timestamp_secs: now,
        };
        let hs_msg = ch.canonical_bytes(&peer_node_id, "203.0.113.99:9000");
        let hs_sig = peer_kp.sign_message(&hs_msg);
        let hs_resp = HandshakeResponse::build(
            &ch,
            peer_node_id,
            "203.0.113.99:9000".to_string(),
            None,
            Some(hs_sig),
        );
        assert!(
            hs_resp
                .verify_authenticated_peer(&ch, None, Some(&peer_pk), now + 5, 60)
                .is_ok(),
            "M-22: valid non-validator OTS handshake must pass verify_authenticated_peer"
        );
        // Legacy unauthenticated `verify()` still rejects orphan vote_sig without validator_id.
        assert!(hs_resp.verify(&ch, None).is_err());
    }

    #[test]
    fn test_m15_default_disallows_loopback_multi_and_evict_banned_purges_subnet() {
        let def_pol = SubnetDiversityPolicy::default();
        assert!(
            !def_pol.allow_loopback_multi,
            "M-15: production SubnetDiversityPolicy::default must disallow loopback multi-peer"
        );
        let def_bans = PeerBanManager::default();
        assert!(
            !def_bans.allow_loopback_multi,
            "M-15: production PeerBanManager::default must disallow loopback multi-peer"
        );

        let now = 1_700_000_000u64;
        let self_id = derive_node_id(b"m15-self", 0);
        let mut pol = SubnetDiversityPolicy::default();
        pol.max_inbound_per_v4_24 = 4;
        pol.max_outbound_per_v4_16 = 4;
        let mut tbl = AntiEclipsePeerTable::new(self_id, pol);
        let mut bans = PeerBanManager::default();

        // Add two peers in the same /24 subnet + one peer in another /24.
        let p_a = make_peer(1, "198.51.100.10:8080");
        let p_b = make_peer(2, "198.51.100.11:8080");
        let p_c = make_peer(3, "203.0.113.20:8080");
        tbl.promote_verified_dialback(p_a, &bans, now).unwrap();
        tbl.promote_verified_dialback(p_b, &bans, now).unwrap();
        tbl.promote_verified_dialback(p_c, &bans, now).unwrap();

        // M-03: A single peer ban (1 strike < SUBNET_BAN_STRIKE_THRESHOLD = 4) MUST evict ONLY
        // banned peer A (and exact-IP aliases), keeping innocent datacenter /24 neighbor B alive!
        bans.record_offense("198.51.100.10:8080", BanReason::Equivocation, now);
        assert!(bans.is_banned("198.51.100.10:8080", now));
        tbl.evict_banned_with_manager("198.51.100.10:8080", &bans, now);
        assert!(
            !tbl.tried.contains_key("198.51.100.10:8080"),
            "banned peer must be evicted"
        );
        assert!(
            tbl.tried.contains_key("198.51.100.11:8080"),
            "M-03: single-strike ban must NOT collaterally evict innocent /24 neighbor"
        );
        assert!(
            tbl.tried.contains_key("203.0.113.20:8080"),
            "unrelated /24 peer must remain"
        );

        // Once the /24 subnet accumulates SUBNET_BAN_STRIKE_THRESHOLD (4) strikes, subnet-wide
        // eviction MUST purge same-subnet non-anchor peer B while keeping unrelated peer C!
        for host_octet in [12u8, 13, 14] {
            bans.record_offense(
                &format!("198.51.100.{host_octet}:8080"),
                BanReason::Equivocation,
                now,
            );
        }
        tbl.evict_banned_with_manager("198.51.100.14:8080", &bans, now);
        assert!(
            !tbl.tried.contains_key("198.51.100.11:8080"),
            "M-03: /24 subnet eviction must trigger once SUBNET_BAN_STRIKE_THRESHOLD is reached"
        );
        assert!(
            tbl.tried.contains_key("203.0.113.20:8080"),
            "unrelated /24 peer must remain"
        );

        // M-04: insert_unverified and admit_inbound must preserve stored resolved_ip even after
        // peer_ip_cache expires/clears so IP-keyed bans and subnet caps are never bypassed!
        let m04_host = "m04-sticky.example:8080";
        let m04_ip: IpAddr = "198.51.101.42".parse().unwrap();
        cache_resolved_peer_ip(m04_host, m04_ip);
        let p_in = make_peer(40, m04_host);
        assert_eq!(p_in.resolved_ip, Some(m04_ip));
        tbl.insert_unverified(p_in.clone(), &bans, now).unwrap();
        tbl.admit_inbound(p_in, &bans, now).unwrap();
        peer_ip_cache().lock().unwrap().clear();
        // Re-insert / re-admit with resolved_ip == None after cache expiry.
        let mut p_refresh = make_peer(40, m04_host);
        assert_eq!(p_refresh.resolved_ip, None);
        tbl.insert_unverified(p_refresh.clone(), &bans, now).unwrap();
        tbl.admit_inbound(p_refresh.clone(), &bans, now).unwrap();
        assert_eq!(
            tbl.new_table.get(m04_host).and_then(|p| p.resolved_ip),
            Some(m04_ip),
            "M-04: insert_unverified must preserve stored resolved_ip after cache expiry"
        );
        assert_eq!(
            tbl.inbound.get(m04_host).and_then(|p| p.resolved_ip),
            Some(m04_ip),
            "M-04: admit_inbound must preserve stored resolved_ip after cache expiry"
        );
        // Ban by IP: re-admit with None resolved_ip must STILL be rejected using preserved IP!
        bans.record_offense("198.51.101.42:9999", BanReason::Equivocation, now);
        p_refresh.resolved_ip = None;
        assert!(
            tbl.admit_inbound(p_refresh, &bans, now).is_err(),
            "M-04: preserved resolved_ip must keep IP-banned hostname rejected after cache expiry"
        );
    }

    #[test]
    fn test_h29_stored_resolved_ip_survives_peer_ip_cache_eviction_and_h32_targeted_removal() {
        let self_id = derive_node_id(b"h29-node", 0);
        let mut tbl = AntiEclipsePeerTable::new(self_id, SubnetDiversityPolicy::default());
        let bans = PeerBanManager::default();
        let now = 1_700_000_000u64;
        let shared_ip: IpAddr = "45.77.1.10".parse().unwrap();

        // Admit 2 DNS peers backed by the same /24 IP into new_table (cap = 2 per /24).
        for i in 0..2u64 {
            let host = format!("h{i}.h29-test.example:8080");
            cache_resolved_peer_ip(&host, shared_ip);
            let p = make_peer(i + 1, &host);
            assert_eq!(p.resolved_ip, Some(shared_ip));
            tbl.insert_unverified(p, &bans, now).unwrap();
        }
        // Evict peer_ip_cache completely!
        peer_ip_cache().lock().unwrap().clear();

        // A 3rd DNS alias resolving to the same /24 MUST STILL be blocked even though the earlier
        // hostnames are no longer in peer_ip_cache (H-29)!
        let host3 = "h2.h29-test.example:8080";
        let mut p3 = make_peer(3, host3);
        p3.resolved_ip = Some(shared_ip);
        assert!(
            tbl.insert_unverified(p3, &bans, now).is_err(),
            "H-29: /24 diversity cap must hold after peer_ip_cache eviction"
        );

        // H-32: Removing a single unverified peer via remove_unverified_addr MUST NOT evict an
        // honest verified peer in the same /24 from tried or outbound!
        let honest_addr = "198.51.100.50:8080";
        let bogus_addr = "198.51.100.99:8080";
        tbl.promote_verified_dialback(make_peer(50, honest_addr), &bans, now)
            .unwrap();
        tbl.connect_outbound(honest_addr).unwrap();
        tbl.insert_unverified(make_peer(99, bogus_addr), &bans, now)
            .unwrap();
        tbl.remove_unverified_addr(bogus_addr);
        assert!(!tbl.new_table.contains_key(bogus_addr));
        assert!(
            tbl.tried.contains_key(honest_addr) && tbl.outbound.contains_key(honest_addr),
            "H-32: remove_unverified_addr must never purge honest peers in the same /24"
        );
    }

    #[test]
    fn test_r9_high12_unauthenticated_handshake_response_rejected() {
        let ch = HandshakeChallenge {
            challenger_id: derive_node_id(b"node", 1),
            nonce: [0x5A; 32],
            timestamp_secs: 1_700_000_000,
        };
        let unauth = HandshakeResponse::build(
            &ch,
            derive_node_id(b"node", 2),
            "203.0.113.9:8080".to_string(),
            None,
            None,
        );
        assert!(
            unauth.verify(&ch, None).is_err(),
            "HIGH-12: HandshakeResponse::verify must reject validator_id=None unauthenticated responses"
        );
        assert!(
            unauth
                .verify_with_freshness(&ch, None, 1_700_000_005, 60)
                .is_err(),
            "HIGH-12: verify_with_freshness must reject validator_id=None unauthenticated responses"
        );
    }

    #[test]
    fn test_r10_l2_l3_malformed_prefix_rejected_and_long_ban_key_roundtrips() {
        // L-2: Malformed/portless addresses must return Err (never Ok(None) loopback exemption).
        assert!(coarse_prefix_of_peer("not-a-valid-host-no-port", None, true).is_err());
        assert!(fine_prefix_of_peer("not-a-valid-host-no-port", None, true).is_err());
        assert_eq!(
            coarse_prefix_of_peer("127.0.0.1:8080", None, true).unwrap(),
            None
        );

        // L-3: Long >256-byte peer keys in PeerBanManager must cap/hash and round-trip cleanly.
        let mut bans = PeerBanManager::new(100, 3600, true);
        let long_host = format!("{}.example.com:65535", "a".repeat(250));
        assert!(long_host.len() > 256);
        assert!(bans.record_offense(&long_host, BanReason::Equivocation, 1_000));
        assert!(bans.is_banned(&long_host, 1_001));
        let bytes = bans.to_bytes();
        let mut reloaded = PeerBanManager::new(100, 3600, true);
        reloaded
            .load_from_bytes(&bytes)
            .expect("L-3: serialized long ban key must reload cleanly");
        assert!(reloaded.is_banned(&long_host, 1_001));
    }

    #[test]
    fn test_r12_p2p_mesh_l02_anchor_preservation_and_h09_multi_ip_resolution() {
        let self_id = derive_node_id(b"self", 0);
        let mut table = AntiEclipsePeerTable::new(self_id, SubnetDiversityPolicy::default())
            .with_limits(4, 4, 2, 16);
        let bans = PeerBanManager::new(100, 3600, false);

        // L-02: Pin an anchor peer, disconnect it transiently from `outbound`, re-promote it with
        // `is_anchor: false`, then fill `tried` to capacity -> anchor MUST NOT lose `is_anchor`
        // and MUST NOT be evicted!
        let anchor_addr = "198.51.100.10:8080".to_string();
        let anchor_peer = MeshPeer {
            node_id: derive_node_id(b"anchor", 1),
            addr: anchor_addr.clone(),
            resolved_ip: Some("198.51.100.10".parse().unwrap()),
            validator_id: Some(1),
            verified_height: 1,
            verified_tip_hash: [1u8; 32],
            last_seen_secs: 100,
            dialback_verified: true,
            is_anchor: true,
        };
        table.pin_anchor(anchor_peer.clone());
        table.outbound.remove(&anchor_addr);
        let mut repromote = anchor_peer;
        repromote.is_anchor = false;
        table.promote_verified_dialback(repromote, &bans, 101).unwrap();
        assert!(
            table.tried.get(&anchor_addr).unwrap().is_anchor,
            "L-02: re-promoting a pinned anchor with is_anchor=false must preserve is_anchor=true"
        );

        // Add peer #2 (filling max_tried=2) and peer #3 (forcing eviction of non-anchor peer #2, NOT anchor!).
        let p2 = MeshPeer {
            node_id: derive_node_id(b"peer", 2),
            addr: "203.0.113.20:8080".to_string(),
            resolved_ip: Some("203.0.113.20".parse().unwrap()),
            validator_id: Some(2),
            verified_height: 1,
            verified_tip_hash: [2u8; 32],
            last_seen_secs: 200,
            dialback_verified: true,
            is_anchor: false,
        };
        table.promote_verified_dialback(p2, &bans, 200).unwrap();
        let p3 = MeshPeer {
            node_id: derive_node_id(b"peer", 3),
            addr: "192.0.2.30:8080".to_string(),
            resolved_ip: Some("192.0.2.30".parse().unwrap()),
            validator_id: Some(3),
            verified_height: 1,
            verified_tip_hash: [3u8; 32],
            last_seen_secs: 300,
            dialback_verified: true,
            is_anchor: false,
        };
        table.promote_verified_dialback(p3, &bans, 300).unwrap();
        assert!(
            table.tried.contains_key(&anchor_addr),
            "L-02: pinned anchor must never be evicted from tried table"
        );

        // H-09: resolve_peer_ips_all returns canonical IP for literals cleanly.
        let ips = resolve_peer_ips_all("127.0.0.1:8080");
        assert_eq!(ips, vec!["127.0.0.1".parse::<IpAddr>().unwrap()]);
    }

    #[test]
    fn test_r14_m14_l11_l12_h17_p2p_mesh_regressions() {
        // 1. M-14: Expired ban scores MUST reset on new minor offense (+10), and 2 staggered IPs
        //    in the same /24 MUST NEVER accumulate 4 subnet strikes!
        let mut bans = PeerBanManager::new(100, 3_600, false);
        assert!(bans.record_offense("203.0.113.10:8080", BanReason::InvalidBlockHeader, 1_000));
        assert!(bans.is_banned("203.0.113.10:8080", 1_000));
        assert_eq!(bans.subnet_ban_strikes("203.0.113.10:8080"), 1);
        // After expiry (1000 + 3600 = 4600), a single minor offense (+10) must NOT re-ban!
        assert!(
            !bans.record_offense("203.0.113.10:8080", BanReason::MalformedMessage, 5_000),
            "M-14: minor offense after ban expiry must reset stale >=100 score instead of instant re-ban"
        );
        assert!(!bans.is_banned("203.0.113.10:8080", 5_000));
        assert_eq!(
            bans.score_of("203.0.113.10:8080"),
            BanReason::MalformedMessage.penalty()
        );

        // Repeatedly banning only 2 staggered IPs in 203.0.113.0/24 across cycles must stay <= 2 strikes!
        let mut bans2 = PeerBanManager::new(100, 100, false);
        assert!(bans2.record_offense("203.0.113.1:8080", BanReason::InvalidBlockHeader, 1_000));
        assert!(bans2.record_offense("203.0.113.2:8080", BanReason::InvalidBlockHeader, 1_050));
        assert!(bans2.record_offense("203.0.113.1:8080", BanReason::InvalidBlockHeader, 1_110));
        assert!(bans2.record_offense("203.0.113.2:8080", BanReason::InvalidBlockHeader, 1_160));
        assert!(
            bans2.subnet_ban_strikes("203.0.113.99:8080") <= 2,
            "M-14: 2 staggered IPs must never accumulate 4 subnet strikes"
        );
        assert!(!bans2.is_banned("203.0.113.99:8080", 1_160));

        // 2. H-17: insert_unverified_returning_evicted returns the exact evicted key when full!
        let self_id = derive_node_id(b"self", 99);
        let mut table = AntiEclipsePeerTable::new(self_id, SubnetDiversityPolicy::default());
        table.max_new = 2;
        let bans_empty = PeerBanManager::default();
        let make_peer = |ip: &str, id: u64, ts: u64| MeshPeer {
            node_id: derive_node_id(b"peer", id),
            addr: format!("{ip}:8080"),
            resolved_ip: Some(ip.parse().unwrap()),
            validator_id: None,
            verified_height: 0,
            verified_tip_hash: [0u8; 32],
            last_seen_secs: ts,
            dialback_verified: false,
            is_anchor: false,
        };
        let (_, ev1) = table
            .insert_unverified_returning_evicted(make_peer("198.51.100.1", 1, 100), &bans_empty, 100)
            .unwrap();
        assert!(ev1.is_none());
        let (_, ev2) = table
            .insert_unverified_returning_evicted(make_peer("203.0.113.1", 2, 200), &bans_empty, 200)
            .unwrap();
        assert!(ev2.is_none());
        let (_, ev3) = table
            .insert_unverified_returning_evicted(make_peer("192.0.2.1", 3, 300), &bans_empty, 300)
            .unwrap();
        assert_eq!(ev3.as_deref(), Some("198.51.100.1:8080"));
        assert!(!table.contains_addr("198.51.100.1:8080"));

        // 3. L-11: evict_banned_with_manager_and_ip evicts exact-IP aliases using effective_ip!
        let drift_ip: IpAddr = "198.51.100.77".parse().unwrap();
        let mut t_l11 = AntiEclipsePeerTable::new(self_id, SubnetDiversityPolicy::default());
        t_l11
            .insert_unverified(
                MeshPeer {
                    node_id: derive_node_id(b"alias", 1),
                    addr: "alias-peer.example:8080".into(),
                    resolved_ip: Some(drift_ip),
                    validator_id: None,
                    verified_height: 0,
                    verified_tip_hash: [0u8; 32],
                    last_seen_secs: 100,
                    dialback_verified: false,
                    is_anchor: false,
                },
                &bans_empty,
                100,
            )
            .unwrap();
        let mut bans_l11 = PeerBanManager::default();
        bans_l11.record_offense_with_ip(
            "drifted.example:8080",
            Some(drift_ip),
            BanReason::InvalidBlockHeader,
            100,
        );
        t_l11.evict_banned_with_manager_and_ip("drifted.example:8080", Some(drift_ip), &bans_l11, 100);
        assert!(
            !t_l11.contains_addr("alias-peer.example:8080"),
            "L-11: exact-IP alias must be evicted when effective_ip is supplied"
        );

        // 4. L-12: pin_anchor cleans stale k_buckets on node_id change, and
        //    promote_verified_dialback refreshes `self.outbound`!
        let mut t_l12 = AntiEclipsePeerTable::new(self_id, SubnetDiversityPolicy::default());
        let p_old = make_peer("198.51.100.5", 10, 100);
        let old_id = p_old.node_id;
        t_l12.pin_anchor(p_old);
        let mut p_rot = make_peer("198.51.100.5", 20, 200);
        p_rot.verified_height = 42;
        let new_id = p_rot.node_id;
        assert_ne!(old_id, new_id);
        t_l12.pin_anchor(p_rot.clone());
        let old_bucket = kademlia_bucket_index(&self_id, &old_id);
        let new_bucket = kademlia_bucket_index(&self_id, &new_id);
        if old_bucket != new_bucket {
            assert!(
                !t_l12
                    .k_buckets
                    .get(&old_bucket)
                    .is_some_and(|b| b.contains(&"198.51.100.5:8080".to_string())),
                "L-12: pin_anchor must clean stale k_buckets slot on node_id rotation"
            );
        }
        let mut p_upd = p_rot;
        p_upd.verified_height = 99;
        t_l12.promote_verified_dialback(p_upd, &bans_empty, 300).unwrap();
        assert_eq!(
            t_l12.outbound.get("198.51.100.5:8080").unwrap().verified_height,
            99,
            "L-12: promote_verified_dialback must refresh outbound MeshPeer copy"
        );
    }

    #[test]
    fn test_r16_h04_h06_remove_unreachable_cleans_k_buckets_and_ban_evicts_anchor() {
        let self_id = derive_node_id(b"vernam-p2p-node", 42);
        let mut table = AntiEclipsePeerTable::new(self_id, SubnetDiversityPolicy::default());
        let bans = PeerBanManager::default();

        // 1. H-04: Find 9 distinct node_ids hashing into the EXACT same Kademlia XOR bucket 0
        //    (MSB differs from self_id[0]) across distinct /16 subnets!
        let mut bucket0_ids = Vec::new();
        let mut seed = 1u64;
        while bucket0_ids.len() < 9 {
            let nid = derive_node_id(b"vernam-p2p-node", seed);
            if kademlia_bucket_index(&self_id, &nid) == 0 {
                bucket0_ids.push((seed, nid));
            }
            seed += 1;
        }
        // Promote first 8 peers (filling KADEMLIA_BUCKET_K = 8), then remove all 8 via
        // `remove_unreachable`. Previously this leaked 8 ghost entries in `k_buckets[0]`,
        // permanently blocking peer #9!
        for (idx, (_, nid)) in bucket0_ids.iter().take(8).enumerate() {
            let addr = format!("{}.1.1.1:8080", 11 + idx);
            let peer = MeshPeer {
                node_id: *nid,
                addr: addr.clone(),
                resolved_ip: Some(format!("{}.1.1.1", 11 + idx).parse().unwrap()),
                validator_id: None,
                verified_height: 1,
                verified_tip_hash: [0u8; 32],
                last_seen_secs: 100,
                dialback_verified: true,
                is_anchor: false,
            };
            table.promote_verified_dialback(peer, &bans, 100).unwrap();
            table.remove_unreachable(&addr);
        }
        assert!(
            table.k_buckets.get(&0).map_or(0, |b| b.len()) == 0,
            "H-04: remove_unreachable MUST purge dead peers from k_buckets (zero ghost entries!)"
        );
        // 9th honest peer in bucket 0 MUST now promote cleanly!
        let ninth_peer = MeshPeer {
            node_id: bucket0_ids[8].1,
            addr: "50.1.1.1:8080".into(),
            resolved_ip: Some("50.1.1.1".parse().unwrap()),
            validator_id: None,
            verified_height: 1,
            verified_tip_hash: [0u8; 32],
            last_seen_secs: 101,
            dialback_verified: true,
            is_anchor: false,
        };
        table
            .promote_verified_dialback(ninth_peer, &bans, 101)
            .expect("H-04: honest 9th peer in bucket 0 must NOT be blocked by unreachable ghosts");

        // 2. H-06: Explicitly banning an anchor MUST evict it from anchors/outbound/tried/k_buckets,
        //    while preserving a second unrelated anchor!
        let a1 = MeshPeer {
            node_id: derive_node_id(b"vernam-p2p-node", 9001),
            addr: "198.51.100.10:8080".into(),
            resolved_ip: Some("198.51.100.10".parse().unwrap()),
            validator_id: Some(1),
            verified_height: 10,
            verified_tip_hash: [0u8; 32],
            last_seen_secs: 100,
            dialback_verified: true,
            is_anchor: true,
        };
        let a2 = MeshPeer {
            node_id: derive_node_id(b"vernam-p2p-node", 9002),
            addr: "198.51.100.20:8080".into(),
            resolved_ip: Some("198.51.100.20".parse().unwrap()),
            validator_id: Some(2),
            verified_height: 10,
            verified_tip_hash: [0u8; 32],
            last_seen_secs: 100,
            dialback_verified: true,
            is_anchor: true,
        };
        table.pin_anchor(a1);
        table.pin_anchor(a2);
        assert_eq!(table.anchor_count(), 2);
        table.evict_banned("198.51.100.10:8080");
        assert!(!table.is_tried_anchor("198.51.100.10:8080"));
        assert!(!table.contains_outbound("198.51.100.10:8080"));
        assert!(!table.contains_tried("198.51.100.10:8080"));
        assert!(
            table.is_tried_anchor("198.51.100.20:8080"),
            "unrelated honest anchor must remain protected"
        );
    }
}
