//! Vernam (VRNM) Live Testnet HTTP/1.1 Node & Interactive Web Explorer.
//!
//! Zero external crates (`std::net`, `std::sync`, `std::thread`, `std::io`).
//! Zero computational cryptography (no SHA-256, RSA, ECDSA, AES, or zk-SNARKs).
//! Orchestrates the real Vernam engines:
//! - 4-validator 2-phase BFT Express Lane (`crate::bft::BftCluster`)
//! - Sharded IT-MPC Shielded Lane (`crate::privacy_mpc::{ShardedPrivateLedger, BeaverPool}`)
//! - Live BB84 + Decoy-State QKD Channel (`crate::qkd::Bb84Channel`)
//! - 21M-Cap Proof-of-Pad Tokenomics & 80/20 Pad-Burn Engine (`crate::tokenomics::TokenomicsEngine`)
//! - Proof-of-Personhood Web-of-Trust Registry (`crate::bft::WebOfTrustRegistry`)
//!
//! The HTTP server depends on the simulated BB84 channel. Keep its implementation
//! gated like that channel, even when only the shared wire helpers are needed.

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
mod mesh;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
mod mining_history;

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use std::collections::BTreeMap;
use std::collections::{BTreeSet, HashMap, VecDeque};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use std::fmt;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use std::io::{self, Read, Write};
use std::net::IpAddr;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use std::net::{Ipv4Addr, Shutdown, SocketAddr, TcpListener, TcpStream};
use std::path::Path;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use std::path::PathBuf;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use std::sync::{Arc, Mutex};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use std::thread;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use std::time::{SystemTime, UNIX_EPOCH};
use std::time::{Duration, Instant};

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::address::{Network, VernamAddress};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::bft::{BftCluster, BftConfig, BftError, BinaryTx, BlockCertificate, WebOfTrustRegistry};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::entropy_beacon::{BeaconConfig, OtpChannelKey, VernamBeacon};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::explorer_ui::VERNAM_EXPLORER_HTML;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::p2p_node::connect_peer_timeout;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::field::{
    PRIME_P, add_mod, ct_eq_16, mul_mod, random_field_elem, random_nonzero_field_elem, reduce,
    zeroize_slice, zeroize_u128,
};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::keccak::ct_eq_32;
use crate::keccak::sha3_256;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::ots_sig::{
    OtsPublicKey, OtsSignature, SignedTx, SpentLeafRegistry, TxDomain,
    uss_share_enrollment_message, verify_ots_signature,
};
#[cfg(all(test, not(feature = "mainnet")))]
use crate::pop_mining::DEFAULT_CHALLENGE_SLOT_COUNT;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::pop_mining::{
    BeaconPairingSchedule, BeaverTriple, BilateralDeliveryReceipt, EntropyAuditStats,
    MAX_POP_BEAVER_TRIPLES, MAX_POP_PAD_PAGES, PeerReceiptKey, PopAuditPolicy, PopAuditor,
    PopChallenge, PopCommitment, PopError, PopProof, PopReplayRegistry, PopTransportProvenance,
    PopVerificationReceipt, QkdTelemetry, compute_beaver_sha3_root, compute_pages_sha3_root,
    sha3_page_digest, sha3_triple_digest, verify_pop_difficulty,
};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::privacy_mpc::{
    BeaverPool, ConfidentialTransferRequest, DEFAULT_BUCKET_SIZE, DEFAULT_NUM_VALIDATORS,
    DEFAULT_THRESHOLD, ShardedPrivateLedger,
};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::protocol_bridge::{compute_tx_nullifier, signed_tx_slot_index};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::qkd::{Bb84Channel, OsEntropySource, QkdKeyProvider};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::safety_finality::{
    BlockHeader, ConsensusAuthVerifier, DEFAULT_MAX_REORG_DEPTH, Digest32, EquivocationProof,
    FinalityGuard, FraudProof, ValidatorAuthRegistry, ValidatorVoteSig, VotePhase,
};
use crate::safety_finality::{
    HashOtsPublicKey, HashOtsValidatorKey, SubjectiveCheckpoint, domain_digest_256,
};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::storage::{
    CrashSafeChainStore, PersistedAuthCommitment, PersistedChainSnapshot,
    PersistedEquivocationRecord, PersistedExpressAccount, PersistedFinalityCheckpoint,
    PersistedShieldedSlot, PersistedSpentNullifier, PersistedValidatorVault,
    SNAPSHOT_FORMAT_VERSION,
};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::p2p_mesh::{
    BanReason, DEFAULT_BAN_DURATION_SECS, DEFAULT_BAN_THRESHOLD, PeerBanManager,
};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::tokenomics::{
    EpochContribution, FeeLane, NetworkDifficultyController, SlashingOffense, TokenomicsEngine,
    VERN_PER_VRNM, ValidatorStatus, max_cumulative_supply_at_epoch, smooth_epoch_reward,
};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::uss_it::{UssVerifierKeyStore, UssVerifierShare};
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::wire_transport::WireLinkKey;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use crate::wire_transport::live_wave::{
    BinaryWave, HTTP_KEEPALIVE_IDLE_TIMEOUT, MAX_HTTP_KEEPALIVE_REQUESTS, MAX_SESSION_REG_BYTES,
    MAX_WAVE_BODY_BYTES, SessionRegisterPayload, WaveError, WaveLedgerEngine, hex_encode_32,
    verify_wave_macs_parallel,
};

/// Default per-block public LWMA-1 CPU mining reward (`10 VRNM = 1_000_000_000 vern`),
/// always capped against the remaining `smooth_epoch_reward(epoch)` budget and cumulative cap.
pub const PUBLIC_MINING_BLOCK_REWARD_VERN: u64 = 1_000_000_000;

/// Minimum LWMA-1 SHA3-256 public mining difficulty on local non-hardened devnet.
pub const PUBLIC_MINING_MIN_DIFF_DEVNET: u64 = 16;

/// Minimum LWMA-1 SHA3-256 public mining difficulty on hardened public nodes.
pub const PUBLIC_MINING_MIN_DIFF_HARDENED: u64 = 256;

/// Sliding window size (in recent accepted public mining blocks) for ASI anti-cartel accounting.
pub const PUBLIC_MINING_ANTI_CARTEL_WINDOW: usize = 16;

/// Maximum blocks a single payout address may hold inside the recent 16-block window (<= 50%).
pub const PUBLIC_MINING_ANTI_CARTEL_MAX_WINS: usize = 8;

/// Minimum per-address cooldown in seconds between consecutive `POST /mine/submit` wins in hardened mode.
pub const PUBLIC_MINING_ANTI_CARTEL_COOLDOWN_SECS: u64 = 2;

/// Compute the canonical domain-separated public mining challenge:
/// `SHA3-256("VRNM-PUB-MINE-CHAL-V1" || chain_id_le || height_le || prev_work_hash)`.
pub fn compute_public_mining_challenge(
    chain_id: u64,
    height: u64,
    prev_work_hash: &[u8; 32],
) -> [u8; 32] {
    let mut preimage = Vec::with_capacity(21 + 8 + 8 + 32);
    preimage.extend_from_slice(b"VRNM-PUB-MINE-CHAL-V1");
    preimage.extend_from_slice(&chain_id.to_le_bytes());
    preimage.extend_from_slice(&height.to_le_bytes());
    preimage.extend_from_slice(prev_work_hash);
    sha3_256(&preimage)
}

/// Compute the canonical domain-separated SHA3-256 PoW digest for permissionless public mining:
/// `SHA3-256("VRNM-PUB-MINE-POW-V2" || challenge(32B) || payout_len_le(4B) || payout_address.as_bytes() || solve_timestamp_secs_le(8B) || nonce_le(8B))`.
///
/// CRIT-01: Cryptographically binds `solve_timestamp_secs` into the PoW digest so a gossiped
/// mined block's timestamp is immutable and cannot be altered between peers to diverge LWMA-1.
pub fn compute_public_mining_pow_digest(
    challenge: &[u8; 32],
    payout_address: &str,
    solve_timestamp_secs: u64,
    nonce: u64,
) -> [u8; 32] {
    let mut preimage = Vec::with_capacity(20 + 32 + 4 + payout_address.len() + 8 + 8);
    preimage.extend_from_slice(b"VRNM-PUB-MINE-POW-V2");
    preimage.extend_from_slice(challenge);
    preimage.extend_from_slice(&(payout_address.len() as u32).to_le_bytes());
    preimage.extend_from_slice(payout_address.as_bytes());
    preimage.extend_from_slice(&solve_timestamp_secs.to_le_bytes());
    preimage.extend_from_slice(&nonce.to_le_bytes());
    sha3_256(&preimage)
}

/// Dedicated treasury account ID in the Express BFT ledger used to fund faucet payouts
/// through real 2-phase BFT consensus without colliding with user account IDs `0..max_accounts`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const TREASURY_ACCOUNT_ID: u32 = u32::MAX;

/// Genesis liquid supply minted inside `TokenomicsEngine` (`1_000_000 VRNM` in `vern`),
/// strictly bounded within the hard 21,000,000 VRNM supply cap (`MAX_SUPPLY`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const GENESIS_FAUCET_TREASURY_VERN: u64 = 1_000_000 * VERN_PER_VRNM;

/// Initial Express-lane balance pre-funded into [`TREASURY_ACCOUNT_ID`] at genesis,
/// strictly backed by [`GENESIS_FAUCET_TREASURY_VERN`].
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const TREASURY_INITIAL_BALANCE: u64 = GENESIS_FAUCET_TREASURY_VERN;

/// Domain separation constant for `POST /tx/express` sender ownership authentication.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const AUTH_DOMAIN_EXPRESS: u64 = 1;

/// Domain separation constant for `POST /tx/shielded` sender ownership authentication.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const AUTH_DOMAIN_SHIELDED: u64 = 2;

/// Domain separation constant for `POST /balance/private` owner balance disclosure.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const AUTH_DOMAIN_BALANCE: u64 = 3;

/// Domain separation constant for authenticated generated-batch key refill via `POST /account/register`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const AUTH_DOMAIN_REGISTER: u64 = 4;

/// Explicit alias for generated-batch `POST /account/register` refill domain (`CRIT-04`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const AUTH_DOMAIN_REGISTER_GENERATED: u64 = AUTH_DOMAIN_REGISTER;

/// Distinct domain separation constant for explicit `(pad_id, r, s)` `POST /account/register`
/// refills (`CRIT-04`), disjoint from `AUTH_DOMAIN_REGISTER_GENERATED (4)` and `AUTH_DOMAIN_P2P_TX (5)`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const AUTH_DOMAIN_REGISTER_EXPLICIT: u64 = 6;

/// Minimum on-chain Bech32m address balance required to enroll a new account via unauthenticated
/// `POST /uss/share` Path A (`HIGH-10`: defeats zero-cost 4,096-account permanent global DoS).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const MIN_USS_ENROLL_BALANCE_VERN: u64 = 1_000;

/// Compute the 128-bit `(arg2, arg3)` SHA3-256 binding digest over `(account_id, new_pad_id, r, s)`
/// authenticated inside `AccountAuthKeyBook::refill_explicit` (`CRIT-04`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub fn compute_explicit_register_binding(
    account_id: u32,
    new_pad_id: u64,
    r: u128,
    s: u128,
) -> (u64, u64) {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_AUTH_REGISTER_EXPLICIT_BIND_V1");
    h.update(&account_id.to_le_bytes());
    h.update(&new_pad_id.to_le_bytes());
    h.update(&r.to_le_bytes());
    h.update(&s.to_le_bytes());
    let d = h.finalize();
    let arg2 = u64::from_le_bytes(d[0..8].try_into().unwrap());
    let arg3 = u64::from_le_bytes(d[8..16].try_into().unwrap());
    (arg2, arg3)
}

/// Maximum active single-use Carter-Wegman authentication keys retained per account.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const MAX_AUTH_KEYS_PER_ACCOUNT: usize = 256;

/// Maximum keys generated in a single `POST /account/register` request.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const MAX_REGISTER_BATCH_COUNT: usize = 64;

/// Maximum pad pages accepted in a single remote `POST /pop/commit` request.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_REMOTE_POP_PAD_PAGES: usize = 1024;

/// Maximum Beaver triples accepted in a single remote `POST /pop/commit` request.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_REMOTE_POP_BEAVER_TRIPLES: usize = 4096;

/// Maximum number of recent explorer events retained in [`TestnetState::recent_events`].
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const MAX_RECENT_EVENTS: usize = 20;

/// Maximum Express payout per `/faucet` request.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const MAX_FAUCET_EXPRESS: u64 = 100_000;

/// Maximum Shielded payout per `/faucet` request.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const MAX_FAUCET_SHIELDED: u64 = 10_000;

/// Maximum concurrent inbound HTTP connections before returning HTTP 503.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_CONCURRENT_CONNS: usize = 64;

/// Maximum simultaneous in-flight TCP connections permitted from a single IP address (`H-6`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_CONNS_PER_IP: usize = 8;

/// Maximum external P2P peer entries retained from `POST /p2p/announce`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_EXTERNAL_PEERS: usize = 64;

/// Probation TTL (seconds) after which unverified `POST /p2p/announce` peers are evicted (`M-3`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const UNVERIFIED_PEER_TTL_SECS: u64 = 120;

/// Maximum peers permitted from any single non-loopback IPv4 `/24` (or IPv6 `/48`) subnet
/// to prevent P2P eclipse attacks.
pub const MAX_PEERS_PER_SUBNET: usize = 4;

/// Maximum peer address string length accepted by `POST /p2p/announce`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_PEER_ADDR_LEN: usize = 128;

/// Maximum distinct client IPs tracked by [`IpRateLimiter`] before oldest-entry eviction.
pub const MAX_TRACKED_IPS: usize = 4096;

/// Default per-IP request limit per 1-second window.
pub const DEFAULT_RATE_LIMIT_PER_SEC: u32 = 120;

/// Overall wall-clock deadline for reading a single HTTP request (Slowloris defense).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const HTTP_READ_DEADLINE: Duration = Duration::from_secs(5);

/// Default WOTS+ Merkle tree height for deterministic devnet genesis validator keys (128 leaves).
pub const DEVNET_GENESIS_VALIDATOR_HEIGHT: u8 = 7;

/// Maximum distinct Bech32m accounts permitted to enroll Pure-IT USS verifier shares on a node (H-26).
pub const MAX_USS_ENROLLED_ACCOUNTS: usize = 4_096;

/// Maximum active unburned Pure-IT USS verifier slots permitted per account on a node (H-26).
pub const MAX_USS_SLOTS_PER_ACCOUNT: usize = 64;

/// Maximum total active unburned Pure-IT USS verifier slots retained across all accounts (H-26).
pub const MAX_USS_TOTAL_SLOTS: usize = 65_536;

/// Maximum bytes read from a `--validator-keys` or `--checkpoint` config file (1 MiB).
const MAX_OPERATOR_KEY_FILE_BYTES: usize = 1024 * 1024;

/// Derive a deterministic 32-byte devnet genesis validator seed for `validator_id` (C-13).
///
/// Used ONLY for non-hardened local devnet/testing auto-bootstrap and for recognizing/rejecting
/// publicly derivable devnet keys in hardened/mainnet modes (`H-31`).
pub fn devnet_genesis_validator_seed(validator_id: u64) -> [u8; 32] {
    domain_digest_256(
        b"VRNM_DEVNET_GENESIS_VALIDATOR_SEED_V1",
        &[&validator_id.to_le_bytes()],
    )
}

fn devnet_genesis_validator_key_inner(validator_id: u64) -> HashOtsValidatorKey {
    HashOtsValidatorKey::from_seed_with_height(
        validator_id,
        devnet_genesis_validator_seed(validator_id),
        DEVNET_GENESIS_VALIDATOR_HEIGHT,
    )
}

/// Derive a deterministic devnet genesis [`HashOtsValidatorKey`] for `validator_id` (C-13).
/// Compiled out under `--features mainnet` (`H-13`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub fn devnet_genesis_validator_key(validator_id: u64) -> HashOtsValidatorKey {
    devnet_genesis_validator_key_inner(validator_id)
}

/// Derive deterministic devnet genesis [`HashOtsPublicKey`]s for validators `0..num_validators` (C-13).
pub fn devnet_genesis_validator_pubkeys(num_validators: usize) -> Vec<HashOtsPublicKey> {
    (0..num_validators as u64)
        .map(|vid| devnet_genesis_validator_key_inner(vid).public_key())
        .collect()
}

/// Returns `true` if `pk` matches the publicly derivable devnet genesis validator key for its
/// `validator_id` (H-31: strictly rejected in hardened mainnet modes).
pub fn is_devnet_genesis_validator_pubkey(pk: &HashOtsPublicKey) -> bool {
    let dev_pk = devnet_genesis_validator_key_inner(pk.validator_id).public_key();
    pk.tree_height == dev_pk.tree_height
        && pk.pub_seed == dev_pk.pub_seed
        && pk.merkle_root == dev_pk.merkle_root
}

/// Canonical 41-byte (82 lowercase hex chars) encoding of a [`HashOtsPublicKey`]:
/// `validator_id (8 B LE) || tree_height (1 B) || pub_seed (16 B) || merkle_root (16 B)`.
pub fn encode_validator_pubkey_hex(pk: &HashOtsPublicKey) -> String {
    let mut raw = [0u8; 41];
    raw[0..8].copy_from_slice(&pk.validator_id.to_le_bytes());
    raw[8] = pk.tree_height;
    raw[9..25].copy_from_slice(&pk.pub_seed);
    raw[25..41].copy_from_slice(&pk.merkle_root);
    hex_encode(&raw)
}

/// Decode a canonical 82-char hex [`HashOtsPublicKey`] (validating `tree_height` in `2..=12`).
pub fn decode_validator_pubkey_hex(hex_str: &str) -> Result<HashOtsPublicKey, String> {
    let clean = hex_str
        .trim()
        .strip_prefix("0x")
        .or_else(|| hex_str.trim().strip_prefix("0X"))
        .unwrap_or(hex_str.trim());
    let raw = decode_hex_bytes(clean)
        .ok_or_else(|| "invalid hex in validator pubkey_hex".to_string())?;
    if raw.len() != 41 {
        return Err(format!(
            "invalid validator pubkey_hex length: got {} bytes, expected 41",
            raw.len()
        ));
    }
    let validator_id = u64::from_le_bytes(raw[0..8].try_into().unwrap());
    let tree_height = raw[8];
    if !(2..=12).contains(&tree_height) {
        return Err(format!(
            "invalid validator tree_height {tree_height} (expected 2..=12)"
        ));
    }
    let mut pub_seed = [0u8; 16];
    let mut merkle_root = [0u8; 16];
    pub_seed.copy_from_slice(&raw[9..25]);
    merkle_root.copy_from_slice(&raw[25..41]);
    Ok(HashOtsPublicKey {
        validator_id,
        tree_height,
        pub_seed,
        merkle_root,
    })
}

/// Format a slice of [`HashOtsPublicKey`]s into canonical JSON suitable for `--validator-keys`.
pub fn format_validator_pubkeys_json(keys: &[HashOtsPublicKey]) -> String {
    let mut out = String::from("[\n");
    for (i, pk) in keys.iter().enumerate() {
        let comma = if i + 1 < keys.len() { "," } else { "" };
        out.push_str(&format!(
            "  {{\"validator_id\":{},\"tree_height\":{},\"pub_seed_hex\":\"{}\",\"merkle_root_hex\":\"{}\",\"pubkey_hex\":\"{}\"}}{comma}\n",
            pk.validator_id,
            pk.tree_height,
            hex_encode(&pk.pub_seed),
            hex_encode(&pk.merkle_root),
            encode_validator_pubkey_hex(pk),
        ));
    }
    out.push_str("]\n");
    out
}

/// Parse a validator public-key registry from canonical JSON (`[...]` or `{"validators":[...]}`)
/// OR line-oriented text (`<vid>:<height>:<pub_seed_hex>:<merkle_root_hex>` or `<vid>:<pubkey_hex>`).
///
/// Fails closed on empty key sets, duplicate `validator_id`s, out-of-range `tree_height`, or bad hex.
pub fn parse_validator_pubkeys_str(raw: &str) -> Result<Vec<HashOtsPublicKey>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("validator keys registry is empty".to_string());
    }
    let mut keys = Vec::new();
    let mut seen_ids = BTreeSet::new();

    if trimmed.starts_with('[') || trimmed.starts_with('{') {
        let scan_slice = if trimmed.starts_with('{')
            && parse_json_str(trimmed, "pubkey_hex").is_none()
            && parse_json_str(trimmed, "pub_seed_hex").is_none()
        {
            trimmed
                .find('[')
                .map(|i| &trimmed[i..])
                .ok_or_else(|| "JSON validator keys object missing array".to_string())?
        } else {
            trimmed
        };
        let bytes = scan_slice.as_bytes();
        let mut pos = 0usize;
        while let Some(rel) = scan_slice[pos..].find('{') {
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
            let Some(end_idx) = end else {
                return Err("unterminated JSON object in validator keys file".to_string());
            };
            let obj = &scan_slice[start..end_idx];
            pos = end_idx;

            let pk = if let Some(pk_hex) = parse_json_str(obj, "pubkey_hex") {
                let decoded = decode_validator_pubkey_hex(&pk_hex)?;
                if let Some(vid) = parse_json_u64(obj, "validator_id")
                    && vid != decoded.validator_id
                {
                    return Err(format!(
                        "validator_id mismatch: JSON has {vid}, pubkey_hex encodes {}",
                        decoded.validator_id
                    ));
                }
                if let Some(h) = parse_json_u64(obj, "tree_height")
                    && h != decoded.tree_height as u64
                {
                    return Err("tree_height mismatch vs pubkey_hex".to_string());
                }
                decoded
            } else {
                let validator_id = parse_json_u64(obj, "validator_id")
                    .ok_or_else(|| "validator key entry missing integer 'validator_id'".to_string())?;
                let tree_height_u64 = parse_json_u64(obj, "tree_height")
                    .ok_or_else(|| "validator key entry missing integer 'tree_height'".to_string())?;
                if !(2..=12).contains(&tree_height_u64) {
                    return Err(format!(
                        "invalid validator tree_height {tree_height_u64} (expected 2..=12)"
                    ));
                }
                let ps_hex = parse_json_str(obj, "pub_seed_hex")
                    .ok_or_else(|| "validator key entry missing 'pub_seed_hex'".to_string())?;
                let mr_hex = parse_json_str(obj, "merkle_root_hex")
                    .ok_or_else(|| "validator key entry missing 'merkle_root_hex'".to_string())?;
                let pub_seed = parse_hex_16(&ps_hex)
                    .ok_or_else(|| "invalid 32-hex 'pub_seed_hex'".to_string())?;
                let merkle_root = parse_hex_16(&mr_hex)
                    .ok_or_else(|| "invalid 32-hex 'merkle_root_hex'".to_string())?;
                HashOtsPublicKey {
                    validator_id,
                    tree_height: tree_height_u64 as u8,
                    pub_seed,
                    merkle_root,
                }
            };
            if !seen_ids.insert(pk.validator_id) {
                return Err(format!(
                    "duplicate validator_id {} in validator keys registry",
                    pk.validator_id
                ));
            }
            keys.push(pk);
        }
    } else {
        for (line_no, raw_line) in trimmed.lines().enumerate() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let parts: Vec<&str> = if line.contains(':') {
                line.split(':').map(str::trim).collect()
            } else {
                line.split_whitespace().collect()
            };
            let pk = match parts.as_slice() {
                [vid_s, pk_hex] => {
                    let vid: u64 = vid_s.parse().map_err(|_| {
                        format!("line {}: invalid validator_id '{vid_s}'", line_no + 1)
                    })?;
                    let decoded = decode_validator_pubkey_hex(pk_hex)
                        .map_err(|e| format!("line {}: {e}", line_no + 1))?;
                    if decoded.validator_id != vid {
                        return Err(format!(
                            "line {}: validator_id {vid} != pubkey_hex validator_id {}",
                            line_no + 1,
                            decoded.validator_id
                        ));
                    }
                    decoded
                }
                [vid_s, h_s, ps_hex, mr_hex] => {
                    let validator_id: u64 = vid_s.parse().map_err(|_| {
                        format!("line {}: invalid validator_id '{vid_s}'", line_no + 1)
                    })?;
                    let tree_height: u8 = h_s.parse().map_err(|_| {
                        format!("line {}: invalid tree_height '{h_s}'", line_no + 1)
                    })?;
                    if !(2..=12).contains(&tree_height) {
                        return Err(format!(
                            "line {}: invalid tree_height {tree_height} (expected 2..=12)",
                            line_no + 1
                        ));
                    }
                    let pub_seed = parse_hex_16(ps_hex).ok_or_else(|| {
                        format!("line {}: invalid 32-hex pub_seed", line_no + 1)
                    })?;
                    let merkle_root = parse_hex_16(mr_hex).ok_or_else(|| {
                        format!("line {}: invalid 32-hex merkle_root", line_no + 1)
                    })?;
                    HashOtsPublicKey {
                        validator_id,
                        tree_height,
                        pub_seed,
                        merkle_root,
                    }
                }
                _ => {
                    return Err(format!(
                        "line {}: expected '<vid>:<pubkey_hex>' or '<vid>:<height>:<pub_seed_hex>:<merkle_root_hex>'",
                        line_no + 1
                    ));
                }
            };
            if !seen_ids.insert(pk.validator_id) {
                return Err(format!(
                    "duplicate validator_id {} in validator keys registry",
                    pk.validator_id
                ));
            }
            keys.push(pk);
        }
    }

    if keys.is_empty() {
        return Err("validator keys registry contained 0 validator keys".to_string());
    }
    Ok(keys)
}

/// Load and strictly parse a validator public-key registry file (`<= 1 MiB`, C-13, L-04).
pub fn load_validator_pubkeys_file(path: &Path) -> Result<Vec<HashOtsPublicKey>, String> {
    use std::io::Read as _;
    let file = std::fs::File::open(path)
        .map_err(|e| format!("failed to open validator keys file '{}': {e}", path.display()))?;
    let meta = file
        .metadata()
        .map_err(|e| format!("failed to stat validator keys file '{}': {e}", path.display()))?;
    if !meta.file_type().is_file() {
        return Err(format!(
            "L-04: validator keys path '{}' must be a regular file",
            path.display()
        ));
    }
    let mut buf = Vec::new();
    file.take(MAX_OPERATOR_KEY_FILE_BYTES as u64 + 1)
        .read_to_end(&mut buf)
        .map_err(|e| format!("failed to read validator keys file '{}': {e}", path.display()))?;
    if buf.len() > MAX_OPERATOR_KEY_FILE_BYTES {
        return Err(format!(
            "validator keys file '{}' exceeds {MAX_OPERATOR_KEY_FILE_BYTES} bytes",
            path.display()
        ));
    }
    let raw = String::from_utf8(buf)
        .map_err(|e| format!("validator keys file '{}' is not valid UTF-8: {e}", path.display()))?;
    parse_validator_pubkeys_str(&raw)
}

/// Parse one or more operator-pinned [`SubjectiveCheckpoint`]s from JSON or line format (C-13).
pub fn parse_checkpoints_str(raw: &str) -> Result<Vec<SubjectiveCheckpoint>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("checkpoint file is empty".to_string());
    }
    let decode_32 = |hex_s: &str, field: &str| -> Result<[u8; 32], String> {
        let clean = hex_s
            .trim()
            .strip_prefix("0x")
            .or_else(|| hex_s.trim().strip_prefix("0X"))
            .unwrap_or(hex_s.trim());
        let b = decode_hex_bytes(clean)
            .ok_or_else(|| format!("invalid hex for checkpoint field '{field}'"))?;
        if b.len() != 32 {
            return Err(format!(
                "checkpoint field '{field}' must be 32 bytes (64 hex chars), got {}",
                b.len()
            ));
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&b);
        Ok(out)
    };
    let mut cps = Vec::new();
    if trimmed.starts_with('[') || trimmed.starts_with('{') {
        let scan_slice = if trimmed.starts_with('{')
            && parse_json_str(trimmed, "header_hash_hex").is_none()
        {
            trimmed
                .find('[')
                .map(|i| &trimmed[i..])
                .ok_or_else(|| "JSON checkpoint object missing array or 'header_hash_hex'".to_string())?
        } else {
            trimmed
        };
        let bytes = scan_slice.as_bytes();
        let mut pos = 0usize;
        while let Some(rel) = scan_slice[pos..].find('{') {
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
            let Some(end_idx) = end else {
                return Err("unterminated JSON object in checkpoint file".to_string());
            };
            let obj = &scan_slice[start..end_idx];
            pos = end_idx;

            let height = parse_json_u64(obj, "height")
                .ok_or_else(|| "checkpoint entry missing integer 'height'".to_string())?;
            let hh = parse_json_str(obj, "header_hash_hex")
                .ok_or_else(|| "checkpoint entry missing 'header_hash_hex'".to_string())?;
            let sr = parse_json_str(obj, "state_root_hex")
                .ok_or_else(|| "checkpoint entry missing 'state_root_hex'".to_string())?;
            let vsr = match parse_json_str(obj, "validator_set_root_hex") {
                Some(s) => decode_32(&s, "validator_set_root_hex")?,
                None => [0u8; 32],
            };
            cps.push(SubjectiveCheckpoint {
                height,
                header_hash: decode_32(&hh, "header_hash_hex")?,
                state_root: decode_32(&sr, "state_root_hex")?,
                validator_set_root: vsr,
            });
        }
    } else {
        for (line_no, raw_line) in trimmed.lines().enumerate() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let parts: Vec<&str> = line.split(':').map(str::trim).collect();
            let cp = match parts.as_slice() {
                [h_s, hh_s, sr_s] => SubjectiveCheckpoint {
                    height: h_s
                        .parse()
                        .map_err(|_| format!("line {}: invalid height", line_no + 1))?,
                    header_hash: decode_32(hh_s, "header_hash_hex")?,
                    state_root: decode_32(sr_s, "state_root_hex")?,
                    validator_set_root: [0u8; 32],
                },
                [h_s, hh_s, sr_s, vsr_s] => SubjectiveCheckpoint {
                    height: h_s
                        .parse()
                        .map_err(|_| format!("line {}: invalid height", line_no + 1))?,
                    header_hash: decode_32(hh_s, "header_hash_hex")?,
                    state_root: decode_32(sr_s, "state_root_hex")?,
                    validator_set_root: decode_32(vsr_s, "validator_set_root_hex")?,
                },
                _ => {
                    return Err(format!(
                        "line {}: expected '<height>:<header_hash_hex>:<state_root_hex>[:<validator_set_root_hex>]'",
                        line_no + 1
                    ));
                }
            };
            cps.push(cp);
        }
    }
    if cps.is_empty() {
        return Err("checkpoint file contained 0 checkpoints".to_string());
    }
    Ok(cps)
}

/// Load and strictly parse operator-pinned [`SubjectiveCheckpoint`]s from disk (C-13, L-04).
pub fn load_checkpoints_file(path: &Path) -> Result<Vec<SubjectiveCheckpoint>, String> {
    use std::io::Read as _;
    let file = std::fs::File::open(path)
        .map_err(|e| format!("failed to open checkpoint file '{}': {e}", path.display()))?;
    let meta = file
        .metadata()
        .map_err(|e| format!("failed to stat checkpoint file '{}': {e}", path.display()))?;
    if !meta.file_type().is_file() {
        return Err(format!(
            "L-04: checkpoint path '{}' must be a regular file",
            path.display()
        ));
    }
    let mut buf = Vec::new();
    file.take(MAX_OPERATOR_KEY_FILE_BYTES as u64 + 1)
        .read_to_end(&mut buf)
        .map_err(|e| format!("failed to read checkpoint file '{}': {e}", path.display()))?;
    if buf.len() > MAX_OPERATOR_KEY_FILE_BYTES {
        return Err(format!(
            "checkpoint file '{}' exceeds {MAX_OPERATOR_KEY_FILE_BYTES} bytes",
            path.display()
        ));
    }
    let raw = String::from_utf8(buf)
        .map_err(|e| format!("checkpoint file '{}' is not valid UTF-8: {e}", path.display()))?;
    parse_checkpoints_str(&raw)
}

/// Socket write timeout for HTTP responses.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const HTTP_WRITE_TIMEOUT: Duration = Duration::from_secs(5);

/// Default initial Beaver triple pool size for the Shielded IT-MPC lane.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const INITIAL_BEAVER_POOL_SIZE: usize = 512;

/// Pre-provisioned pairwise OTP link slots per directed validator link in the Express BFT cluster.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const DEFAULT_BFT_SLOTS_PER_LINK: usize = 1_536;

/// Pre-provisioned single-use Carter-Wegman block sealing heights in the Express BFT cluster.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const DEFAULT_BFT_MAX_HEIGHTS: u64 = 512;

/// Pre-provisioned view-change slots per height in the Express BFT cluster.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const DEFAULT_BFT_MAX_VIEWS: u64 = 4;

/// Maximum accepted HTTP request header size (16 KiB).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_HTTP_HEADER_BYTES: usize = 16 * 1024;

/// Maximum accepted HTTP header count per request.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_HTTP_HEADERS: usize = 64;

/// Maximum accepted HTTP request body size (64 KiB).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_HTTP_BODY_BYTES: usize = 64 * 1024;

/// Maximum nesting depth permitted when scanning JSON objects.
const MAX_JSON_DEPTH: usize = 32;

// ============================================================================
// 1. Configuration & Action Receipts
// ============================================================================

/// Configuration for the live Vernam (`VRNM`) testnet HTTP node.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone)]
pub struct TestnetConfig {
    /// TCP bind address (defaults to `VRNM_BIND` env var or `"127.0.0.1:8080"`).
    pub bind_addr: String,
    /// Number of Shielded-lane anonymity buckets (default `4`, giving 64 accounts of size 16).
    pub num_buckets: usize,
    /// Maximum user account count exposed by the node (`0..max_accounts`, default `64`).
    pub max_accounts: usize,
    /// Optional crash-safe on-disk persistence directory (defaults to `VRNM_DATA_DIR` if set).
    pub data_dir: Option<PathBuf>,
    /// Explicitly enable ASI compute-cartel anti-monopolization guards on `POST /mine/submit`
    /// (automatically active whenever `hardened_mode == true`; defaults to `false` on local devnet
    /// so a solo desktop miner is never throttled).
    pub enforce_mining_anti_cartel: bool,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl Default for TestnetConfig {
    fn default() -> Self {
        let bind_addr =
            std::env::var("VRNM_BIND").unwrap_or_else(|_| "127.0.0.1:8080".to_string());
        let data_dir = std::env::var("VRNM_DATA_DIR")
            .ok()
            .filter(|s| !s.is_empty())
            .map(PathBuf::from);
        Self {
            bind_addr,
            num_buckets: 4,
            max_accounts: 64,
            data_dir,
            enforce_mining_anti_cartel: false,
        }
    }
}

/// Receipt returned by [`TestnetState::faucet`].
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FaucetReceipt {
    pub account_id: u32,
    pub express_credited: u64,
    pub shielded_credited: u64,
    pub express_balance: u64,
    pub shielded_balance: u128,
    pub block_height: Option<u64>,
    pub pss_epoch: u64,
}

/// Receipt returned by [`TestnetState::express_transfer`].
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpressTxReceipt {
    pub sender: u32,
    pub recipient: u32,
    pub amount: u64,
    pub block_height: u64,
    pub leader_id: u32,
    pub block_tag_hex: String,
    pub fee_vern: u64,
    pub burned_vern: u64,
    pub sender_balance: u64,
    pub recipient_balance: u64,
}

/// Receipt returned by [`TestnetState::shielded_transfer`].
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShieldedTxReceipt {
    pub sender: usize,
    pub recipient_bucket: usize,
    pub fee_vern: u64,
    pub burned_vern: u64,
    pub triples_consumed: usize,
    pub beaver_pool_remaining: usize,
    pub pss_epoch: u64,
}

/// Balance & validator Shamir share snapshot returned by [`TestnetState::account_balance`].
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccountBalanceSnapshot {
    pub account_id: u32,
    pub express_balance: u64,
    pub shielded_balance: u128,
    pub v0_shamir_share: String,
    pub v1_shamir_share: String,
    pub v2_shamir_share: String,
    pub v3_shamir_share: String,
    pub bucket_id: usize,
    pub slot_in_bucket: usize,
    pub epoch: u64,
}

/// Receipt returned by [`TestnetState::refresh_epoch`].
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone, PartialEq)]
pub struct EpochRefreshReceipt {
    pub pss_epoch: u64,
    pub settled_tokenomics_epoch: u64,
    pub subsidy_minted_vern: u64,
    pub fee_rewards_distributed_vern: u64,
    pub fees_burned_in_epoch_vern: u64,
    pub total_burned_vern: u64,
    pub qber: f64,
    pub qkd_sifted_bits: usize,
    pub decoy_yield_ratio: f64,
}

/// Owner-authenticated private balance snapshot returned by `POST /balance/private`.
///
/// Never exposes the 4 raw validator Shamir shares together.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrivateBalanceSnapshot {
    pub account_id: u32,
    pub express_balance: u64,
    pub shielded_balance: u128,
    pub bucket_id: usize,
    pub slot_in_bucket: usize,
    pub epoch: u64,
}

/// Error returned by authenticated transfer or balance operations distinguishing
/// `401 Unauthorized` (authentication failure) from `400 Bad Request` (ledger/validation error).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AuthenticatedOpError {
    Unauthorized(String),
    BadRequest(String),
}

// ============================================================================
// 1B. Information-Theoretic Per-Account Carter-Wegman Authentication (`F_(2^127 - 1)`)
// ============================================================================

/// Compute the canonical 128-bit Carter-Wegman authentication tag over `F_(2^127 - 1)`
/// binding `(domain, account_id, arg1, arg2, arg3, pad_id)` under one-time key `(r, s)`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub fn compute_account_auth_tag(
    domain: u64,
    account_id: u32,
    arg1: u64,
    arg2: u64,
    arg3: u64,
    pad_id: u64,
    r: u128,
    s: u128,
) -> [u8; 16] {
    let r = reduce(r);
    let mut acc = mul_mod(reduce(domain as u128), r);
    acc = mul_mod(add_mod(acc, reduce(account_id as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(arg1 as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(arg2 as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(arg3 as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(pad_id as u128)), r);
    add_mod(acc, reduce(s)).to_le_bytes()
}

/// Single-use Carter-Wegman authentication key `(r, s)` over `F_(2^127 - 1)`.
///
/// Volatile-zeroized on `Drop` and redacted in `Debug`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
struct OneTimeAccountAuthKey {
    r: u128,
    s: u128,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl fmt::Debug for OneTimeAccountAuthKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("OneTimeAccountAuthKey([REDACTED])")
    }
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl Drop for OneTimeAccountAuthKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug)]
struct AccountAuthEntry {
    active_keys: BTreeMap<u64, OneTimeAccountAuthKey>,
    burned_pad_ids: BTreeSet<u64>,
    next_pad_id: u64,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl AccountAuthEntry {
    fn new() -> Self {
        Self {
            active_keys: BTreeMap::new(),
            burned_pad_ids: BTreeSet::new(),
            next_pad_id: 1,
        }
    }
}

/// Per-account registry of single-use Carter-Wegman authentication keys over `F_(2^127 - 1)`.
///
/// Enforces:
/// - Maximum [`MAX_AUTH_KEYS_PER_ACCOUNT`] (`256`) active keys per account.
/// - Strict single-use burning: every verified `pad_id` is volatile-zeroized and permanently
///   recorded in `burned_pad_ids` so no `pad_id` can ever be reused or replayed.
/// - Registration lock: once an `account_id` is registered, unauthenticated re-registration
///   is rejected (`409 Conflict`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Default)]
pub struct AccountAuthKeyBook {
    accounts: BTreeMap<u32, AccountAuthEntry>,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl AccountAuthKeyBook {
    /// Returns `true` if `account_id` has already been registered.
    pub fn is_registered(&self, account_id: u32) -> bool {
        self.accounts.contains_key(&account_id)
    }

    /// Number of currently active (unconsumed) one-time keys for `account_id`.
    pub fn active_key_count(&self, account_id: u32) -> usize {
        self.accounts
            .get(&account_id)
            .map_or(0, |e| e.active_keys.len())
    }

    /// Returns `true` if `pad_id` has already been burned for `account_id`.
    pub fn is_pad_burned(&self, account_id: u32, pad_id: u64) -> bool {
        self.accounts
            .get(&account_id)
            .is_some_and(|e| e.burned_pad_ids.contains(&pad_id))
    }

    /// Generate `count` (`1..=64`) fresh single-use `(pad_id, r, s)` keys for a brand-new
    /// unregistered account.
    pub fn register_new_generated(
        &mut self,
        account_id: u32,
        count: usize,
    ) -> Result<Vec<(u64, u128, u128)>, String> {
        if self.is_registered(account_id) {
            return Err("account already registered".to_string());
        }
        if count == 0 || count > MAX_REGISTER_BATCH_COUNT {
            return Err(format!(
                "count must be in 1..={MAX_REGISTER_BATCH_COUNT}"
            ));
        }
        let mut entry = AccountAuthEntry::new();
        let keys = Self::allocate_generated_keys(&mut entry, count)?;
        self.accounts.insert(account_id, entry);
        Ok(keys)
    }

    /// Register a single client-supplied canonical `(pad_id, r, s)` key for a brand-new
    /// unregistered account.
    pub fn register_new_explicit(
        &mut self,
        account_id: u32,
        pad_id: u64,
        r: u128,
        s: u128,
    ) -> Result<(), String> {
        if self.is_registered(account_id) {
            return Err("account already registered".to_string());
        }
        Self::validate_key_scalars(r, s)?;
        let mut entry = AccountAuthEntry::new();
        entry
            .active_keys
            .insert(pad_id, OneTimeAccountAuthKey { r, s });
        if pad_id >= entry.next_pad_id {
            entry.next_pad_id = pad_id.saturating_add(1);
        }
        self.accounts.insert(account_id, entry);
        Ok(())
    }

    /// Refill an ALREADY-registered account with `count` (`1..=64`) freshly generated keys after
    /// verifying ownership via `AUTH_DOMAIN_REGISTER` (burning `auth_pad_id` atomically).
    pub fn refill_generated(
        &mut self,
        account_id: u32,
        count: usize,
        auth_pad_id: u64,
        auth_tag: &[u8; 16],
    ) -> Result<Vec<(u64, u128, u128)>, AuthenticatedOpError> {
        if count == 0 || count > MAX_REGISTER_BATCH_COUNT {
            return Err(AuthenticatedOpError::BadRequest(format!(
                "count must be in 1..={MAX_REGISTER_BATCH_COUNT}"
            )));
        }
        let current_len = self.active_key_count(account_id);
        if current_len.saturating_sub(1).saturating_add(count) > MAX_AUTH_KEYS_PER_ACCOUNT {
            return Err(AuthenticatedOpError::BadRequest(format!(
                "refill would exceed max {MAX_AUTH_KEYS_PER_ACCOUNT} active keys per account"
            )));
        }
        self.verify_and_consume(
            AUTH_DOMAIN_REGISTER_GENERATED,
            account_id,
            count as u64,
            0,
            0,
            auth_pad_id,
            auth_tag,
        )
        .map_err(AuthenticatedOpError::Unauthorized)?;
        let entry = self
            .accounts
            .get_mut(&account_id)
            .ok_or_else(|| {
                AuthenticatedOpError::Unauthorized(format!(
                    "account #{account_id} is not registered"
                ))
            })?;
        Self::allocate_generated_keys(entry, count).map_err(AuthenticatedOpError::BadRequest)
    }

    /// Refill an ALREADY-registered account with a client-supplied `(pad_id, r, s)` key after
    /// verifying ownership via `AUTH_DOMAIN_REGISTER_EXPLICIT` binding `(account_id, new_pad_id, r, s)`
    /// into the Carter-Wegman MAC (`CRIT-04`, burning `auth_pad_id` atomically).
    pub fn refill_explicit(
        &mut self,
        account_id: u32,
        new_pad_id: u64,
        r: u128,
        s: u128,
        auth_pad_id: u64,
        auth_tag: &[u8; 16],
    ) -> Result<(), AuthenticatedOpError> {
        Self::validate_key_scalars(r, s).map_err(AuthenticatedOpError::BadRequest)?;
        if new_pad_id == auth_pad_id {
            return Err(AuthenticatedOpError::BadRequest(
                "new pad_id cannot equal the auth_pad_id being consumed".to_string(),
            ));
        }
        if let Some(entry) = self.accounts.get(&account_id) {
            if entry.burned_pad_ids.contains(&new_pad_id)
                || entry.active_keys.contains_key(&new_pad_id)
            {
                return Err(AuthenticatedOpError::BadRequest(format!(
                    "pad_id {new_pad_id} is already registered or permanently burned"
                )));
            }
            if entry.active_keys.len().saturating_sub(1).saturating_add(1)
                > MAX_AUTH_KEYS_PER_ACCOUNT
            {
                return Err(AuthenticatedOpError::BadRequest(format!(
                    "refill would exceed max {MAX_AUTH_KEYS_PER_ACCOUNT} active keys per account"
                )));
            }
        }
        let (bind_lo, bind_hi) = compute_explicit_register_binding(account_id, new_pad_id, r, s);
        self.verify_and_consume(
            AUTH_DOMAIN_REGISTER_EXPLICIT,
            account_id,
            new_pad_id,
            bind_lo,
            bind_hi,
            auth_pad_id,
            auth_tag,
        )
        .map_err(AuthenticatedOpError::Unauthorized)?;
        let entry = self
            .accounts
            .get_mut(&account_id)
            .ok_or_else(|| {
                AuthenticatedOpError::Unauthorized(format!(
                    "account #{account_id} is not registered"
                ))
            })?;
        entry
            .active_keys
            .insert(new_pad_id, OneTimeAccountAuthKey { r, s });
        if new_pad_id >= entry.next_pad_id {
            entry.next_pad_id = new_pad_id.saturating_add(1);
        }
        Ok(())
    }

    /// Serialize `AccountAuthKeyBook` (active keys, burned pad IDs, next_pad_id, and locked
    /// account IDs) for durable persistence inside MAC-authenticated `aux_state.bin` (C-24).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(12 + self.accounts.len() * 64);
        out.extend_from_slice(b"VAKB01");
        out.extend_from_slice(&(self.accounts.len() as u32).to_le_bytes());
        for (&acct_id, entry) in &self.accounts {
            out.extend_from_slice(&acct_id.to_le_bytes());
            out.extend_from_slice(&entry.next_pad_id.to_le_bytes());
            out.extend_from_slice(&(entry.active_keys.len() as u32).to_le_bytes());
            for (&pad_id, key) in &entry.active_keys {
                out.extend_from_slice(&pad_id.to_le_bytes());
                out.extend_from_slice(&key.r.to_le_bytes());
                out.extend_from_slice(&key.s.to_le_bytes());
            }
            out.extend_from_slice(&(entry.burned_pad_ids.len() as u32).to_le_bytes());
            for &burned_id in &entry.burned_pad_ids {
                out.extend_from_slice(&burned_id.to_le_bytes());
            }
        }
        out
    }

    /// Restore `AccountAuthKeyBook` from bytes produced by [`Self::to_bytes`] (C-24).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 10 || &bytes[0..6] != b"VAKB01" {
            return Err("invalid AccountAuthKeyBook header".to_string());
        }
        let mut off = 6usize;
        let read_u32 = |o: &mut usize| -> Result<u32, String> {
            if *o + 4 > bytes.len() {
                return Err("truncated AccountAuthKeyBook u32".to_string());
            }
            let v = u32::from_le_bytes(bytes[*o..*o + 4].try_into().unwrap());
            *o += 4;
            Ok(v)
        };
        let read_u64 = |o: &mut usize| -> Result<u64, String> {
            if *o + 8 > bytes.len() {
                return Err("truncated AccountAuthKeyBook u64".to_string());
            }
            let v = u64::from_le_bytes(bytes[*o..*o + 8].try_into().unwrap());
            *o += 8;
            Ok(v)
        };
        let read_u128 = |o: &mut usize| -> Result<u128, String> {
            if *o + 16 > bytes.len() {
                return Err("truncated AccountAuthKeyBook u128".to_string());
            }
            let v = u128::from_le_bytes(bytes[*o..*o + 16].try_into().unwrap());
            *o += 16;
            Ok(v)
        };
        let acct_cnt = read_u32(&mut off)? as usize;
        let mut accounts = BTreeMap::new();
        for _ in 0..acct_cnt {
            let acct_id = read_u32(&mut off)?;
            let next_pad_id = read_u64(&mut off)?;
            let active_cnt = read_u32(&mut off)? as usize;
            if active_cnt > MAX_AUTH_KEYS_PER_ACCOUNT {
                return Err("AccountAuthKeyBook active_cnt exceeds cap".to_string());
            }
            let mut active_keys = BTreeMap::new();
            for _ in 0..active_cnt {
                let pad_id = read_u64(&mut off)?;
                let r = read_u128(&mut off)?;
                let s = read_u128(&mut off)?;
                Self::validate_key_scalars(r, s)?;
                active_keys.insert(pad_id, OneTimeAccountAuthKey { r, s });
            }
            let burned_cnt = read_u32(&mut off)? as usize;
            let mut burned_pad_ids = BTreeSet::new();
            for _ in 0..burned_cnt {
                burned_pad_ids.insert(read_u64(&mut off)?);
            }
            accounts.insert(
                acct_id,
                AccountAuthEntry {
                    active_keys,
                    burned_pad_ids,
                    next_pad_id,
                },
            );
        }
        if off != bytes.len() {
            return Err("trailing bytes in AccountAuthKeyBook".to_string());
        }
        Ok(Self { accounts })
    }

    /// Verify `(domain, account_id, arg1, arg2, arg3, pad_id)` against `account_id`'s registered
    /// single-use key in constant time (`ct_eq_16`), IMMEDIATELY burning and volatile-zeroizing
    /// that key on success so it can never be replayed.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_and_consume(
        &mut self,
        domain: u64,
        account_id: u32,
        arg1: u64,
        arg2: u64,
        arg3: u64,
        pad_id: u64,
        provided_tag: &[u8; 16],
    ) -> Result<(), String> {
        let Some(entry) = self.accounts.get_mut(&account_id) else {
            return Err(format!(
                "account #{account_id} has no registered authentication keys"
            ));
        };
        if entry.burned_pad_ids.contains(&pad_id) {
            return Err(format!(
                "auth_pad_id {pad_id} has already been burned (replay rejected)"
            ));
        }
        let Some(key) = entry.active_keys.get(&pad_id) else {
            return Err(format!(
                "unknown auth_pad_id {pad_id} for account #{account_id}"
            ));
        };
        let expected =
            compute_account_auth_tag(domain, account_id, arg1, arg2, arg3, pad_id, key.r, key.s);
        if !ct_eq_16(&expected, provided_tag) {
            return Err("invalid Carter-Wegman auth_tag".to_string());
        }
        // Constant-time MAC verified - immediately remove (volatile-zeroizing on Drop) and burn!
        let consumed = entry.active_keys.remove(&pad_id);
        drop(consumed);
        entry.burned_pad_ids.insert(pad_id);
        Ok(())
    }

    fn validate_key_scalars(r: u128, s: u128) -> Result<(), String> {
        if r == 0 || r >= PRIME_P {
            return Err("auth key scalar 'r' must satisfy 0 < r < PRIME_P".to_string());
        }
        if s >= PRIME_P {
            return Err("auth key scalar 's' must satisfy s < PRIME_P".to_string());
        }
        Ok(())
    }

    fn allocate_generated_keys(
        entry: &mut AccountAuthEntry,
        count: usize,
    ) -> Result<Vec<(u64, u128, u128)>, String> {
        if entry.active_keys.len().saturating_add(count) > MAX_AUTH_KEYS_PER_ACCOUNT {
            return Err(format!(
                "key allocation exceeds max {MAX_AUTH_KEYS_PER_ACCOUNT} active keys per account"
            ));
        }
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            while entry.active_keys.contains_key(&entry.next_pad_id)
                || entry.burned_pad_ids.contains(&entry.next_pad_id)
            {
                entry.next_pad_id = entry
                    .next_pad_id
                    .checked_add(1)
                    .ok_or_else(|| "pad_id space exhausted".to_string())?;
            }
            let pad_id = entry.next_pad_id;
            entry.next_pad_id = entry.next_pad_id.saturating_add(1);
            let r = random_nonzero_field_elem();
            let s = random_field_elem();
            entry
                .active_keys
                .insert(pad_id, OneTimeAccountAuthKey { r, s });
            out.push((pad_id, r, s));
        }
        Ok(out)
    }
}

// ============================================================================
// 2. Thread-Safe Testnet State Orchestrating All Vernam Engines
// ============================================================================

/// Metadata tracked for an external peer announced to [`TestnetServer`] (M-23, H-29).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone)]
pub struct ExternalPeerRecord {
    pub node_id: u64,
    pub height: u64,
    pub pop_score: u64,
    pub qber: f64,
    /// `false` until outbound reachability verification succeeds (mirrors `P2pNode` H-22).
    pub verified_healthy: bool,
    /// Permanently stored canonical resolved `IpAddr` so subnet diversity checks never fall back
    /// to raw hostname strings on `peer_ip_cache` expiry or eviction (H-29).
    pub resolved_ip: Option<IpAddr>,
    /// Unix timestamp when this peer was announced (enables TTL eviction of dead unverified entries, `M-3`).
    pub announced_at_secs: u64,
    /// Unix timestamp of the most recent outbound health probe (`0` if never probed).
    pub last_probe_secs: u64,
    /// Consecutive failed outbound health probes (used for exponential probe backoff).
    pub consecutive_failures: u32,
}

/// Keyed SHA3-256 settlement authenticator binding already-authorized `TestnetState`
/// Express/faucet transactions to `BftCluster::propose_and_finalize_authenticated_batch`
/// (`HIGH-14`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
struct KeyedBftSettlementAuth {
    secret_key: [u8; 32],
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl KeyedBftSettlementAuth {
    fn new_random() -> Self {
        let mut secret_key = [0u8; 32];
        let a = random_field_elem().to_le_bytes();
        let b = random_field_elem().to_le_bytes();
        secret_key[0..16].copy_from_slice(&a);
        secret_key[16..32].copy_from_slice(&b);
        Self { secret_key }
    }

    fn pubkey_for_sender(&self, sender_id: u32) -> [u8; 32] {
        domain_digest_256(
            b"VRNM_TESTNET_BFT_SENDER_PK_V1",
            &[&self.secret_key, &sender_id.to_le_bytes()],
        )
    }

    fn sign_tx(&self, tx: &BinaryTx) -> ([u8; 32], [u8; 32]) {
        let pk = self.pubkey_for_sender(tx.sender_id);
        let raw = tx.to_bytes();
        let tag = domain_digest_256(
            b"VRNM_TESTNET_BFT_SETTLEMENT_AUTH_V1",
            &[&self.secret_key, &pk, &raw],
        );
        (pk, tag)
    }

    fn shielded_owner_key_for_sender(&self, sender: usize) -> [u8; 32] {
        domain_digest_256(
            b"VRNM_TESTNET_SHIELDED_OWNER_AUTH_V1",
            &[&self.secret_key, &(sender as u64).to_le_bytes()],
        )
    }
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl Drop for KeyedBftSettlementAuth {
    fn drop(&mut self) {
        zeroize_slice(&mut self.secret_key);
    }
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl crate::safety_finality::TxAuthVerifier for KeyedBftSettlementAuth {
    fn verify_tx_auth(
        &self,
        tx_bytes: &[u8],
        sender: &[u8],
        auth_proof: &[u8],
    ) -> Result<Digest32, String> {
        if sender.len() != 32 || auth_proof.len() != 32 {
            return Err("invalid BFT settlement auth length".to_string());
        }
        let expected = domain_digest_256(
            b"VRNM_TESTNET_BFT_SETTLEMENT_AUTH_V1",
            &[&self.secret_key, sender, tx_bytes],
        );
        let mut proof_arr = [0u8; 32];
        proof_arr.copy_from_slice(auth_proof);
        if !ct_eq_32(&expected, &proof_arr) {
            return Err("BFT settlement auth MAC mismatch".to_string());
        }
        Ok(domain_digest_256(
            b"VRNM_TESTNET_BFT_NULLIFIER_V1",
            &[sender, tx_bytes],
        ))
    }
}

/// H-22: Staged verified HTTP PoP submission held until epoch quorum so batch directed-Sattolo
/// collision attribution executes before mutating `pop_replay_registry` or `tokenomics`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Clone)]
struct StagedHttpPopSubmission {
    validator_id: u64,
    epoch: u64,
    commitment: PopCommitment,
    proof: PopProof,
    peer_receipt: BilateralDeliveryReceipt,
    verified_receipt: PopVerificationReceipt,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl StagedHttpPopSubmission {
    fn encode_to(&self, out: &mut Vec<u8>) {
        let put_qkd = |buf: &mut Vec<u8>, q: &QkdTelemetry| {
            buf.extend_from_slice(&q.qber.to_bits().to_le_bytes());
            buf.extend_from_slice(&(q.sifted_bits as u64).to_le_bytes());
            buf.extend_from_slice(&q.signal_yield.to_bits().to_le_bytes());
            buf.extend_from_slice(&q.decoy_yield.to_bits().to_le_bytes());
            buf.extend_from_slice(&q.vacuum_yield.to_bits().to_le_bytes());
            buf.extend_from_slice(&q.decoy_yield_ratio.to_bits().to_le_bytes());
            buf.extend_from_slice(&q.single_photon_yield_lower_bound.to_bits().to_le_bytes());
        };
        out.extend_from_slice(&self.validator_id.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        // PopCommitment
        out.extend_from_slice(&self.commitment.validator_id.to_le_bytes());
        out.extend_from_slice(&self.commitment.epoch.to_le_bytes());
        out.extend_from_slice(&(self.commitment.pad_pages_mined as u32).to_le_bytes());
        out.extend_from_slice(&(self.commitment.beaver_triples_mined as u32).to_le_bytes());
        out.extend_from_slice(&(self.commitment.page_digests.len() as u32).to_le_bytes());
        for d in &self.commitment.page_digests {
            out.extend_from_slice(d);
        }
        out.extend_from_slice(&self.commitment.batch_commitment);
        out.extend_from_slice(&(self.commitment.beaver_triple_digests.len() as u32).to_le_bytes());
        for d in &self.commitment.beaver_triple_digests {
            out.extend_from_slice(d);
        }
        out.extend_from_slice(&self.commitment.beaver_commitment);
        // PopProof
        out.extend_from_slice(&self.proof.validator_id.to_le_bytes());
        out.extend_from_slice(&self.proof.epoch.to_le_bytes());
        out.extend_from_slice(&(self.proof.pad_pages_mined as u32).to_le_bytes());
        out.extend_from_slice(&(self.proof.beaver_triples_mined as u32).to_le_bytes());
        out.extend_from_slice(&(self.proof.audited_pad_index as u32).to_le_bytes());
        out.extend_from_slice(&(self.proof.audited_triple_index as u32).to_le_bytes());
        out.extend_from_slice(&(self.proof.audit_pad_sample.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.proof.audit_pad_sample);
        out.extend_from_slice(&(self.proof.audited_pad_samples.len() as u32).to_le_bytes());
        for (slot_idx, sample) in &self.proof.audited_pad_samples {
            out.extend_from_slice(&(*slot_idx as u32).to_le_bytes());
            out.extend_from_slice(&(sample.len() as u32).to_le_bytes());
            out.extend_from_slice(sample);
        }
        out.extend_from_slice(&self.proof.sacrificed_triple.a.to_le_bytes());
        out.extend_from_slice(&self.proof.sacrificed_triple.b.to_le_bytes());
        out.extend_from_slice(&self.proof.sacrificed_triple.c.to_le_bytes());
        out.extend_from_slice(&(self.proof.page_digests.len() as u32).to_le_bytes());
        for &d in &self.proof.page_digests {
            out.extend_from_slice(&d.to_le_bytes());
        }
        out.extend_from_slice(&self.proof.batch_commitment);
        out.extend_from_slice(&self.proof.sample_commitment_tag);
        out.extend_from_slice(&self.proof.challenged_slots_tag);
        put_qkd(out, &self.proof.qkd_telemetry);
        out.extend_from_slice(&self.proof.blocks_finalized.to_le_bytes());
        out.extend_from_slice(&self.proof.pss_refreshes_completed.to_le_bytes());
        // BilateralDeliveryReceipt
        out.extend_from_slice(&self.peer_receipt.provider_id.to_le_bytes());
        out.extend_from_slice(&self.peer_receipt.counterparty_id.to_le_bytes());
        out.extend_from_slice(&self.peer_receipt.epoch.to_le_bytes());
        out.extend_from_slice(&(self.peer_receipt.pad_pages_delivered as u32).to_le_bytes());
        out.extend_from_slice(&(self.peer_receipt.beaver_triples_delivered as u32).to_le_bytes());
        out.extend_from_slice(&self.peer_receipt.pages_commitment_root);
        out.extend_from_slice(&self.peer_receipt.beaver_commitment_root);
        put_qkd(out, &self.peer_receipt.observed_qkd);
        out.extend_from_slice(&self.peer_receipt.counterparty_mac);
        // PopVerificationReceipt
        out.extend_from_slice(&self.verified_receipt.validator_id.to_le_bytes());
        match self.verified_receipt.counterparty_id {
            Some(cp) => {
                out.push(1);
                out.extend_from_slice(&cp.to_le_bytes());
            }
            None => out.push(0),
        }
        out.extend_from_slice(&self.verified_receipt.epoch.to_le_bytes());
        out.extend_from_slice(&(self.verified_receipt.mined_pad_pages as u32).to_le_bytes());
        out.extend_from_slice(&(self.verified_receipt.usable_pad_pages as u32).to_le_bytes());
        out.extend_from_slice(&(self.verified_receipt.mined_beaver_triples as u32).to_le_bytes());
        out.extend_from_slice(&(self.verified_receipt.usable_beaver_triples as u32).to_le_bytes());
        let es = &self.verified_receipt.entropy_stats;
        out.extend_from_slice(&(es.sample_bytes as u32).to_le_bytes());
        out.extend_from_slice(&(es.total_bits as u32).to_le_bytes());
        out.extend_from_slice(&(es.ones_count as u32).to_le_bytes());
        out.extend_from_slice(&es.ones_ratio.to_bits().to_le_bytes());
        out.extend_from_slice(&es.monobit_z_score.to_bits().to_le_bytes());
        out.extend_from_slice(&(es.runs_count as u32).to_le_bytes());
        out.extend_from_slice(&es.expected_runs.to_bits().to_le_bytes());
        out.extend_from_slice(&es.runs_z_score.to_bits().to_le_bytes());
        out.extend_from_slice(&(es.unique_bytes as u32).to_le_bytes());
        out.extend_from_slice(&(es.non_zero_bytes as u32).to_le_bytes());
        put_qkd(out, &self.verified_receipt.qkd_telemetry);
        let ct = &self.verified_receipt.contribution;
        out.extend_from_slice(&ct.pad_pages_supplied.to_le_bytes());
        out.extend_from_slice(&ct.beaver_triples_contributed.to_le_bytes());
        out.extend_from_slice(&ct.blocks_finalized.to_le_bytes());
        out.extend_from_slice(&ct.pss_refreshes_completed.to_le_bytes());
        out.extend_from_slice(&self.verified_receipt.verified_commitment_tag);
    }

    fn decode_from(bytes: &[u8], off: &mut usize) -> Result<Self, String> {
        let rd_u32 = |o: &mut usize| -> Result<u32, String> {
            if *o + 4 > bytes.len() {
                return Err("HIGH-7: truncated staged PoP u32".into());
            }
            let v = u32::from_le_bytes(bytes[*o..*o + 4].try_into().unwrap());
            *o += 4;
            Ok(v)
        };
        let rd_u64 = |o: &mut usize| -> Result<u64, String> {
            if *o + 8 > bytes.len() {
                return Err("HIGH-7: truncated staged PoP u64".into());
            }
            let v = u64::from_le_bytes(bytes[*o..*o + 8].try_into().unwrap());
            *o += 8;
            Ok(v)
        };
        let rd_u128 = |o: &mut usize| -> Result<u128, String> {
            if *o + 16 > bytes.len() {
                return Err("HIGH-7: truncated staged PoP u128".into());
            }
            let v = u128::from_le_bytes(bytes[*o..*o + 16].try_into().unwrap());
            *o += 16;
            Ok(v)
        };
        let rd_16 = |o: &mut usize| -> Result<[u8; 16], String> {
            if *o + 16 > bytes.len() {
                return Err("HIGH-7: truncated staged PoP 16B".into());
            }
            let mut a = [0u8; 16];
            a.copy_from_slice(&bytes[*o..*o + 16]);
            *o += 16;
            Ok(a)
        };
        let rd_32 = |o: &mut usize| -> Result<[u8; 32], String> {
            if *o + 32 > bytes.len() {
                return Err("HIGH-7: truncated staged PoP 32B".into());
            }
            let mut a = [0u8; 32];
            a.copy_from_slice(&bytes[*o..*o + 32]);
            *o += 32;
            Ok(a)
        };
        let rd_qkd = |o: &mut usize| -> Result<QkdTelemetry, String> {
            Ok(QkdTelemetry {
                qber: f64::from_bits(rd_u64(o)?),
                sifted_bits: rd_u64(o)? as usize,
                signal_yield: f64::from_bits(rd_u64(o)?),
                decoy_yield: f64::from_bits(rd_u64(o)?),
                vacuum_yield: f64::from_bits(rd_u64(o)?),
                decoy_yield_ratio: f64::from_bits(rd_u64(o)?),
                single_photon_yield_lower_bound: f64::from_bits(rd_u64(o)?),
            })
        };

        let validator_id = rd_u64(off)?;
        let epoch = rd_u64(off)?;
        let c_vid = rd_u64(off)?;
        let c_ep = rd_u64(off)?;
        let c_pages = rd_u32(off)? as usize;
        let c_triples = rd_u32(off)? as usize;
        let pd_cnt = rd_u32(off)? as usize;
        if pd_cnt > MAX_POP_PAD_PAGES {
            return Err("HIGH-7: staged PoP page_digests exceeds cap".into());
        }
        let mut page_digests = Vec::with_capacity(pd_cnt);
        for _ in 0..pd_cnt {
            page_digests.push(rd_32(off)?);
        }
        let batch_commitment = rd_32(off)?;
        let bd_cnt = rd_u32(off)? as usize;
        if bd_cnt > MAX_POP_BEAVER_TRIPLES {
            return Err("HIGH-7: staged PoP beaver_triple_digests exceeds cap".into());
        }
        let mut beaver_triple_digests = Vec::with_capacity(bd_cnt);
        for _ in 0..bd_cnt {
            beaver_triple_digests.push(rd_32(off)?);
        }
        let beaver_commitment = rd_32(off)?;
        let commitment = PopCommitment {
            validator_id: c_vid,
            epoch: c_ep,
            pad_pages_mined: c_pages,
            beaver_triples_mined: c_triples,
            page_digests,
            batch_commitment,
            beaver_triple_digests,
            beaver_commitment,
        };

        let p_vid = rd_u64(off)?;
        let p_ep = rd_u64(off)?;
        let p_pages = rd_u32(off)? as usize;
        let p_triples = rd_u32(off)? as usize;
        let audited_pad_index = rd_u32(off)? as usize;
        let audited_triple_index = rd_u32(off)? as usize;
        let s_len = rd_u32(off)? as usize;
        if s_len > 4096 || *off + s_len > bytes.len() {
            return Err("HIGH-7: staged PoP audit_pad_sample invalid length".into());
        }
        let audit_pad_sample = bytes[*off..*off + s_len].to_vec();
        *off += s_len;
        let samples_cnt = rd_u32(off)? as usize;
        if samples_cnt > MAX_POP_PAD_PAGES {
            return Err("HIGH-7: staged PoP audited_pad_samples exceeds cap".into());
        }
        let mut audited_pad_samples = Vec::with_capacity(samples_cnt);
        for _ in 0..samples_cnt {
            let slot_idx = rd_u32(off)? as usize;
            let len = rd_u32(off)? as usize;
            if len > 4096 || *off + len > bytes.len() {
                return Err("HIGH-7: staged PoP sample invalid length".into());
            }
            let sample = bytes[*off..*off + len].to_vec();
            *off += len;
            audited_pad_samples.push((slot_idx, sample));
        }
        let sacrificed_triple = BeaverTriple {
            a: rd_u128(off)?,
            b: rd_u128(off)?,
            c: rd_u128(off)?,
        };
        let cw_cnt = rd_u32(off)? as usize;
        if cw_cnt > MAX_POP_PAD_PAGES {
            return Err("HIGH-7: staged PoP proof page_digests exceeds cap".into());
        }
        let mut proof_page_digests = Vec::with_capacity(cw_cnt);
        for _ in 0..cw_cnt {
            proof_page_digests.push(rd_u128(off)?);
        }
        let proof = PopProof {
            validator_id: p_vid,
            epoch: p_ep,
            pad_pages_mined: p_pages,
            beaver_triples_mined: p_triples,
            audited_pad_index,
            audited_triple_index,
            audit_pad_sample,
            audited_pad_samples,
            sacrificed_triple,
            page_digests: proof_page_digests,
            batch_commitment: rd_16(off)?,
            sample_commitment_tag: rd_16(off)?,
            challenged_slots_tag: rd_16(off)?,
            qkd_telemetry: rd_qkd(off)?,
            blocks_finalized: rd_u64(off)?,
            pss_refreshes_completed: rd_u64(off)?,
        };

        let peer_receipt = BilateralDeliveryReceipt {
            provider_id: rd_u64(off)?,
            counterparty_id: rd_u64(off)?,
            epoch: rd_u64(off)?,
            pad_pages_delivered: rd_u32(off)? as usize,
            beaver_triples_delivered: rd_u32(off)? as usize,
            pages_commitment_root: rd_32(off)?,
            beaver_commitment_root: rd_32(off)?,
            observed_qkd: rd_qkd(off)?,
            counterparty_mac: rd_16(off)?,
        };

        let vr_vid = rd_u64(off)?;
        if *off >= bytes.len() {
            return Err("HIGH-7: truncated staged PoP counterparty tag".into());
        }
        let has_cp = bytes[*off];
        *off += 1;
        let vr_cp = match has_cp {
            0 => None,
            1 => Some(rd_u64(off)?),
            _ => return Err("HIGH-7: invalid staged PoP counterparty tag".into()),
        };
        let vr_ep = rd_u64(off)?;
        let mined_pad_pages = rd_u32(off)? as usize;
        let usable_pad_pages = rd_u32(off)? as usize;
        let mined_beaver_triples = rd_u32(off)? as usize;
        let usable_beaver_triples = rd_u32(off)? as usize;
        let entropy_stats = EntropyAuditStats {
            sample_bytes: rd_u32(off)? as usize,
            total_bits: rd_u32(off)? as usize,
            ones_count: rd_u32(off)? as usize,
            ones_ratio: f64::from_bits(rd_u64(off)?),
            monobit_z_score: f64::from_bits(rd_u64(off)?),
            runs_count: rd_u32(off)? as usize,
            expected_runs: f64::from_bits(rd_u64(off)?),
            runs_z_score: f64::from_bits(rd_u64(off)?),
            unique_bytes: rd_u32(off)? as usize,
            non_zero_bytes: rd_u32(off)? as usize,
        };
        let vr_qkd = rd_qkd(off)?;
        let contribution = EpochContribution {
            pad_pages_supplied: rd_u64(off)?,
            beaver_triples_contributed: rd_u64(off)?,
            blocks_finalized: rd_u64(off)?,
            pss_refreshes_completed: rd_u64(off)?,
        };
        let verified_commitment_tag = rd_16(off)?;
        let verified_receipt = PopVerificationReceipt {
            validator_id: vr_vid,
            counterparty_id: vr_cp,
            epoch: vr_ep,
            mined_pad_pages,
            usable_pad_pages,
            mined_beaver_triples,
            usable_beaver_triples,
            entropy_stats,
            qkd_telemetry: vr_qkd,
            contribution,
            verified_commitment_tag,
        };

        Ok(Self {
            validator_id,
            epoch,
            commitment,
            proof,
            peer_receipt,
            verified_receipt,
        })
    }
}

/// Pre-mutation rollback checkpoint captured when on-disk persistence is active (`H-15`, `M-16`, `M-17`, `H-13`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
struct TestnetRollbackCheckpoint {
    snapshot: PersistedChainSnapshot,
    aux_bytes: Vec<u8>,
    faucet_treasury_remaining_vern: u64,
    current_epoch_beacon: Option<(u64, u128)>,
    pending_pop_commits:
        BTreeMap<u64, (u64, u128, u128, u64, PopCommitment, PopChallenge, PeerReceiptKey)>,
    epoch_pop_verified_validators: BTreeSet<u64>,
    epoch_pop_payout_targets: BTreeMap<u64, (String, VernamAddress)>,
    staged_epoch_pop_submissions: BTreeMap<u64, StagedHttpPopSubmission>,
    cosigned_pop_sessions: BTreeSet<(u64, u64)>,
    bft_spent_nullifiers: BTreeSet<Digest32>,
    bft_heights: Vec<u64>,
    bft_treasury_balance: u64,
    recent_public_miners: VecDeque<(String, u64)>,
    last_public_mining_ts: u64,
}

/// Live state for a Vernam (`VRNM`) testnet node holding all information-theoretically secure
/// engines inside an `Arc<Mutex<TestnetState>>`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub struct TestnetState {
    pub config: TestnetConfig,
    /// Live 4-validator 2-phase BFT Express Lane cluster (`V0..V3`).
    pub bft: BftCluster,
    /// Keyed per-instance BFT settlement authenticator (`HIGH-14`).
    bft_settlement_auth: KeyedBftSettlementAuth,
    /// Nullifiers consumed inside `BftCluster::propose_and_finalize_authenticated_batch`.
    bft_spent_nullifiers: BTreeSet<Digest32>,
    /// Live Sharded IT-MPC Shielded Lane ledger.
    pub shielded_ledger: ShardedPrivateLedger,
    /// Auto-refilling offline Beaver multiplication triple pool.
    pub beaver_pool: BeaverPool,
    /// Live BB84 + Decoy-State QKD telemetry channel.
    pub qkd_channel: Bb84Channel<OsEntropySource>,
    /// Live 21M-cap Proof-of-Pad tokenomics & 80/20 pad-burn fee engine.
    pub tokenomics: TokenomicsEngine,
    /// Persistent cross-epoch & cross-validator PoP anti-replay registry.
    pub pop_replay_registry: PopReplayRegistry,
    /// Live Proof-of-Personhood Web-of-Trust registry (1-human = 1-vote).
    pub wot_registry: WebOfTrustRegistry,
    /// Per-account single-use Carter-Wegman authentication key book (`F_(2^127 - 1)`).
    pub auth_keys: AccountAuthKeyBook,
    /// Pending remote PoP commit/challenge sessions keyed by `validator_id`:
    /// `(epoch, pairing_gamma, challenge_beacon_gamma, expected_counterparty, commitment, challenge, peer_key)` (C-14).
    pub pending_pop_commits:
        BTreeMap<u64, (u64, u128, u128, u64, PopCommitment, PopChallenge, PeerReceiptKey)>,
    /// Remaining faucet treasury budget in `vern`, initialized strictly from genesis supply
    /// minted inside `TokenomicsEngine` and decremented by BOTH Express and Shielded faucet mints.
    pub faucet_treasury_remaining_vern: u64,
    /// Cached canonical epoch beacon `(epoch, beacon_gamma)` for active remote PoP sessions.
    current_epoch_beacon: Option<(u64, u128)>,
    /// Verified validator IDs that have submitted valid bilateral PoP proofs in the active epoch (`H-16`).
    /// Epoch settlement fires strictly once quorum (`(2 * eligible) / 3 + 1`) is reached.
    epoch_pop_verified_validators: BTreeSet<u64>,
    /// Deferred Bech32m payout destinations recorded for verified PoP validators awaiting epoch quorum (`H-16`, `M-17`).
    epoch_pop_payout_targets: BTreeMap<u64, (String, VernamAddress)>,
    /// H-22: Staged verified HTTP PoP submissions awaiting epoch quorum for batch Sattolo attribution.
    staged_epoch_pop_submissions: BTreeMap<u64, StagedHttpPopSubmission>,
    /// Sessions `(validator_id, epoch)` that have already invoked devnet `/pop/cosign` once (`H-13`).
    cosigned_pop_sessions: BTreeSet<(u64, u64)>,
    /// Pre-provisioned single-use pairwise counterparty `PeerReceiptKey` queues keyed by
    /// `(provider_id, counterparty_id)` (`L-05`, `H-13`). Each key is popped and burned on first use.
    registered_peer_receipt_keys: BTreeMap<(u64, u64), VecDeque<PeerReceiptKey>>,
    /// Monotonic counter of settled Express transactions.
    pub express_txs: u64,
    /// Monotonic counter of settled Shielded IT-MPC transactions.
    pub shielded_txs: u64,
    /// Monotonic counter of finalized 2-phase BFT blocks.
    pub blocks_finalized: u64,
    /// Most recently observed BB84 Quantum Bit Error Rate.
    pub last_qber: f64,
    /// Monotonic unique OTP page ID counter for Express transactions.
    pub next_page_id: u64,
    /// Capped ring buffer of the most recent [`MAX_RECENT_EVENTS`] explorer events.
    pub recent_events: Vec<String>,
    /// Per-sender monotonic nonce table for Express transactions.
    sender_nonces: BTreeMap<u32, u64>,
    /// External P2P nodes discovered via `POST /p2p/announce`: `normalized_addr -> ExternalPeerRecord` (M-23).
    external_peers: BTreeMap<String, ExternalPeerRecord>,
    /// Operator-configured peers persist across failed probes. Public announcements cannot add to this set.
    mining_peers: BTreeSet<String>,
    mining_history: mining_history::MiningHistory,
    /// Optional crash-safe on-disk Carter-Wegman authenticated snapshot/WAL store.
    store: Option<CrashSafeChainStore>,
    /// Authoritative Ring 2 sealed [`vernam_persist::DurableKernel`] backing guard (`CRIT-01`).
    durable_kernel: Option<crate::storage::LiveDurableKernelGuard>,
    /// Base block height restored from disk so BFT height indices start cleanly on restart.
    restored_blocks_base: u64,
    /// When `true`, enforces production decentralized hardening: disables custodial server-side
    /// keygen, devnet `/faucet`, unauthenticated `/epoch/refresh`, and requires signed validator
    /// identity on `/pop/commit` & `/pop/submit` (never leaking `peer_key_r`/`peer_key_s`).
    pub hardened_mode: bool,
    /// Whether the devnet `/faucet` endpoint is enabled (`false` in `hardened_mode`).
    pub allow_dev_faucet: bool,
    /// Whether the manual devnet `/epoch/refresh` endpoint is enabled (`false` in `hardened_mode`).
    pub allow_dev_epoch_refresh: bool,
    /// Registered validator public keys for authenticated PoP & fraud proof verification.
    pub validator_auth_registry: ValidatorAuthRegistry,
    /// `true` when operator-supplied validator public keys were explicitly installed (`--validator-keys`);
    /// `false` when using deterministic devnet genesis keys (C-13).
    pub validator_keys_explicit: bool,
    /// Client-side finality lock & 99.9%-adversary Emergency Safety Freeze guard.
    pub finality_guard: FinalityGuard,
    /// Public per-account OTS/USS auth commitments persisted in v2 snapshots (zero secrets).
    pub auth_commitments: BTreeMap<u32, PersistedAuthCommitment>,
    /// Persisted spent transaction auth nullifiers preventing post-restart replays (strictly Path A).
    pub spent_nullifiers: BTreeMap<Digest32, u64>,
    /// Disjoint replay-protection namespace for legacy Path B `POST /tx/signed` transfers (`H-4`).
    spent_legacy_path_b_nullifiers: BTreeMap<Digest32, u64>,
    /// Split-verifier P=NP-proof IT USS shares received via `POST /uss/share`.
    pub uss_shares: BTreeMap<String, Vec<String>>,
    /// Real cryptographic spent-OTS leaf bitmap registry (`VernamAddress -> SpentLeafBitmap`).
    pub spent_leaf_registry: SpentLeafRegistry,
    /// Real per-verifier Pure-IT `UssVerifierKeyStore` (validator evaluation point `x = 1`).
    pub uss_verifier_store: UssVerifierKeyStore,
    /// Deterministic offline-address Express balances (`vrnm1...` / `tvrnm1...` -> vern).
    pub address_balances: BTreeMap<VernamAddress, u64>,
    /// Active network `chain_id` enforced on cryptographic `SignedTx` verification.
    pub chain_id: u64,
    /// Persisted verified equivocation records surviving node restarts.
    pub persisted_equivocations: Vec<PersistedEquivocationRecord>,
    /// Deduplication set of already-processed fraud proof IDs (bounded at 16,384, C-29).
    seen_fraud_proof_ids: BTreeSet<Digest32>,
    /// Clamped LWMA-1 network difficulty controller for Proof-of-Pad mining payouts.
    pub difficulty_controller: NetworkDifficultyController,
    /// Crash-safe journal of spent OTS leaves persisted in MAC-authenticated `aux_state.bin` (H-21).
    persisted_spent_leaves: Vec<(VernamAddress, u32, [u8; 32])>,
    /// Crash-safe journal of active installed Pure-IT USS shares persisted in `aux_state.bin` (H-21).
    persisted_uss_shares: BTreeMap<([u8; 32], u64), Vec<u8>>,
    /// Crash-safe set of burned USS slots persisted in `aux_state.bin` (H-21).
    persisted_burned_uss: BTreeSet<([u8; 32], u64)>,
    /// Anti-replay set of authenticated `/pop/commit` signing digests (C-02, persisted in `aux_state.bin`).
    used_pop_commit_digests: BTreeSet<[u8; 32]>,
    /// Anti-replay set of authenticated `/pop/submit` signing digests (C-02, persisted in `aux_state.bin`).
    used_pop_submit_digests: BTreeSet<[u8; 32]>,
    /// Current height of permissionless public LWMA-1 SHA3-256 CPU mining (persisted in `VTNAUX10`).
    pub public_mining_height: u64,
    /// Work digest of the previous accepted public mined block (`[0u8; 32]` at genesis, persisted in `VTNAUX10`).
    pub prev_work_hash: [u8; 32],
    /// Bounded sliding window (`<= 16` recent blocks) of `(payout_address, timestamp_secs)` for
    /// public mining anti-cartel enforcement and `vernam_public_mining_unique_miners_window`.
    pub recent_public_miners: VecDeque<(String, u64)>,
    /// CRIT-01: Anchored node startup unix timestamp used as monotonic genesis floor when `mtp == 0`.
    pub genesis_boot_ts: u64,
    /// CRIT-01: Monotonic timestamp of the most recently accepted public mining block.
    pub last_public_mining_ts: u64,
    /// Monotonic node startup instant used for `vernam_uptime_seconds` in `GET /metrics`.
    started_at: Instant,
    /// Peer misbehavior & backoff tracker respected by the background peer health probe loop.
    peer_ban_manager: PeerBanManager,
    /// High-throughput authenticated binary wave engine with WOTS+-delegated sessions,
    /// parallel AVX-512IFMA MAC verification, group-commit WAL, and keep-alive P2P replicator.
    pub wave_engine: WaveLedgerEngine,
    /// Most recent storage persistence error, if any (H-21: never silently swallow errors).
    pub last_persist_error: Option<String>,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl TestnetState {
    /// Initialize a fresh live Vernam testnet node state from `config`.
    pub fn new(config: TestnetConfig) -> Result<Self, String> {
        if config.num_buckets == 0 {
            return Err("num_buckets must be >= 1".to_string());
        }
        let shielded_capacity = config.num_buckets * DEFAULT_BUCKET_SIZE;
        if config.max_accounts == 0 || config.max_accounts > shielded_capacity {
            return Err(format!(
                "max_accounts ({}) must be in 1..={} (num_buckets * {})",
                config.max_accounts, shielded_capacity, DEFAULT_BUCKET_SIZE
            ));
        }

        // 0. Open optional crash-safe on-disk persistence store & load verified snapshot if present.
        let mut store = match config.data_dir.as_ref() {
            Some(dir) => {
                let opened = if let Ok(kek_hex) = std::env::var("VRNM_STORAGE_KEK") {
                    let raw = decode_hex_bytes(kek_hex.trim())
                        .filter(|b| b.len() == 32)
                        .ok_or_else(|| {
                            "HIGH-07: VRNM_STORAGE_KEK must be 64 hex characters (32 bytes)"
                                .to_string()
                        })?;
                    let mut kek = [0u8; 32];
                    kek.copy_from_slice(&raw);
                    let res = CrashSafeChainStore::open_with_kek(dir, &kek);
                    crate::field::zeroize_slice(&mut kek);
                    res
                } else {
                    CrashSafeChainStore::open(dir)
                };
                Some(opened.map_err(|e| {
                    format!("failed to open crash-safe chain store at {}: {e}", dir.display())
                })?)
            }
            None => None,
        };
        let (loaded_snapshot, loaded_wal, loaded_aux_opt, loaded_staged_aux_opt, loaded_snapshot_epoch) =
            if let Some(ref s) = store {
                let (snap, wal) = s
                    .load_latest()
                    .map_err(|e| format!("failed to verify on-disk chain snapshot: {e}"))?;
                let aux = s
                    .load_aux_blob("aux_state.bin")
                    .map_err(|e| format!("failed to verify on-disk aux_state.bin: {e}"))?;
                let staged = s
                    .load_aux_blob("aux_state.staged")
                    .map_err(|e| format!("failed to verify on-disk aux_state.staged: {e}"))?;
                (snap, wal, aux, staged, s.snapshot_epoch())
            } else {
                (None, Vec::new(), None, None, 0)
            };
        // M-19 & H-27: Resolve crash-atomic (chain.snap, aux_state.bin) pair.
        // If chain.snap is absent, aux_state.bin MUST also be absent (any uncommitted staged blob
        // from an interrupted genesis Phase-1 write is cleanly ignored).
        if loaded_snapshot.is_none() && loaded_aux_opt.is_some() {
            return Err(
                "M-19 persistence mismatch: aux_state.bin exists without companion chain.snap"
                    .to_string(),
            );
        }
        let resolved_aux_state: Option<DecodedTestnetAuxState> = if let Some(ref snap) = loaded_snapshot {
            let expected_blocks = snap.blocks_finalized;
            let expected_commit = compute_snapshot_aux_commitment(loaded_snapshot_epoch, snap);
            let matches_snap = |candidate: &DecodedTestnetAuxState| -> bool {
                candidate.bound_snapshot_epoch == loaded_snapshot_epoch
                    && candidate.bound_blocks_finalized == expected_blocks
                    && ct_eq_32(&candidate.bound_snapshot_commitment, &expected_commit)
            };
            match loaded_aux_opt {
                Some(ref aux_bytes) => {
                    let aux = decode_testnet_aux_state(aux_bytes)?;
                    if matches_snap(&aux) {
                        Some(aux)
                    } else if aux.bound_snapshot_epoch < loaded_snapshot_epoch {
                        // H-27: Check if a crash occurred strictly between Phase 2 (chain.snap
                        // rename) and Phase 3 (aux_state.bin promotion). Only promote if the
                        // MAC-verified staged blob cryptographically commits to this exact chain.snap!
                        if let Some(ref staged_bytes) = loaded_staged_aux_opt {
                            let staged = decode_testnet_aux_state(staged_bytes)?;
                            if matches_snap(&staged) {
                                if let Some(ref mut s) = store {
                                    s.save_aux_blob("aux_state.bin", staged_bytes).map_err(|e| {
                                        format!("failed to promote staged aux_state.bin on recovery: {e}")
                                    })?;
                                }
                                Some(staged)
                            } else {
                                return Err(format!(
                                    "M-19 persistence mismatch: aux_state.bin (epoch={}, blocks={}) does not match chain.snap (epoch={}, blocks={})",
                                    aux.bound_snapshot_epoch,
                                    aux.bound_blocks_finalized,
                                    loaded_snapshot_epoch,
                                    expected_blocks
                                ));
                            }
                        } else {
                            return Err(format!(
                                "M-19 persistence mismatch: aux_state.bin (epoch={}, blocks={}) does not match chain.snap (epoch={}, blocks={})",
                                aux.bound_snapshot_epoch,
                                aux.bound_blocks_finalized,
                                loaded_snapshot_epoch,
                                expected_blocks
                            ));
                        }
                    } else {
                        return Err(format!(
                            "M-19 persistence mismatch: aux_state.bin (epoch={}, blocks={}) does not match chain.snap (epoch={}, blocks={})",
                            aux.bound_snapshot_epoch,
                            aux.bound_blocks_finalized,
                            loaded_snapshot_epoch,
                            expected_blocks
                        ));
                    }
                }
                None => {
                    // H-27: On first-ever snapshot, if crash occurred between Phase 2 (chain.snap)
                    // and Phase 3 (aux_state.bin), promote MAC-verified matching aux_state.staged.
                    if let Some(ref staged_bytes) = loaded_staged_aux_opt {
                        let staged = decode_testnet_aux_state(staged_bytes)?;
                        if matches_snap(&staged) {
                            if let Some(ref mut s) = store {
                                s.save_aux_blob("aux_state.bin", staged_bytes).map_err(|e| {
                                    format!("failed to promote staged aux_state.bin on genesis recovery: {e}")
                                })?;
                            }
                            Some(staged)
                        } else {
                            return Err(
                                "M-19 persistence mismatch: chain.snap exists without companion aux_state.bin"
                                    .to_string(),
                            );
                        }
                    } else {
                        return Err(
                            "M-19 persistence mismatch: chain.snap exists without companion aux_state.bin"
                                .to_string(),
                        );
                    }
                }
            }
        } else {
            None
        };

        // 1. Initialize 4-validator Express BFT cluster with accounts 0..max_accounts + Treasury.
        let bft_config = BftConfig::default();
        let mut initial_balances = BTreeMap::new();
        for acct in 0..config.max_accounts as u32 {
            initial_balances.insert(acct, 0u64);
        }
        let mut restored_sender_nonces = BTreeMap::new();
        let mut total_restored_express = 0u64;
        if let Some(ref snap) = loaded_snapshot {
            for acc in &snap.express_accounts {
                if (acc.account_id as usize) < config.max_accounts {
                    initial_balances.insert(acc.account_id, acc.balance);
                    total_restored_express = total_restored_express.saturating_add(acc.balance);
                }
                if acc.nonce > 0 {
                    restored_sender_nonces.insert(acc.account_id, acc.nonce);
                }
            }
        }
        initial_balances.insert(
            TREASURY_ACCOUNT_ID,
            TREASURY_INITIAL_BALANCE.saturating_sub(total_restored_express),
        );

        let bft = BftCluster::new(
            bft_config,
            initial_balances,
            DEFAULT_BFT_SLOTS_PER_LINK,
            DEFAULT_BFT_MAX_HEIGHTS,
            DEFAULT_BFT_MAX_VIEWS,
        );

        // 2. Initialize Sharded IT-MPC Shielded Ledger + auto-refilling BeaverPool.
        let mut shielded_ledger = ShardedPrivateLedger::new_default(config.num_buckets)
            .map_err(|e| format!("failed to init ShardedPrivateLedger: {e}"))?;
        if let Some(ref snap) = loaded_snapshot {
            shielded_ledger.set_epoch(snap.pss_epoch);
            for slot in &snap.shielded_slots {
                shielded_ledger
                    .restore_slot_shares(slot.bucket_id as usize, slot.slot_id as usize, &slot.shares)
                    .map_err(|e| {
                        format!(
                            "failed to restore Shamir shares for bucket {} slot {}: {e}",
                            slot.bucket_id, slot.slot_id
                        )
                    })?;
            }
        }
        let beaver_pool = BeaverPool::new_3_of_4(INITIAL_BEAVER_POOL_SIZE);

        // 3. Initialize live BB84 + Decoy-State QKD channel and perform genesis link calibration.
        let mut qkd_channel = Bb84Channel::default_channel();
        let mut init_qkd = qkd_channel
            .exchange_key(32)
            .map_err(|e| format!("genesis BB84 QKD check failed: {e}"))?;
        let mut last_qber = init_qkd.qber;
        zeroize_slice(&mut init_qkd.alice_key);
        zeroize_slice(&mut init_qkd.bob_key);

        // 4. Initialize 21M-cap Proof-of-Pad TokenomicsEngine with 4 equal-bonded validators V0..V3.
        let mut tokenomics = TokenomicsEngine::with_defaults();
        tokenomics
            .mint_genesis_supply(GENESIS_FAUCET_TREASURY_VERN)
            .map_err(|e| format!("failed to mint genesis liquid supply: {e}"))?;
        for vid in 0..DEFAULT_NUM_VALIDATORS as u64 {
            tokenomics
                .register_genesis_validator(vid)
                .map_err(|e| format!("failed to register genesis validator V{vid}: {e}"))?;
        }

        // 5. Initialize Proof-of-Personhood Web-of-Trust registry (V0..V3, 1-human = 1-vote).
        let wot_registry = WebOfTrustRegistry::for_bft_config(&bft_config);

        let mut finality_guard = FinalityGuard::new(DEFAULT_NUM_VALIDATORS, DEFAULT_MAX_REORG_DEPTH)
            .map_err(|e| format!("failed to initialize FinalityGuard: {e}"))?;
        let mut restored_auth_commitments: BTreeMap<u32, PersistedAuthCommitment> = BTreeMap::new();
        let mut restored_spent_nullifiers: BTreeMap<Digest32, u64> = BTreeMap::new();
        let mut restored_equivocations: Vec<PersistedEquivocationRecord> = Vec::new();

        let (express_txs, shielded_txs, blocks_finalized, next_page_id, recent_events, restored_flag) =
            if let Some(snap) = loaded_snapshot {
                let q = f64::from_bits(snap.last_qber_bits);
                if q.is_finite() && (0.0..=1.0).contains(&q) {
                    last_qber = q;
                }
                for ac in snap.auth_commitments {
                    restored_auth_commitments.insert(ac.account_id, ac);
                }
                for sn in snap.spent_nullifiers {
                    restored_spent_nullifiers.insert(sn.nullifier, sn.height);
                }
                for cp in snap.finality_checkpoints {
                    finality_guard.restore_locked_checkpoint(SubjectiveCheckpoint {
                        height: cp.height,
                        header_hash: cp.header_hash,
                        state_root: cp.state_root,
                        validator_set_root: [0u8; 32],
                    });
                }
                restored_equivocations = snap.equivocation_records;
                let mut evs = snap.recent_events;
                if evs.len() > MAX_RECENT_EVENTS {
                    let excess = evs.len() - MAX_RECENT_EVENTS;
                    evs.drain(0..excess);
                }
                (
                    snap.express_txs,
                    snap.shielded_txs,
                    snap.blocks_finalized,
                    snap.next_page_id.max(1),
                    evs,
                    true,
                )
            } else {
                (0, 0, 0, 1, Vec::with_capacity(MAX_RECENT_EVENTS), false)
            };

        let mut restored_address_balances = BTreeMap::new();
        let mut restored_spent_leaves: Vec<(VernamAddress, u32, [u8; 32])> = Vec::new();
        let mut restored_uss_shares: BTreeMap<([u8; 32], u64), Vec<u8>> = BTreeMap::new();
        let mut restored_burned_uss: BTreeSet<([u8; 32], u64)> = BTreeSet::new();
        let mut restored_pop_replay = PopReplayRegistry::default();
        let mut restored_auth_keys = AccountAuthKeyBook::default();
        let mut restored_used_commit_digests: BTreeSet<[u8; 32]> = BTreeSet::new();
        let mut restored_used_submit_digests: BTreeSet<[u8; 32]> = BTreeSet::new();
        let mut restored_seen_fraud_proof_ids: BTreeSet<Digest32> = BTreeSet::new();
        let mut restored_legacy_path_b_nullifiers: BTreeMap<Digest32, u64> = BTreeMap::new();
        let mut restored_current_epoch_beacon: Option<(u64, u128)> = None;
        let mut restored_epoch_pop_verified: BTreeSet<u64> = BTreeSet::new();
        let mut restored_epoch_pop_payouts: BTreeMap<u64, (String, VernamAddress)> = BTreeMap::new();
        let mut restored_staged_epoch_pop_submissions: BTreeMap<u64, StagedHttpPopSubmission> =
            BTreeMap::new();
        let mut restored_cosigned_pop_sessions: BTreeSet<(u64, u64)> = BTreeSet::new();
        let mut restored_public_mining_height: u64 = 0;
        let mut restored_prev_work_hash: [u8; 32] = [0u8; 32];
        let mut spent_leaf_registry = SpentLeafRegistry::default();
        let mut uss_verifier_store =
            UssVerifierKeyStore::new(1).expect("valid verifier_x = 1 for TestnetState");
        let mut difficulty_controller = NetworkDifficultyController::testnet_default();

        // H-21, M-19, M-21 & H-27: Restore full MAC-authenticated auxiliary state (already
        // sequence + commitment verified against `chain.snap` above).
        if let Some(aux) = resolved_aux_state {
            tokenomics = aux.tokenomics;
            difficulty_controller = aux.difficulty_controller;
            if aux.safety_frozen || !aux.slashed_equivocators.is_empty() {
                finality_guard.restore_safety_freeze(
                    aux.slashed_equivocators,
                    aux.freeze_reason,
                    aux.safety_frozen,
                );
            }
            restored_address_balances = aux.address_balances;
            // CRIT-03: Restore canonical v2 `SpentLeafRegistry` (preserving `required_tiers`!) and
            // `UssVerifierKeyStore` (preserving `burned_slots` + `active_shares`!) so restarting
            // NEVER downgrades `HybridDual -> OtsHash` or un-burns spent USS slots!
            if let Some(ref reg_bytes) = aux.spent_leaf_registry_bytes {
                spent_leaf_registry = SpentLeafRegistry::from_bytes(reg_bytes)
                    .map_err(|e| format!("CRIT-03: failed to restore SpentLeafRegistry: {e}"))?;
            } else {
                for (addr, leaf_idx, tx_hash) in &aux.spent_leaves {
                    let _ = spent_leaf_registry.mark_spent(*addr, *leaf_idx, *tx_hash);
                }
            }
            restored_spent_leaves = aux.spent_leaves;
            if let Some(ref uss_bytes) = aux.uss_verifier_store_bytes {
                uss_verifier_store = UssVerifierKeyStore::from_bytes(uss_bytes)
                    .map_err(|e| format!("CRIT-03: failed to restore UssVerifierKeyStore: {e}"))?;
            } else {
                for ((acct_bytes, slot_id), share_raw) in &aux.uss_shares {
                    if !aux.burned_uss.contains(&(*acct_bytes, *slot_id))
                        && let Ok(share) = UssVerifierShare::from_bytes(share_raw)
                    {
                        let _ = uss_verifier_store.install_share(*acct_bytes, share);
                    }
                }
            }
            restored_uss_shares = aux.uss_shares;
            restored_burned_uss = aux.burned_uss;
            if let Some(reg) = aux.pop_replay_registry {
                restored_pop_replay = reg;
            }
            if let Some(ak) = aux.auth_keys {
                restored_auth_keys = ak;
            }
            restored_used_commit_digests = aux.used_pop_commit_digests;
            restored_used_submit_digests = aux.used_pop_submit_digests;
            restored_seen_fraud_proof_ids = aux.seen_fraud_proof_ids;
            restored_legacy_path_b_nullifiers = aux.spent_legacy_path_b_nullifiers;
            restored_current_epoch_beacon = aux.current_epoch_beacon;
            restored_epoch_pop_verified = aux.epoch_pop_verified_validators;
            restored_epoch_pop_payouts = aux.epoch_pop_payout_targets;
            restored_staged_epoch_pop_submissions = aux.staged_epoch_pop_submissions;
            restored_cosigned_pop_sessions = aux.cosigned_pop_sessions;
            restored_public_mining_height = aux.public_mining_height;
            restored_prev_work_hash = aux.prev_work_hash;
        }

        // H-21 & M-19: Complete WAL delta replay after the latest snapshot (balances, nonces,
        // tokenomics fee burns, shielded Shamir slots, faucet credits, and epoch updates).
        let mut bft = bft;
        let mut express_txs = express_txs;
        let mut shielded_txs = shielded_txs;
        let mut blocks_finalized = blocks_finalized;
        let mut next_page_id = next_page_id;
        for ev in &loaded_wal {
            match ev {
                crate::storage::WalDeltaEvent::ExpressTransfer {
                    sender,
                    recipient,
                    amount,
                    sender_nonce,
                    block_height,
                    next_page_id: ev_next_page_id,
                    fee_burned,
                } => {
                    let fee_total = if *fee_burned > 0 {
                        tokenomics
                            .config()
                            .fee_schedule
                            .breakdown(FeeLane::Express)
                            .total_fee
                    } else {
                        0
                    };
                    for v in &mut bft.validators {
                        let sb = v.ledger.balance_of(*sender);
                        if sb >= *amount {
                            let mut rem = sb - *amount;
                            let rb = v.ledger.balance_of(*recipient);
                            v.ledger
                                .balances
                                .insert(*recipient, rb.saturating_add(*amount));
                            if fee_total > 0 && rem >= fee_total {
                                rem -= fee_total;
                                let tb = v.ledger.balance_of(TREASURY_ACCOUNT_ID);
                                v.ledger
                                    .balances
                                    .insert(TREASURY_ACCOUNT_ID, tb.saturating_add(fee_total));
                            }
                            v.ledger.balances.insert(*sender, rem);
                        }
                    }
                    if *fee_burned > 0 {
                        let _ = tokenomics.collect_fee(FeeLane::Express);
                    }
                    let nonce_entry = restored_sender_nonces.entry(*sender).or_insert(0);
                    if *sender_nonce > *nonce_entry {
                        *nonce_entry = *sender_nonce;
                    }
                    next_page_id = next_page_id.max(*ev_next_page_id);
                    express_txs = express_txs.saturating_add(1);
                    blocks_finalized = blocks_finalized.saturating_add(1).max(*block_height);
                }
                crate::storage::WalDeltaEvent::FaucetCredit {
                    account_id,
                    express_amount,
                    block_height,
                    next_page_id: ev_next_page_id,
                    ..
                } => {
                    if *express_amount > 0 && (*account_id as usize) < config.max_accounts {
                        for v in &mut bft.validators {
                            let tb = v.ledger.balance_of(TREASURY_ACCOUNT_ID);
                            let debit = tb.min(*express_amount);
                            v.ledger
                                .balances
                                .insert(TREASURY_ACCOUNT_ID, tb.saturating_sub(debit));
                            let ab = v.ledger.balance_of(*account_id);
                            v.ledger
                                .balances
                                .insert(*account_id, ab.saturating_add(*express_amount));
                        }
                        total_restored_express =
                            total_restored_express.saturating_add(*express_amount);
                    }
                    next_page_id = next_page_id.max(*ev_next_page_id);
                    if let Some(bh) = block_height {
                        blocks_finalized = blocks_finalized.max(*bh);
                    }
                }
                crate::storage::WalDeltaEvent::ShieldedBucketUpdate {
                    pss_epoch,
                    slots,
                    fee_burned,
                    ..
                } => {
                    shielded_ledger.set_epoch(*pss_epoch);
                    for slot in slots {
                        shielded_ledger
                            .restore_slot_shares(
                                slot.bucket_id as usize,
                                slot.slot_id as usize,
                                &slot.shares,
                            )
                            .map_err(|e| {
                                format!(
                                    "M-19 WAL replay failed restoring shielded slot ({}, {}): {e}",
                                    slot.bucket_id, slot.slot_id
                                )
                            })?;
                    }
                    if *fee_burned > 0 {
                        let _ = tokenomics.collect_fee(FeeLane::Shielded);
                    }
                    shielded_txs = shielded_txs.saturating_add(1);
                }
                crate::storage::WalDeltaEvent::EpochSettled {
                    pss_epoch,
                    last_qber_bits,
                    ..
                } => {
                    shielded_ledger.set_epoch(*pss_epoch);
                    let q = f64::from_bits(*last_qber_bits);
                    if q.is_finite() && (0.0..=1.0).contains(&q) {
                        last_qber = q;
                    }
                }
            }
        }

        // Recompute restored shielded balances AFTER WAL replay so faucet accounting is exact.
        let mut total_restored_shielded = 0u64;
        if restored_flag || !loaded_wal.is_empty() {
            for acct in 0..config.max_accounts {
                if let Ok(bal) = shielded_ledger.reconstruct_balance(acct) {
                    let bal_u64 = u64::try_from(bal).unwrap_or(u64::MAX);
                    total_restored_shielded = total_restored_shielded.saturating_add(bal_u64);
                }
            }
        }
        // H-28: Include `address_balances` (e.g. PoP Bech32m payouts) when computing remaining
        // faucet treasury on restart, AND cap at `GENESIS_FAUCET_TREASURY_VERN - total_restored_faucet`
        // so PoP payouts are NEVER double-counted back into faucet supply!
        let total_restored_faucet = total_restored_express.saturating_add(total_restored_shielded);
        let total_restored_address_balances: u64 = restored_address_balances
            .values()
            .copied()
            .fold(0u64, u64::saturating_add);
        let total_restored_user_liquid =
            total_restored_faucet.saturating_add(total_restored_address_balances);
        let faucet_treasury_remaining_vern = tokenomics
            .liquid_supply()
            .saturating_sub(total_restored_user_liquid)
            .min(GENESIS_FAUCET_TREASURY_VERN.saturating_sub(total_restored_faucet));

        // C-13: Auto-bootstrap deterministic devnet genesis validator public keys (V0..V3)
        // so TestnetState NEVER starts with an empty ValidatorAuthRegistry!
        // Production `--hardened` startup replaces these with explicit operator keys via
        // `set_validator_pubkeys` and fails closed if none were provided.
        let mut validator_auth_registry = ValidatorAuthRegistry::new();
        for pk in devnet_genesis_validator_pubkeys(DEFAULT_NUM_VALIDATORS) {
            validator_auth_registry.register_public_key(pk);
        }

        // CRIT-01 & CRIT-02: Never use hardcoded zero-entropy `b"TESTNETK"` seeds! Load or
        // atomically create a persistent OS-random `0600` keyfile inside `dir`.
        let mut durable_kernel = match config.data_dir.as_ref() {
            Some(dir) => Some(
                crate::storage::LiveDurableKernelGuard::open_or_genesis_local_devnet(
                    dir,
                    Network::Testnet.chain_id(),
                    &[],
                )?,
            ),
            None => None,
        };
        // M-15: Propagate restored `aux.safety_frozen` onto Ring 2 `DurableKernel` on boot so
        // cross-ring Emergency Safety Freeze durability is invariant across restarts!
        if finality_guard.is_safety_frozen()
            && let Some(ref mut dk) = durable_kernel
            && !dk.is_frozen()
        {
            let reason = finality_guard
                .freeze_status()
                .reason
                .unwrap_or_else(|| "M-15: restored TestnetState Emergency Safety Freeze".to_string());
            dk.latch_safety_freeze(&reason)?;
        }

        let bft_settlement_auth = KeyedBftSettlementAuth::new_random();
        for acct in 0..config.max_accounts {
            let mut owner_key = bft_settlement_auth.shielded_owner_key_for_sender(acct);
            shielded_ledger
                .register_account_auth_key(acct, owner_key)
                .map_err(|e| {
                    format!("failed to register shielded ownership key for account #{acct}: {e}")
                })?;
            zeroize_slice(&mut owner_key);
        }

        let mut state = Self {
            config,
            bft,
            bft_settlement_auth,
            bft_spent_nullifiers: BTreeSet::new(),
            shielded_ledger,
            beaver_pool,
            qkd_channel,
            tokenomics,
            pop_replay_registry: restored_pop_replay,
            wot_registry,
            auth_keys: restored_auth_keys,
            pending_pop_commits: BTreeMap::new(),
            faucet_treasury_remaining_vern,
            current_epoch_beacon: restored_current_epoch_beacon,
            epoch_pop_verified_validators: restored_epoch_pop_verified,
            epoch_pop_payout_targets: restored_epoch_pop_payouts,
            staged_epoch_pop_submissions: restored_staged_epoch_pop_submissions,
            cosigned_pop_sessions: restored_cosigned_pop_sessions,
            registered_peer_receipt_keys: BTreeMap::new(),
            express_txs,
            shielded_txs,
            blocks_finalized,
            last_qber,
            next_page_id,
            recent_events,
            sender_nonces: restored_sender_nonces,
            external_peers: BTreeMap::new(),
            mining_peers: BTreeSet::new(),
            mining_history: mining_history::MiningHistory::default(),
            store,
            durable_kernel,
            restored_blocks_base: blocks_finalized,
            hardened_mode: false,
            allow_dev_faucet: true,
            allow_dev_epoch_refresh: true,
            validator_auth_registry,
            validator_keys_explicit: false,
            finality_guard,
            auth_commitments: restored_auth_commitments,
            spent_nullifiers: restored_spent_nullifiers,
            spent_legacy_path_b_nullifiers: restored_legacy_path_b_nullifiers,
            uss_shares: BTreeMap::new(),
            spent_leaf_registry,
            uss_verifier_store,
            address_balances: restored_address_balances,
            chain_id: Network::Testnet.chain_id(),
            persisted_equivocations: restored_equivocations,
            seen_fraud_proof_ids: restored_seen_fraud_proof_ids,
            difficulty_controller,
            persisted_spent_leaves: restored_spent_leaves,
            persisted_uss_shares: restored_uss_shares,
            persisted_burned_uss: restored_burned_uss,
            used_pop_commit_digests: restored_used_commit_digests,
            used_pop_submit_digests: restored_used_submit_digests,
            public_mining_height: restored_public_mining_height,
            prev_work_hash: restored_prev_work_hash,
            recent_public_miners: VecDeque::with_capacity(PUBLIC_MINING_ANTI_CARTEL_WINDOW),
            genesis_boot_ts: now_unix_secs(),
            last_public_mining_ts: 0,
            started_at: Instant::now(),
            peer_ban_manager: PeerBanManager::new(
                DEFAULT_BAN_THRESHOLD,
                DEFAULT_BAN_DURATION_SECS,
                true,
            ),
            wave_engine: WaveLedgerEngine::new(),
            last_persist_error: None,
        };

        if let Some(ref dir) = state.config.data_dir.clone() {
            let cur_epoch = state.tokenomics.current_epoch();
            let cid = state.chain_id;
            match state.wave_engine.enable_wal(
                dir,
                cid,
                cur_epoch,
                &mut state.spent_leaf_registry,
                &state.uss_verifier_store,
            ) {
                Ok(replayed_txs) => {
                    if replayed_txs > 0 {
                        state.express_txs = state.express_txs.max(replayed_txs);
                        state.blocks_finalized =
                            state.blocks_finalized.max(state.wave_engine.wave_height);
                    }
                }
                Err(e) => {
                    return Err(format!("failed to open/replay wave group-commit WAL: {e}"));
                }
            }
        }

        if restored_flag {
            state.push_event(format!(
                "RECOVERED: restored crash-safe snapshot (height={}, express_txs={}, shielded_txs={}, pss_epoch={})",
                state.blocks_finalized,
                state.express_txs,
                state.shielded_txs,
                state.shielded_ledger.epoch()
            ));
        } else {
            state.push_event(format!(
                "GENESIS: 4-validator BFT (V0..V3), {} shielded buckets ({} accounts), BB84 QBER={:.4}%",
                state.config.num_buckets,
                state.shielded_ledger.total_accounts(),
                state.last_qber * 100.0
            ));
            state.persist_snapshot();
        }

        state.restore_mining_history();
        Ok(state)
    }

    /// Export a complete crash-safe snapshot of live Express, Shielded Shamir, and Tokenomics state.
    pub fn export_snapshot(&self) -> PersistedChainSnapshot {
        let mut express_accounts = Vec::with_capacity(self.config.max_accounts + 1);
        for acct in 0..self.config.max_accounts as u32 {
            let balance = self.bft.validators[0].ledger.balance_of(acct);
            let nonce = self.sender_nonces.get(&acct).copied().unwrap_or(0);
            if balance > 0 || nonce > 0 {
                express_accounts.push(PersistedExpressAccount {
                    account_id: acct,
                    balance,
                    nonce,
                });
            }
        }
        // M-16: Always include TREASURY_ACCOUNT_ID whenever its balance OR nonce is non-zero
        // so restore_rollback_checkpoint never wipes Treasury to 0 before the first faucet drip.
        let treasury_bal = self.bft.validators[0].ledger.balance_of(TREASURY_ACCOUNT_ID);
        let treasury_nonce = self
            .sender_nonces
            .get(&TREASURY_ACCOUNT_ID)
            .copied()
            .unwrap_or(0);
        if treasury_bal > 0 || treasury_nonce > 0 {
            express_accounts.push(PersistedExpressAccount {
                account_id: TREASURY_ACCOUNT_ID,
                balance: treasury_bal,
                nonce: treasury_nonce,
            });
        }

        let num_buckets = self.shielded_ledger.num_buckets();
        let bucket_size = self.shielded_ledger.bucket_size();
        let mut shielded_slots = Vec::with_capacity(num_buckets * bucket_size);
        for b in 0..num_buckets {
            if let Ok(bucket) = self.shielded_ledger.bucket_shares(b) {
                for (s, shares) in bucket.iter().enumerate() {
                    shielded_slots.push(PersistedShieldedSlot {
                        bucket_id: b as u32,
                        slot_id: s as u32,
                        shares: shares.clone(),
                    });
                }
            }
        }

        let mut vault_ids: BTreeSet<u64> =
            self.bft.validators.iter().map(|v| v.id as u64).collect();
        for vid in self.active_committee_validator_ids() {
            vault_ids.insert(vid);
        }
        let mut validators = Vec::with_capacity(vault_ids.len());
        for vid in vault_ids {
            if let Some(vault) = self.tokenomics.vault(vid) {
                let status_code = match vault.status {
                    ValidatorStatus::Active => 0,
                    ValidatorStatus::Offline => 1,
                    ValidatorStatus::Jailed => 2,
                    ValidatorStatus::Ejected => 3,
                    ValidatorStatus::Probation => 4,
                };
                validators.push(PersistedValidatorVault {
                    validator_id: vid,
                    bond: vault.bond,
                    reward_balance: vault.reward_balance,
                    status_code,
                    missed_epochs: 0,
                });
            }
        }

        let auth_commitments: Vec<PersistedAuthCommitment> =
            self.auth_commitments.values().cloned().collect();
        let spent_nullifiers: Vec<PersistedSpentNullifier> = self
            .spent_nullifiers
            .iter()
            .map(|(&nullifier, &height)| PersistedSpentNullifier { nullifier, height })
            .collect();
        let finality_checkpoints: Vec<PersistedFinalityCheckpoint> = self
            .finality_guard
            .checkpoints()
            .values()
            .map(|cp| PersistedFinalityCheckpoint {
                height: cp.height,
                header_hash: cp.header_hash,
                state_root: cp.state_root,
            })
            .collect();
        let equivocation_records = self.persisted_equivocations.clone();

        PersistedChainSnapshot {
            version: SNAPSHOT_FORMAT_VERSION,
            blocks_finalized: self.blocks_finalized,
            express_txs: self.express_txs,
            shielded_txs: self.shielded_txs,
            pss_epoch: self.shielded_ledger.epoch(),
            tokenomics_epoch: self.tokenomics.current_epoch(),
            circulating_supply: self.tokenomics.circulating_supply(),
            total_burned: self.tokenomics.total_burned(),
            total_fees_collected: 0,
            next_page_id: self.next_page_id,
            last_qber_bits: self.last_qber.to_bits(),
            express_accounts,
            shielded_slots,
            validators,
            recent_events: self.recent_events.clone(),
            auth_commitments,
            spent_nullifiers,
            finality_checkpoints,
            equivocation_records,
        }
    }

    /// Return the sorted active committee validator IDs (`M-18`): uses explicit operator keys
    /// installed via `set_validator_pubkeys` when present, otherwise the local BFT validators.
    pub fn active_committee_validator_ids(&self) -> Vec<u64> {
        if self.validator_keys_explicit && !self.validator_auth_registry.ots_keys.is_empty() {
            self.validator_auth_registry.ots_keys.keys().copied().collect()
        } else {
            self.bft.validators.iter().map(|v| v.id as u64).collect()
        }
    }

    /// Replace the validator public-key registry with explicit operator-provided keys (`C-13`, `H-30`, `H-31`, `L-06`, `M-18`).
    pub fn set_validator_pubkeys(&mut self, keys: Vec<HashOtsPublicKey>) -> Result<(), String> {
        if keys.is_empty() {
            return Err("validator public key registry must not be empty".to_string());
        }
        if self.hardened_mode {
            for pk in &keys {
                if is_devnet_genesis_validator_pubkey(pk) {
                    return Err(format!(
                        "H-31: hardened mode forbids publicly derivable devnet genesis validator key for validator_id {}",
                        pk.validator_id
                    ));
                }
            }
        }
        let mut reg = ValidatorAuthRegistry::new();
        for pk in keys {
            reg.register_public_key(pk);
        }
        let committee_ids: BTreeSet<u64> = reg.ots_keys.keys().copied().collect();
        if self.hardened_mode && committee_ids.len() < 4 {
            return Err(format!(
                "L-06: hardened mode requires >= 4 distinct validator public keys (got {})",
                committee_ids.len()
            ));
        }
        // M-18: Synchronize tokenomics validator vaults for every explicit committee member so
        // /pop/commit, /pop/submit, /tx/signed, and /fraud/submit never see missing vaults for
        // committees with N > 4 or non-0..4 validator IDs!
        let mut newly_registered = Vec::new();
        for &vid in &committee_ids {
            if self.tokenomics.vault(vid).is_none() {
                if let Err(e) = self.tokenomics.register_genesis_validator(vid) {
                    let req_bond = self.tokenomics.config().required_bond;
                    if self.tokenomics.register_validator(vid, req_bond).is_err() {
                        return Err(format!(
                            "M-18: failed to synchronize tokenomics vault for validator_id {vid}: {e}"
                        ));
                    }
                }
                newly_registered.push(vid);
            }
        }
        let _ = newly_registered;
        // H-30: Resize FinalityGuard to the actual committee size whenever N >= 4 so BFT quorum
        // (2f + 1) and safety-freeze threshold (>f) match the configured validator set!
        if committee_ids.len() >= 4 {
            let old_checkpoints: Vec<SubjectiveCheckpoint> =
                self.finality_guard.checkpoints().values().cloned().collect();
            let old_freeze = self.finality_guard.freeze_status();
            let mut resized = FinalityGuard::new(committee_ids.len(), DEFAULT_MAX_REORG_DEPTH)
                .map_err(|e| format!("H-30: failed to resize FinalityGuard to N={}: {e}", committee_ids.len()))?;
            resized.set_chain_id(self.chain_id);
            resized.set_active_committee(committee_ids);
            for cp in old_checkpoints {
                resized.restore_locked_checkpoint(cp);
            }
            if old_freeze.frozen || !old_freeze.slashed_equivocators.is_empty() {
                resized.restore_safety_freeze(
                    old_freeze.slashed_equivocators,
                    old_freeze.reason,
                    old_freeze.frozen,
                );
            }
            self.finality_guard = resized;
        } else {
            self.finality_guard.set_active_committee(committee_ids);
        }
        self.validator_auth_registry = reg;
        self.validator_keys_explicit = true;
        Ok(())
    }

    /// Pre-provision a single-use pairwise counterparty `PeerReceiptKey` for
    /// `(provider_id, counterparty_id)` (`L-05`, `H-13`). Each key is popped and burned on first
    /// `/pop/commit` use so Carter-Wegman `(r, s)` is never reused across epochs.
    pub fn register_pop_peer_receipt_key(
        &mut self,
        provider_id: u64,
        counterparty_id: u64,
        key: PeerReceiptKey,
    ) {
        self.registered_peer_receipt_keys
            .entry((provider_id, counterparty_id))
            .or_default()
            .push_back(key);
    }

    /// Pre-provision a batch of single-use pairwise `PeerReceiptKey`s for
    /// `(provider_id, counterparty_id)` (`H-13`).
    pub fn register_pop_peer_receipt_keys(
        &mut self,
        provider_id: u64,
        counterparty_id: u64,
        keys: impl IntoIterator<Item = PeerReceiptKey>,
    ) {
        let q = self
            .registered_peer_receipt_keys
            .entry((provider_id, counterparty_id))
            .or_default();
        for k in keys {
            q.push_back(k);
        }
    }

    /// Configure this node's validator ID and pairwise `WireLinkKey` for authenticated
    /// `/p2p/wave` and `/p2p/session` replication in hardened mode.
    pub fn set_wave_p2p_auth(&mut self, local_validator_id: u64, key: WireLinkKey) {
        self.wave_engine.set_p2p_auth(local_validator_id, key);
    }

    /// Configure static operator peers (`--peer host:port`) for persistent keep-alive P2P wave
    /// and session replication.
    pub fn set_wave_peers(&mut self, peers: Vec<String>) {
        self.wave_engine.set_configured_peers(peers);
    }

    /// Fund a deterministic genesis account inside the wave ledger at node startup (bounded by `MAX_SUPPLY`).
    pub fn fund_wave_genesis_account(&mut self, account_id: u32, amount: u64) -> Result<(), String> {
        self.wave_engine
            .fund_genesis_account(account_id, amount)
            .map_err(|e| e.to_string())
    }

    /// Enable hardened production decentralization mode on this node state (`H-31`, `L-06`):
    /// fails closed unless at least 4 distinct explicit non-devnet operator validator public keys
    /// were installed via `set_validator_pubkeys`, clearing any publicly derivable devnet genesis
    /// keys on failure.
    pub fn enable_hardened_mode(&mut self) -> Result<(), String> {
        if !self.validator_keys_explicit || self.validator_auth_registry.ots_keys.len() < 4 {
            // H-31 & L-06: Never leave publicly derivable devnet keys or a <4 committee active.
            self.validator_auth_registry = ValidatorAuthRegistry::new();
            self.validator_keys_explicit = false;
            return Err(
                "H-31/L-06: hardened mode requires >= 4 distinct explicit non-devnet validator public keys (--validator-keys / set_validator_pubkeys)"
                    .to_string(),
            );
        }
        let offending_devnet_vid = self
            .validator_auth_registry
            .ots_keys
            .values()
            .find(|pk| is_devnet_genesis_validator_pubkey(pk))
            .map(|pk| pk.validator_id);
        if let Some(vid) = offending_devnet_vid {
            self.validator_auth_registry = ValidatorAuthRegistry::new();
            self.validator_keys_explicit = false;
            return Err(format!(
                "H-31: hardened mode rejects publicly derivable devnet genesis validator key for validator_id {vid}"
            ));
        }
        self.hardened_mode = true;
        self.allow_dev_faucet = false;
        self.allow_dev_epoch_refresh = false;
        self.peer_ban_manager.set_allow_loopback_multi(false);
        Ok(())
    }

    /// Strict fail-closed hardened startup gate (C-13, H-31): delegates directly to
    /// [`Self::enable_hardened_mode`].
    pub fn enable_hardened_mode_strict(&mut self) -> Result<(), String> {
        self.enable_hardened_mode()
    }

    /// Borrow the authoritative Ring 2 [`vernam_persist::DurableKernel`] backing guard, if enabled (`CRIT-01`).
    pub fn durable_kernel(&self) -> Option<&crate::storage::LiveDurableKernelGuard> {
        self.durable_kernel.as_ref()
    }

    /// Returns `true` if either `FinalityGuard` or Ring 2 `DurableKernel` has latched a safety freeze.
    pub fn is_safety_or_kernel_frozen(&self) -> bool {
        self.finality_guard.is_safety_frozen()
            || self.durable_kernel.as_ref().is_some_and(|dk| dk.is_frozen())
    }

    /// Capture an in-memory rollback checkpoint BEFORE mutating state whenever on-disk persistence
    /// is active (`H-15`). Returns `None` immediately (zero overhead) for in-memory nodes.
    fn capture_rollback_checkpoint(&self) -> Option<TestnetRollbackCheckpoint> {
        if self.store.is_none() {
            return None;
        }
        let snapshot = self.export_snapshot();
        let aux_bytes = self.encode_aux_state(0, snapshot.blocks_finalized, [0u8; 32]);
        let bft_heights = self.bft.validators.iter().map(|v| v.ledger.height).collect();
        let bft_treasury_balance = self
            .bft
            .validators
            .first()
            .map_or(TREASURY_INITIAL_BALANCE, |v| {
                v.ledger.balance_of(TREASURY_ACCOUNT_ID)
            });
        Some(TestnetRollbackCheckpoint {
            snapshot,
            aux_bytes,
            faucet_treasury_remaining_vern: self.faucet_treasury_remaining_vern,
            current_epoch_beacon: self.current_epoch_beacon,
            pending_pop_commits: self.pending_pop_commits.clone(),
            epoch_pop_verified_validators: self.epoch_pop_verified_validators.clone(),
            epoch_pop_payout_targets: self.epoch_pop_payout_targets.clone(),
            staged_epoch_pop_submissions: self.staged_epoch_pop_submissions.clone(),
            cosigned_pop_sessions: self.cosigned_pop_sessions.clone(),
            bft_spent_nullifiers: self.bft_spent_nullifiers.clone(),
            bft_heights,
            bft_treasury_balance,
            recent_public_miners: self.recent_public_miners.clone(),
            last_public_mining_ts: self.last_public_mining_ts,
        })
    }

    /// Atomically restore in-memory state from a pre-mutation checkpoint when `try_persist_snapshot`
    /// fails (`H-15`, `M-16`), eliminating RAM/disk divergence AND reconstructing `BftCluster`
    /// with fresh seal decks, clean `used_pages`, clean `used_nonces`, and clean `tip_tag`!
    fn restore_rollback_checkpoint(&mut self, cp: TestnetRollbackCheckpoint) {
        let snap = cp.snapshot;
        // M-16: Reconstruct BftCluster from rolled-back balances & heights so consumed seal_deck
        // keys, used_pages, used_nonces, and tip_tag NEVER brick height H+1 after a disk error!
        let mut rebuilt_balances = BTreeMap::new();
        for acct in 0..self.config.max_accounts as u32 {
            rebuilt_balances.insert(acct, 0u64);
        }
        let mut rebuilt_nonces = BTreeMap::new();
        for acct in &snap.express_accounts {
            rebuilt_balances.insert(acct.account_id, acct.balance);
            if acct.nonce > 0 {
                rebuilt_nonces.insert(acct.account_id, acct.nonce);
            }
        }
        rebuilt_balances.insert(TREASURY_ACCOUNT_ID, cp.bft_treasury_balance);
        if let Ok(bft_cfg) = BftConfig::new(DEFAULT_NUM_VALIDATORS, 1_000) {
            let mut rebuilt_bft = BftCluster::new(
                bft_cfg,
                rebuilt_balances,
                DEFAULT_BFT_SLOTS_PER_LINK,
                DEFAULT_BFT_MAX_HEIGHTS,
                DEFAULT_BFT_MAX_VIEWS,
            );
            for (idx, v) in rebuilt_bft.validators.iter_mut().enumerate() {
                if let Some(&h) = cp.bft_heights.get(idx) {
                    v.ledger.height = h;
                }
            }
            self.bft = rebuilt_bft;
        } else {
            for (idx, v) in self.bft.validators.iter_mut().enumerate() {
                v.ledger.balances = rebuilt_balances.clone();
                if let Some(&h) = cp.bft_heights.get(idx) {
                    v.ledger.height = h;
                }
            }
        }
        self.sender_nonces = rebuilt_nonces;
        // Restore Shielded Shamir ledger.
        self.shielded_ledger.set_epoch(snap.pss_epoch);
        for slot in &snap.shielded_slots {
            let _ = self.shielded_ledger.restore_slot_shares(
                slot.bucket_id as usize,
                slot.slot_id as usize,
                &slot.shares,
            );
        }
        // Restore core counters & snapshot maps.
        self.blocks_finalized = snap.blocks_finalized;
        self.express_txs = snap.express_txs;
        self.shielded_txs = snap.shielded_txs;
        self.next_page_id = snap.next_page_id;
        self.last_qber = f64::from_bits(snap.last_qber_bits);
        self.recent_events = snap.recent_events;
        self.auth_commitments.clear();
        for ac in snap.auth_commitments {
            self.auth_commitments.insert(ac.account_id, ac);
        }
        self.spent_nullifiers.clear();
        for sn in snap.spent_nullifiers {
            self.spent_nullifiers.insert(sn.nullifier, sn.height);
        }
        self.persisted_equivocations = snap.equivocation_records;
        // Restore aux-encoded cryptographic & tokenomics state.
        if let Ok(aux) = decode_testnet_aux_state(&cp.aux_bytes) {
            self.tokenomics = aux.tokenomics;
            self.difficulty_controller = aux.difficulty_controller;
            self.address_balances = aux.address_balances;
            self.persisted_spent_leaves = aux.spent_leaves;
            self.persisted_uss_shares = aux.uss_shares;
            self.persisted_burned_uss = aux.burned_uss;
            if let Some(reg) = aux.pop_replay_registry {
                self.pop_replay_registry = reg;
            }
            if let Some(ak) = aux.auth_keys {
                self.auth_keys = ak;
            }
            self.used_pop_commit_digests = aux.used_pop_commit_digests;
            self.used_pop_submit_digests = aux.used_pop_submit_digests;
            self.seen_fraud_proof_ids = aux.seen_fraud_proof_ids;
            self.spent_legacy_path_b_nullifiers = aux.spent_legacy_path_b_nullifiers;
            self.public_mining_height = aux.public_mining_height;
            self.prev_work_hash = aux.prev_work_hash;
            if let Some(ref reg_bytes) = aux.spent_leaf_registry_bytes
                && let Ok(reg) = SpentLeafRegistry::from_bytes(reg_bytes)
            {
                self.spent_leaf_registry = reg;
            }
            if let Some(ref uss_bytes) = aux.uss_verifier_store_bytes
                && let Ok(uss) = UssVerifierKeyStore::from_bytes(uss_bytes)
            {
                self.uss_verifier_store = uss;
            }
            if let Ok(mut fg) = FinalityGuard::new(
                self.validator_auth_registry.ots_keys.len().max(DEFAULT_NUM_VALIDATORS),
                DEFAULT_MAX_REORG_DEPTH,
            ) {
                fg.set_chain_id(self.chain_id);
                let committee_ids: BTreeSet<u64> =
                    self.validator_auth_registry.ots_keys.keys().copied().collect();
                if !committee_ids.is_empty() {
                    fg.set_active_committee(committee_ids);
                }
                for fcp in snap.finality_checkpoints {
                    fg.restore_locked_checkpoint(SubjectiveCheckpoint {
                        height: fcp.height,
                        header_hash: fcp.header_hash,
                        state_root: fcp.state_root,
                        validator_set_root: [0u8; 32],
                    });
                }
                if aux.safety_frozen || !aux.slashed_equivocators.is_empty() {
                    fg.restore_safety_freeze(
                        aux.slashed_equivocators,
                        aux.freeze_reason,
                        aux.safety_frozen,
                    );
                }
                self.finality_guard = fg;
            }
        }
        // Restore runtime-only fields.
        self.faucet_treasury_remaining_vern = cp.faucet_treasury_remaining_vern;
        self.current_epoch_beacon = cp.current_epoch_beacon;
        self.pending_pop_commits = cp.pending_pop_commits;
        self.epoch_pop_verified_validators = cp.epoch_pop_verified_validators;
        self.epoch_pop_payout_targets = cp.epoch_pop_payout_targets;
        self.staged_epoch_pop_submissions = cp.staged_epoch_pop_submissions;
        self.cosigned_pop_sessions = cp.cosigned_pop_sessions;
        self.bft_spent_nullifiers = cp.bft_spent_nullifiers;
        self.recent_public_miners = cp.recent_public_miners;
        self.last_public_mining_ts = cp.last_public_mining_ts;
    }

    /// Persist the current node state crash-atomically across `chain.snap`, `aux_state.bin`,
    /// and Ring 2 `DurableKernel` (`H-21`, `M-19`, `H-27`, `CRIT-01`, `H-15`, `H-12`):
    /// 1. Preflight ALL `DurableKernel` invariants (supply, freeze, boot-sync, epoch, bridge leaf
    ///    capacity) BEFORE writing anything to disk.
    /// 2. Stage MAC-authenticated `aux_state.staged` bound to `next_epoch` + `chain.snap` hash.
    /// 3. Commit Ring 2 `DurableKernel` wave BEFORE overwriting live `chain.snap` / `aux_state.bin`
    ///    so a `DurableKernel` failure NEVER leaves `chain.snap` / `aux_state.bin` diverged from
    ///    rolled-back RAM (`H-12`).
    /// 4. Atomically write + rename + HWM-commit `chain.snap` and promote `aux_state.bin`.
    pub fn try_persist_snapshot(&mut self) -> Result<(), String> {
        if self.store.is_none() {
            return Ok(());
        }
        let circulating_supply = self.tokenomics.liquid_supply();
        let current_epoch = self.tokenomics.current_epoch();
        // H-12 & H-15: Preflight Ring 2 DurableKernel invariants (including signer capacity)
        // BEFORE touching snapshot/aux files!
        if let Some(ref dk) = self.durable_kernel
            && let Err(e) = dk.preflight_block_checkpoint_at_epoch(circulating_supply, current_epoch)
        {
            let msg = format!("DurableKernel preflight failed: {e}");
            self.last_persist_error = Some(msg.clone());
            return Err(msg);
        }
        let snap = self.export_snapshot();
        let next_epoch = match self
            .store
            .as_ref()
            .expect("store checked above")
            .next_snapshot_epoch()
        {
            Ok(ep) => ep,
            Err(e) => {
                let msg = format!("next_snapshot_epoch failed: {e}");
                self.last_persist_error = Some(msg.clone());
                return Err(msg);
            }
        };
        let bound_commit = compute_snapshot_aux_commitment(next_epoch, &snap);
        let aux_bytes = self.encode_aux_state(next_epoch, snap.blocks_finalized, bound_commit);
        if let Some(ref mut store) = self.store
            && let Err(e) = store.save_aux_blob("aux_state.staged", &aux_bytes)
        {
            let msg = format!("save_aux_blob(staged) failed: {e}");
            self.last_persist_error = Some(msg.clone());
            return Err(msg);
        }
        // H-12: Commit Ring 2 DurableKernel BEFORE overwriting live `chain.snap` / `aux_state.bin`.
        // If DurableKernel fails for any reason, live `chain.snap` and `aux_state.bin` remain
        // completely untouched so caller RAM rollback stays 100% consistent with disk!
        if let Some(ref mut dk) = self.durable_kernel
            && let Err(e) = dk.commit_block_checkpoint_at_epoch(0, current_epoch, circulating_supply)
        {
            let msg = format!("DurableKernel commit_wave failed: {e}");
            self.last_persist_error = Some(msg.clone());
            return Err(msg);
        }
        let save_snap_res = self
            .store
            .as_mut()
            .expect("store checked above")
            .save_snapshot(&snap);
        if let Err(e) = save_snap_res {
            let msg = format!("save_snapshot failed: {e}");
            self.last_persist_error = Some(msg.clone());
            return Err(msg);
        }
        if let Some(ref mut store) = self.store
            && let Err(e) = store.save_aux_blob("aux_state.bin", &aux_bytes)
        {
            let msg = format!("save_aux_blob failed: {e}");
            self.last_persist_error = Some(msg.clone());
            return Err(msg);
        }
        self.last_persist_error = None;
        Ok(())
    }

    /// M-15: Persist `chain.snap` + `aux_state.bin` (with `safety_frozen = true`) WITHOUT
    /// committing a new `Active` Ring 2 wave, AND durably latch Emergency Safety Freeze onto
    /// Ring 2 `DurableKernel` (`safety_freeze.latch` + `kernel_guard_anchor.bin`)!
    pub fn try_persist_snapshot_with_freeze_latch(
        &mut self,
        freeze_reason: &str,
    ) -> Result<(), String> {
        if let Some(ref mut dk) = self.durable_kernel
            && let Err(e) = dk.latch_safety_freeze(freeze_reason)
        {
            let msg = format!("M-15: DurableKernel latch_safety_freeze failed: {e}");
            self.last_persist_error = Some(msg.clone());
            return Err(msg);
        }
        if self.store.is_none() {
            return Ok(());
        }
        let snap = self.export_snapshot();
        let next_epoch = match self
            .store
            .as_ref()
            .expect("store checked above")
            .next_snapshot_epoch()
        {
            Ok(ep) => ep,
            Err(e) => {
                let msg = format!("next_snapshot_epoch failed: {e}");
                self.last_persist_error = Some(msg.clone());
                return Err(msg);
            }
        };
        let bound_commit = compute_snapshot_aux_commitment(next_epoch, &snap);
        let aux_bytes = self.encode_aux_state(next_epoch, snap.blocks_finalized, bound_commit);
        if let Some(ref mut store) = self.store
            && let Err(e) = store.save_aux_blob("aux_state.staged", &aux_bytes)
        {
            let msg = format!("save_aux_blob(staged) failed: {e}");
            self.last_persist_error = Some(msg.clone());
            return Err(msg);
        }
        let save_snap_res = self
            .store
            .as_mut()
            .expect("store checked above")
            .save_snapshot(&snap);
        if let Err(e) = save_snap_res {
            let msg = format!("save_snapshot failed: {e}");
            self.last_persist_error = Some(msg.clone());
            return Err(msg);
        }
        if let Some(ref mut store) = self.store
            && let Err(e) = store.save_aux_blob("aux_state.bin", &aux_bytes)
        {
            let msg = format!("save_aux_blob failed: {e}");
            self.last_persist_error = Some(msg.clone());
            return Err(msg);
        }
        self.last_persist_error = None;
        Ok(())
    }

    /// Backwards-compatible wrapper over [`Self::try_persist_snapshot`] recording any error into
    /// `self.last_persist_error`. Prefer [`Self::try_persist_snapshot`] in all mutating handlers.
    pub fn persist_snapshot(&mut self) {
        let _ = self.try_persist_snapshot();
    }

    fn encode_aux_state(
        &self,
        bound_snapshot_epoch: u64,
        bound_blocks_finalized: u64,
        bound_snapshot_commitment: [u8; 32],
    ) -> Vec<u8> {
        let tok_bytes = self.tokenomics.to_bytes();
        let diff_bytes = self.difficulty_controller.to_bytes();
        let pop_replay_bytes = self.pop_replay_registry.to_bytes();
        let auth_keys_bytes = self.auth_keys.to_bytes();
        // CRIT-03 & L-06: Serialize canonical v2 SpentLeafRegistry, UssVerifierKeyStore,
        // and `spent_legacy_path_b_nullifiers` inside VTNAUX07!
        let spent_leaf_reg_bytes = self.spent_leaf_registry.to_bytes();
        let uss_store_bytes = self.uss_verifier_store.to_bytes();
        let fs = self.finality_guard.freeze_status();
        let reason_bytes = fs.reason.as_deref().unwrap_or("").as_bytes();
        let mut out = Vec::with_capacity(
            184 + tok_bytes.len()
                + diff_bytes.len()
                + pop_replay_bytes.len()
                + auth_keys_bytes.len()
                + spent_leaf_reg_bytes.len()
                + uss_store_bytes.len()
                + self.address_balances.len() * 40
                + self.persisted_spent_leaves.len() * 68
                + self.spent_legacy_path_b_nullifiers.len() * 40
                + (self.used_pop_commit_digests.len()
                    + self.used_pop_submit_digests.len()
                    + self.seen_fraud_proof_ids.len())
                    * 32,
        );
        out.extend_from_slice(b"VTNAUX10");
        out.extend_from_slice(&bound_snapshot_epoch.to_le_bytes());
        out.extend_from_slice(&bound_blocks_finalized.to_le_bytes());
        out.extend_from_slice(&bound_snapshot_commitment);
        out.extend_from_slice(&(tok_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&tok_bytes);
        out.extend_from_slice(&(diff_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&diff_bytes);
        out.push(u8::from(fs.frozen));
        out.extend_from_slice(&(reason_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(reason_bytes);
        out.extend_from_slice(&(fs.slashed_equivocators.len() as u32).to_le_bytes());
        for vid in &fs.slashed_equivocators {
            out.extend_from_slice(&vid.to_le_bytes());
        }
        out.extend_from_slice(&(self.address_balances.len() as u32).to_le_bytes());
        for (addr, &bal) in &self.address_balances {
            out.extend_from_slice(addr.as_bytes());
            out.extend_from_slice(&bal.to_le_bytes());
        }
        out.extend_from_slice(&(self.persisted_spent_leaves.len() as u32).to_le_bytes());
        for (addr, leaf_idx, tx_hash) in &self.persisted_spent_leaves {
            out.extend_from_slice(addr.as_bytes());
            out.extend_from_slice(&leaf_idx.to_le_bytes());
            out.extend_from_slice(tx_hash);
        }
        out.extend_from_slice(&(self.persisted_uss_shares.len() as u32).to_le_bytes());
        for ((acct, slot_id), share_raw) in &self.persisted_uss_shares {
            out.extend_from_slice(acct);
            out.extend_from_slice(&slot_id.to_le_bytes());
            out.extend_from_slice(&(share_raw.len() as u32).to_le_bytes());
            out.extend_from_slice(share_raw);
        }
        out.extend_from_slice(&(self.persisted_burned_uss.len() as u32).to_le_bytes());
        for (acct, slot_id) in &self.persisted_burned_uss {
            out.extend_from_slice(acct);
            out.extend_from_slice(&slot_id.to_le_bytes());
        }
        out.extend_from_slice(&(pop_replay_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&pop_replay_bytes);
        out.extend_from_slice(&(self.used_pop_commit_digests.len() as u32).to_le_bytes());
        for d in &self.used_pop_commit_digests {
            out.extend_from_slice(d);
        }
        out.extend_from_slice(&(self.used_pop_submit_digests.len() as u32).to_le_bytes());
        for d in &self.used_pop_submit_digests {
            out.extend_from_slice(d);
        }
        out.extend_from_slice(&(auth_keys_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&auth_keys_bytes);
        // M-23: Persist seen_fraud_proof_ids inside MAC-authenticated aux_state.bin so replaying
        // historical EquivocationProofs after restart can never repeatedly slash a validator.
        out.extend_from_slice(&(self.seen_fraud_proof_ids.len() as u32).to_le_bytes());
        for pid in &self.seen_fraud_proof_ids {
            out.extend_from_slice(pid);
        }
        // CRIT-03: Canonical v2 SpentLeafRegistry (with `required_tiers`) & UssVerifierKeyStore
        // (with `burned_slots`) blobs.
        out.extend_from_slice(&(spent_leaf_reg_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&spent_leaf_reg_bytes);
        out.extend_from_slice(&(uss_store_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&uss_store_bytes);
        // L-06: Persist disjoint legacy Path B nullifiers inside VTNAUX07+ so replays cannot
        // succeed across restarts!
        out.extend_from_slice(&(self.spent_legacy_path_b_nullifiers.len() as u32).to_le_bytes());
        for (nullifier, &height) in &self.spent_legacy_path_b_nullifiers {
            out.extend_from_slice(nullifier);
            out.extend_from_slice(&height.to_le_bytes());
        }
        // M-17 & H-13: Persist active in-epoch PoP beacon, verified validators, deferred
        // Bech32m payout targets, and one-time /pop/cosign session marks in VTNAUX08!
        match self.current_epoch_beacon {
            Some((ep, gamma)) => {
                out.push(1);
                out.extend_from_slice(&ep.to_le_bytes());
                out.extend_from_slice(&gamma.to_le_bytes());
            }
            None => out.push(0),
        }
        out.extend_from_slice(&(self.epoch_pop_verified_validators.len() as u32).to_le_bytes());
        for &vid in &self.epoch_pop_verified_validators {
            out.extend_from_slice(&vid.to_le_bytes());
        }
        out.extend_from_slice(&(self.epoch_pop_payout_targets.len() as u32).to_le_bytes());
        for (&vid, (addr_str, addr)) in &self.epoch_pop_payout_targets {
            let s_bytes = addr_str.as_bytes();
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&(s_bytes.len() as u32).to_le_bytes());
            out.extend_from_slice(s_bytes);
            out.extend_from_slice(addr.as_bytes());
        }
        out.extend_from_slice(&(self.cosigned_pop_sessions.len() as u32).to_le_bytes());
        for &(vid, ep) in &self.cosigned_pop_sessions {
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&ep.to_le_bytes());
        }
        // HIGH-7: Persist staged verified HTTP PoP submissions in VTNAUX09+ so mid-epoch restarts
        // preserve batch Sattolo hijack attribution, PopReplayRegistry recording, and epoch rewards!
        out.extend_from_slice(&(self.staged_epoch_pop_submissions.len() as u32).to_le_bytes());
        for staged in self.staged_epoch_pop_submissions.values() {
            staged.encode_to(&mut out);
        }
        // v6.2: Persist permissionless public mining tip (`public_mining_height`, `prev_work_hash`) in VTNAUX10.
        out.extend_from_slice(&self.public_mining_height.to_le_bytes());
        out.extend_from_slice(&self.prev_work_hash);
        out
    }

    /// Push a human-readable event into the capped ring buffer (`recent_events`, max 20 entries).
    pub fn push_event(&mut self, msg: String) {
        if self.recent_events.len() >= MAX_RECENT_EVENTS {
            self.recent_events.remove(0);
        }
        self.recent_events.push(msg);
    }

    fn alloc_page_and_nonce(&mut self, sender: u32) -> (u64, u64) {
        let page_id = self.next_page_id;
        self.next_page_id += 1;
        let entry = self.sender_nonces.entry(sender).or_insert(0);
        *entry += 1;
        (page_id, *entry)
    }

    fn validate_account_id(&self, account_id: u32) -> Result<(), String> {
        if (account_id as usize) >= self.config.max_accounts {
            return Err(format!(
                "account_id {} out of range (valid: 0..{})",
                account_id, self.config.max_accounts
            ));
        }
        Ok(())
    }

    fn max_shielded_value(&self) -> u128 {
        let bw = self.shielded_ledger.bit_width();
        if bw == 64 {
            u64::MAX as u128
        } else {
            (1u128 << bw) - 1
        }
    }

    fn record_online_validators_contribution(&mut self, contrib: EpochContribution) {
        let online = self.bft.online_ids();
        for vid in online {
            let _ = self.tokenomics.record_contribution(vid as u64, contrib);
        }
    }

    /// Authenticate and finalize a non-empty Express BFT batch via
    /// [`BftCluster::propose_and_finalize_authenticated_batch`] (`HIGH-14`).
    fn finalize_authenticated_bft_batch(
        &mut self,
        batch: Vec<BinaryTx>,
    ) -> Result<BlockCertificate, BftError> {
        let mut owned_proofs = Vec::with_capacity(batch.len());
        for tx in &batch {
            let (pk, tag) = self.bft_settlement_auth.sign_tx(tx);
            self.bft.register_account_pubkey(tx.sender_id, pk.to_vec());
            owned_proofs.push((pk, tag));
        }
        let proof_refs: Vec<(&[u8], &[u8])> = owned_proofs
            .iter()
            .map(|(pk, tag)| (&pk[..], &tag[..]))
            .collect();
        self.bft.propose_and_finalize_authenticated_batch(
            batch,
            &proof_refs,
            &self.bft_settlement_auth,
            &mut self.bft_spent_nullifiers,
        )
    }

    /// Credit an account via the testnet faucet:
    /// - Enforces hard 21M supply cap treasury budget across BOTH Express AND Shielded mints
    ///   (`express + shielded <= faucet_treasury_remaining_vern`).
    /// - Express credits settle a real 2-phase BFT transfer from [`TREASURY_ACCOUNT_ID`] -> `account_id`.
    /// - Shielded credits mint fresh Shamir shares into `account_id` via `ShardedPrivateLedger::mint_initial_balance`.
    pub fn faucet(
        &mut self,
        account_id: u32,
        express: u64,
        shielded: u64,
    ) -> Result<FaucetReceipt, String> {
        if self.is_safety_or_kernel_frozen() {
            return Err("EMERGENCY SAFETY FREEZE active: refusing faucet disbursement".to_string());
        }
        self.validate_account_id(account_id)?;
        if express == 0 && shielded == 0 {
            return Err("faucet requires express > 0 or shielded > 0".to_string());
        }
        if express > MAX_FAUCET_EXPRESS {
            return Err(format!(
                "express faucet amount {express} exceeds per-request cap {MAX_FAUCET_EXPRESS}"
            ));
        }
        if shielded > MAX_FAUCET_SHIELDED {
            return Err(format!(
                "shielded faucet amount {shielded} exceeds per-request cap {MAX_FAUCET_SHIELDED}"
            ));
        }

        // Hard 21M supply cap enforcement across BOTH Express AND Shielded faucet disbursements.
        let total_disbursement = express
            .checked_add(shielded)
            .ok_or_else(|| "faucet total disbursement overflow".to_string())?;
        if total_disbursement > self.faucet_treasury_remaining_vern {
            return Err(format!(
                "faucet treasury cap exceeded: requested {total_disbursement} vern (express={express}, shielded={shielded}) exceeds remaining treasury {} vern (hard 21M VRNM supply cap)",
                self.faucet_treasury_remaining_vern
            ));
        }

        // LOW-01: Pre-validate ALL shielded mint preconditions BEFORE committing any Express BFT block.
        if shielded > 0 {
            let _ = self
                .shielded_ledger
                .account_location(account_id as usize)
                .map_err(|e| format!("invalid shielded account location: {e}"))?;
            let current = self
                .shielded_ledger
                .reconstruct_balance(account_id as usize)
                .map_err(|e| format!("failed to read shielded balance: {e}"))?;
            let max_val = self.max_shielded_value();
            if current.saturating_add(shielded as u128) > max_val {
                return Err(format!(
                    "shielded balance overflow: current {current} + {shielded} exceeds max {max_val}"
                ));
            }
        }

        let rollback_cp = self.capture_rollback_checkpoint();
        let mut block_height = None;
        if express > 0 {
            let (page_id, nonce) = self.alloc_page_and_nonce(TREASURY_ACCOUNT_ID);
            let tx = BinaryTx::new(TREASURY_ACCOUNT_ID, account_id, express, page_id, nonce);
            let cert = self
                .finalize_authenticated_bft_batch(vec![tx])
                .map_err(|e| format!("BFT faucet settlement failed: {e}"))?;
            // HIGH-08: Strictly monotonic `blocks_finalized` (never rolls back!).
            self.blocks_finalized = self
                .blocks_finalized
                .saturating_add(1)
                .max(self.restored_blocks_base.saturating_add(cert.height));
            block_height = Some(self.blocks_finalized);
            // LOW-01: Deduct Express disbursement immediately upon Express BFT settlement!
            self.faucet_treasury_remaining_vern = self
                .faucet_treasury_remaining_vern
                .saturating_sub(express);
            self.record_online_validators_contribution(EpochContribution {
                pad_pages_supplied: 1,
                beaver_triples_contributed: 0,
                blocks_finalized: 1,
                pss_refreshes_completed: 0,
            });
        }

        if shielded > 0 {
            if let Err(e) = self
                .shielded_ledger
                .mint_initial_balance(account_id as usize, shielded as u128)
            {
                if let Some(cp) = rollback_cp {
                    self.restore_rollback_checkpoint(cp);
                }
                return Err(format!("shielded faucet mint failed: {e}"));
            }
            self.faucet_treasury_remaining_vern = self
                .faucet_treasury_remaining_vern
                .saturating_sub(shielded);
        }

        let express_balance = self.bft.validators[0].ledger.balance_of(account_id);
        let shielded_balance = self
            .shielded_ledger
            .reconstruct_balance(account_id as usize)
            .map_err(|e| format!("failed to reconstruct shielded balance: {e}"))?;
        let pss_epoch = self.shielded_ledger.epoch();

        self.push_event(format!(
            "FAUCET -> Acct #{account_id}: +{express} express, +{shielded} shielded{}",
            block_height
                .map(|h| format!(" (BFT block #{h})"))
                .unwrap_or_default()
        ));
        // HIGH-09 & H-15: Fail closed and atomically roll back in-memory state if durable
        // persistence or Ring 2 DurableKernel fails!
        if let Err(e) = self.try_persist_snapshot() {
            if let Some(cp) = rollback_cp {
                self.restore_rollback_checkpoint(cp);
            }
            return Err(e);
        }

        Ok(FaucetReceipt {
            account_id,
            express_credited: express,
            shielded_credited: shielded,
            express_balance,
            shielded_balance,
            block_height,
            pss_epoch,
        })
    }

    /// Authenticate `sender` via single-use Carter-Wegman MAC (`AUTH_DOMAIN_EXPRESS`),
    /// immediately burning `auth_pad_id`, then execute [`TestnetState::express_transfer`].
    pub fn express_transfer_authenticated(
        &mut self,
        sender: u32,
        recipient: u32,
        amount: u64,
        auth_pad_id: u64,
        auth_tag: &[u8; 16],
    ) -> Result<ExpressTxReceipt, AuthenticatedOpError> {
        self.express_transfer_authenticated_with_path_b_nullifier(
            sender,
            recipient,
            amount,
            auth_pad_id,
            auth_tag,
            None,
        )
    }

    /// Authenticate `sender` via CW-MAC and atomically settle + persist both the Express transfer
    /// and an optional Path B replay nullifier in a SINGLE `try_persist_snapshot` call (`H-12`).
    fn express_transfer_authenticated_with_path_b_nullifier(
        &mut self,
        sender: u32,
        recipient: u32,
        amount: u64,
        auth_pad_id: u64,
        auth_tag: &[u8; 16],
        path_b_nullifier: Option<Digest32>,
    ) -> Result<ExpressTxReceipt, AuthenticatedOpError> {
        self.auth_keys
            .verify_and_consume(
                AUTH_DOMAIN_EXPRESS,
                sender,
                recipient as u64,
                amount,
                0,
                auth_pad_id,
                auth_tag,
            )
            .map_err(AuthenticatedOpError::Unauthorized)?;
        match self.express_transfer_inner(sender, recipient, amount, path_b_nullifier) {
            Ok(rcpt) => Ok(rcpt),
            Err(e) => {
                // MED-01: Durably persist the burned `auth_pad_id` even when transfer fails so a
                // crash/restart cannot allow replaying the observed CW-MAC request!
                let _ = self.try_persist_snapshot();
                Err(AuthenticatedOpError::BadRequest(e))
            }
        }
    }

    /// Authenticate `sender` via single-use Carter-Wegman MAC (`AUTH_DOMAIN_SHIELDED`),
    /// immediately burning `auth_pad_id`, then execute [`TestnetState::shielded_transfer`].
    pub fn shielded_transfer_authenticated(
        &mut self,
        sender: usize,
        recipient_bucket: usize,
        recipient_slot: usize,
        amount: u64,
        auth_pad_id: u64,
        auth_tag: &[u8; 16],
    ) -> Result<ShieldedTxReceipt, AuthenticatedOpError> {
        let sender_u32 = u32::try_from(sender)
            .map_err(|_| AuthenticatedOpError::BadRequest("sender exceeds u32".to_string()))?;
        self.auth_keys
            .verify_and_consume(
                AUTH_DOMAIN_SHIELDED,
                sender_u32,
                recipient_bucket as u64,
                recipient_slot as u64,
                amount,
                auth_pad_id,
                auth_tag,
            )
            .map_err(AuthenticatedOpError::Unauthorized)?;
        match self.shielded_transfer(sender, recipient_bucket, recipient_slot, amount) {
            Ok(rcpt) => Ok(rcpt),
            Err(e) => {
                // MED-01: Durably persist the burned `auth_pad_id` on post-auth transfer failure!
                let _ = self.try_persist_snapshot();
                Err(AuthenticatedOpError::BadRequest(e))
            }
        }
    }

    /// Authenticate account ownership via single-use Carter-Wegman MAC (`AUTH_DOMAIN_BALANCE`),
    /// immediately burning `auth_pad_id`, then return the owner's private balance WITHOUT
    /// dumping all 4 raw validator Shamir shares.
    pub fn private_account_balance(
        &mut self,
        account_id: u32,
        auth_pad_id: u64,
        auth_tag: &[u8; 16],
    ) -> Result<PrivateBalanceSnapshot, AuthenticatedOpError> {
        self.validate_account_id(account_id)
            .map_err(AuthenticatedOpError::BadRequest)?;
        self.auth_keys
            .verify_and_consume(
                AUTH_DOMAIN_BALANCE,
                account_id,
                0,
                0,
                0,
                auth_pad_id,
                auth_tag,
            )
            .map_err(AuthenticatedOpError::Unauthorized)?;
        // MED-01: Durably persist the burned `auth_pad_id` before returning!
        self.try_persist_snapshot()
            .map_err(AuthenticatedOpError::BadRequest)?;
        let express_balance = self.bft.validators[0].ledger.balance_of(account_id);
        let (bucket_id, slot_in_bucket) = self
            .shielded_ledger
            .account_location(account_id as usize)
            .map_err(|e| AuthenticatedOpError::BadRequest(format!("account location error: {e}")))?;
        let shielded_balance = self
            .shielded_ledger
            .reconstruct_balance(account_id as usize)
            .map_err(|e| {
                AuthenticatedOpError::BadRequest(format!("reconstruct balance error: {e}"))
            })?;
        Ok(PrivateBalanceSnapshot {
            account_id,
            express_balance,
            shielded_balance,
            bucket_id,
            slot_in_bucket,
            epoch: self.shielded_ledger.epoch(),
        })
    }

    /// Execute and finalize a real 2-phase BFT Express Lane transfer across `V0..V3`,
    /// collecting the 80/20 `FeeLane::Express` pad-burn fee in [`TokenomicsEngine`].
    pub fn express_transfer(
        &mut self,
        sender: u32,
        recipient: u32,
        amount: u64,
    ) -> Result<ExpressTxReceipt, String> {
        self.express_transfer_inner(sender, recipient, amount, None)
    }

    fn express_transfer_inner(
        &mut self,
        sender: u32,
        recipient: u32,
        amount: u64,
        path_b_nullifier: Option<Digest32>,
    ) -> Result<ExpressTxReceipt, String> {
        if self.is_safety_or_kernel_frozen() {
            return Err("EMERGENCY SAFETY FREEZE active: refusing Express transfer".to_string());
        }
        self.validate_account_id(sender)?;
        self.validate_account_id(recipient)?;
        if amount == 0 {
            return Err("amount must be > 0".to_string());
        }
        if sender == recipient {
            return Err("self-transfer forbidden".to_string());
        }

        let fee_preview = self
            .tokenomics
            .config()
            .fee_schedule
            .breakdown(FeeLane::Express);
        let total_debit = amount
            .checked_add(fee_preview.total_fee)
            .ok_or_else(|| "express transfer amount + fee overflow".to_string())?;
        let sender_bal = self.bft.validators[0].ledger.balance_of(sender);
        if sender_bal < total_debit {
            return Err(format!(
                "insufficient express balance: account #{sender} has {sender_bal}, needs {total_debit} ({amount} + {} fee)",
                fee_preview.total_fee
            ));
        }
        // L-21: Check recipient overflow before mutating ledger/fee state.
        let recip_bal = self.bft.validators[0].ledger.balance_of(recipient);
        if recip_bal.checked_add(amount).is_none() {
            return Err("recipient express balance overflow".to_string());
        }
        if self.tokenomics.liquid_supply() < fee_preview.total_fee {
            return Err(format!(
                "tokenomics Express fee collection failed: insufficient liquid supply (need {}, have {})",
                fee_preview.total_fee,
                self.tokenomics.liquid_supply()
            ));
        }

        let rollback_cp = self.capture_rollback_checkpoint();
        let (page_id, nonce) = self.alloc_page_and_nonce(sender);
        let tx = BinaryTx::new(sender, recipient, amount, page_id, nonce);
        // H-34: Actually debit Express fee from sender in the same BFT block so validator
        // fee rewards can NEVER be farmed at zero cost or drain global liquid_supply!
        let mut batch = vec![tx];
        if fee_preview.total_fee > 0 {
            let (fee_page_id, fee_nonce) = self.alloc_page_and_nonce(sender);
            batch.push(BinaryTx::new(
                sender,
                TREASURY_ACCOUNT_ID,
                fee_preview.total_fee,
                fee_page_id,
                fee_nonce,
            ));
        }

        let cert = match self.finalize_authenticated_bft_batch(batch) {
            Ok(c) => c,
            Err(e) => {
                if let Some(cp) = rollback_cp {
                    self.restore_rollback_checkpoint(cp);
                }
                return Err(format!("BFT consensus failed: {e}"));
            }
        };

        // H-34: Commit tokenomics fee ONLY after BFT execution succeeds.
        let fee = match self.tokenomics.collect_fee(FeeLane::Express) {
            Ok(f) => f,
            Err(e) => {
                if let Some(cp) = rollback_cp {
                    self.restore_rollback_checkpoint(cp);
                }
                return Err(format!("tokenomics Express fee collection failed: {e}"));
            }
        };

        self.record_online_validators_contribution(EpochContribution {
            pad_pages_supplied: 1,
            beaver_triples_contributed: 0,
            blocks_finalized: 1,
            pss_refreshes_completed: 0,
        });

        self.express_txs += 1;
        // HIGH-08: Strictly monotonic `blocks_finalized` (never rolls back!).
        self.blocks_finalized = self
            .blocks_finalized
            .saturating_add(1)
            .max(self.restored_blocks_base.saturating_add(cert.height));

        let new_sender_bal = self.bft.validators[0].ledger.balance_of(sender);
        let new_recip_bal = self.bft.validators[0].ledger.balance_of(recipient);
        let block_tag_hex = hex_encode(&cert.block_tag);

        if let Some(nullifier) = path_b_nullifier {
            self.spent_legacy_path_b_nullifiers
                .insert(nullifier, self.blocks_finalized);
        }
        self.push_event(format!(
            "EXPRESS BFT Block #{}: #{sender} -> #{recipient} ({amount} VRNM) | burned {} vern",
            self.blocks_finalized, fee.burn_share
        ));
        if let Err(e) = self.try_persist_snapshot() {
            if let Some(cp) = rollback_cp {
                self.restore_rollback_checkpoint(cp);
            }
            return Err(e);
        }

        Ok(ExpressTxReceipt {
            sender,
            recipient,
            amount,
            block_height: self.blocks_finalized,
            leader_id: cert.leader_id,
            block_tag_hex,
            fee_vern: fee.total_fee,
            burned_vern: fee.burn_share,
            sender_balance: new_sender_bal,
            recipient_balance: new_recip_bal,
        })
    }

    /// Execute a real confidential IT-MPC Shielded Lane transfer inside `ShardedPrivateLedger`,
    /// auto-refilling `BeaverPool` when low and collecting the 80/20 `FeeLane::Shielded` pad-burn fee.
    pub fn shielded_transfer(
        &mut self,
        sender: usize,
        recipient_bucket: usize,
        recipient_slot: usize,
        amount: u64,
    ) -> Result<ShieldedTxReceipt, String> {
        if self.is_safety_or_kernel_frozen() {
            return Err("EMERGENCY SAFETY FREEZE active: refusing Shielded transfer".to_string());
        }
        if sender >= self.config.max_accounts {
            return Err(format!(
                "sender {} out of range (valid: 0..{})",
                sender, self.config.max_accounts
            ));
        }
        if recipient_bucket >= self.shielded_ledger.num_buckets() {
            return Err(format!(
                "recipient_bucket {} out of range (valid: 0..{})",
                recipient_bucket,
                self.shielded_ledger.num_buckets()
            ));
        }
        if recipient_slot >= self.shielded_ledger.bucket_size() {
            return Err(format!(
                "recipient_slot {} out of range (valid: 0..{})",
                recipient_slot,
                self.shielded_ledger.bucket_size()
            ));
        }
        if amount == 0 {
            return Err("amount must be > 0".to_string());
        }

        let sender_balance = self
            .shielded_ledger
            .reconstruct_balance(sender)
            .map_err(|e| format!("failed to read sender shielded balance: {e}"))?;
        if sender_balance < amount as u128 {
            return Err(format!(
                "insufficient shielded balance: account #{sender} has {sender_balance}, needs {amount}"
            ));
        }

        // Prevent recipient overflow past 2^bit_width - 1.
        let recip_id = self
            .shielded_ledger
            .account_id(recipient_bucket, recipient_slot)
            .map_err(|e| format!("invalid recipient location: {e}"))?;
        let recip_balance = self
            .shielded_ledger
            .reconstruct_balance(recip_id)
            .map_err(|e| format!("failed to read recipient shielded balance: {e}"))?;
        let max_val = self.max_shielded_value();
        if recip_balance.saturating_add(amount as u128) > max_val {
            return Err(format!(
                "recipient shielded balance would exceed range bound {max_val}"
            ));
        }

        // Auto-refill Beaver triple pool if low.
        let needed = self.shielded_ledger.triples_per_transfer();
        if self.beaver_pool.len() < needed {
            let refill_batch = (needed * 8).max(INITIAL_BEAVER_POOL_SIZE);
            self.beaver_pool.refill(refill_batch);
        }

        let fee_preview = self
            .tokenomics
            .config()
            .fee_schedule
            .breakdown(FeeLane::Shielded);
        let sender_u32 = u32::try_from(sender)
            .map_err(|_| "sender exceeds u32".to_string())?;
        let sender_express_bal = self.bft.validators[0].ledger.balance_of(sender_u32);
        if sender_express_bal < fee_preview.total_fee {
            return Err(format!(
                "insufficient express gas balance for shielded fee: account #{sender} has {sender_express_bal}, needs {}",
                fee_preview.total_fee
            ));
        }
        if self.tokenomics.liquid_supply() < fee_preview.total_fee {
            return Err(format!(
                "tokenomics Shielded fee collection failed: insufficient liquid supply (need {}, have {})",
                fee_preview.total_fee,
                self.tokenomics.liquid_supply()
            ));
        }

        let mut sender_owner_key = self
            .bft_settlement_auth
            .shielded_owner_key_for_sender(sender);
        let req = ConfidentialTransferRequest::new(
            sender,
            sender_balance,
            recipient_bucket,
            recipient_slot,
            amount as u128,
            self.shielded_ledger.bucket_size(),
            self.shielded_ledger.bit_width(),
            DEFAULT_THRESHOLD,
            DEFAULT_NUM_VALIDATORS,
        )
        .map_err(|e| format!("failed to construct confidential transfer proof: {e}"))?
        .authenticate(&sender_owner_key);
        zeroize_slice(&mut sender_owner_key);

        // H-5: Enforce BFT validator quorum AND settle the Express gas fee via real 2-phase BFT
        // consensus BEFORE mutating `self.shielded_ledger` so any BFT quorum/settlement failure
        // leaves `self.shielded_ledger` 100% untouched (preventing zero-quorum, zero-fee commits)!
        let online_validators = self.bft.validators.iter().filter(|v| v.online).count();
        if online_validators < 3 {
            return Err(format!(
                "H-5: BFT quorum not reached for shielded transfer ({online_validators}/4 validators online; need >= 3)"
            ));
        }
        let rollback_cp = self.capture_rollback_checkpoint();
        if fee_preview.total_fee > 0 {
            let (fee_page_id, fee_nonce) = self.alloc_page_and_nonce(sender_u32);
            let fee_tx = BinaryTx::new(
                sender_u32,
                TREASURY_ACCOUNT_ID,
                fee_preview.total_fee,
                fee_page_id,
                fee_nonce,
            );
            let cert = match self.finalize_authenticated_bft_batch(vec![fee_tx]) {
                Ok(c) => c,
                Err(e) => {
                    if let Some(cp) = rollback_cp {
                        self.restore_rollback_checkpoint(cp);
                    }
                    return Err(format!("BFT shielded fee settlement failed: {e}"));
                }
            };
            self.blocks_finalized = self
                .blocks_finalized
                .saturating_add(1)
                .max(self.restored_blocks_base.saturating_add(cert.height));
        }

        if let Err(e) = self
            .shielded_ledger
            .execute_sharded_transfer(&req, &mut self.beaver_pool)
        {
            if let Some(cp) = rollback_cp {
                self.restore_rollback_checkpoint(cp);
            }
            return Err(format!("IT-MPC shielded transfer failed: {e}"));
        }

        let fee = match self.tokenomics.collect_fee(FeeLane::Shielded) {
            Ok(f) => f,
            Err(e) => {
                if let Some(cp) = rollback_cp {
                    self.restore_rollback_checkpoint(cp);
                }
                return Err(format!("tokenomics Shielded fee collection failed: {e}"));
            }
        };

        self.record_online_validators_contribution(EpochContribution {
            pad_pages_supplied: 2,
            beaver_triples_contributed: (needed / DEFAULT_NUM_VALIDATORS) as u64,
            blocks_finalized: 0,
            pss_refreshes_completed: 0,
        });

        self.shielded_txs += 1;
        let pss_epoch = self.shielded_ledger.epoch();

        self.push_event(format!(
            "SHIELDED MPC: Acct #{sender} -> Bucket #{recipient_bucket} (recipient & amount blinded, {needed} triples) | burned {} vern",
            fee.burn_share
        ));
        if let Err(e) = self.try_persist_snapshot() {
            if let Some(cp) = rollback_cp {
                self.restore_rollback_checkpoint(cp);
            }
            return Err(e);
        }

        Ok(ShieldedTxReceipt {
            sender,
            recipient_bucket,
            fee_vern: fee.total_fee,
            burned_vern: fee.burn_share,
            triples_consumed: needed,
            beaver_pool_remaining: self.beaver_pool.len(),
            pss_epoch,
        })
    }

    /// Inspect an account's Express balance, reconstructed Shielded balance, and raw 127-bit
    /// random Shamir shares held by each validator (`V0..V3`).
    pub fn account_balance(&self, account_id: u32) -> Result<AccountBalanceSnapshot, String> {
        self.validate_account_id(account_id)?;
        let express_balance = self.bft.validators[0].ledger.balance_of(account_id);
        let (bucket_id, slot_in_bucket) = self
            .shielded_ledger
            .account_location(account_id as usize)
            .map_err(|e| format!("account location error: {e}"))?;
        let shares = self
            .shielded_ledger
            .balance_shares(account_id as usize)
            .map_err(|e| format!("balance shares error: {e}"))?;
        let shielded_balance = self
            .shielded_ledger
            .reconstruct_balance(account_id as usize)
            .map_err(|e| format!("reconstruct balance error: {e}"))?;

        Ok(AccountBalanceSnapshot {
            account_id,
            express_balance,
            shielded_balance,
            v0_shamir_share: format!("0x{:032x}", shares[0]),
            v1_shamir_share: format!("0x{:032x}", shares[1]),
            v2_shamir_share: format!("0x{:032x}", shares[2]),
            v3_shamir_share: format!("0x{:032x}", shares[3]),
            bucket_id,
            slot_in_bucket,
            epoch: self.shielded_ledger.epoch(),
        })
    }

    /// Execute a full epoch rotation:
    /// 1. Live BB84 + Decoy-State QKD link verification (`exchange_key`).
    /// 2. Proactive Secret Sharing refresh across every shielded balance (`proactive_refresh_epoch`).
    /// 3. Proof-of-Pad epoch settlement & reward distribution in [`TokenomicsEngine`].
    pub fn refresh_epoch(&mut self) -> Result<EpochRefreshReceipt, String> {
        let mut qkd_res = self
            .qkd_channel
            .exchange_key(32)
            .map_err(|e| format!("live BB84 QKD check failed: {e}"))?;
        let qber = qkd_res.qber;
        let qkd_sifted_bits = qkd_res.sifted_bits;
        let decoy_yield_ratio = qkd_res.decoy_yield_ratio;
        zeroize_slice(&mut qkd_res.alice_key);
        zeroize_slice(&mut qkd_res.bob_key);

        self.apply_epoch_refresh_with_qkd(qber, qkd_sifted_bits, decoy_yield_ratio)
    }

    /// Apply PSS refresh and tokenomics settlement using QKD telemetry computed outside the mutex.
    pub fn apply_epoch_refresh_with_qkd(
        &mut self,
        qber: f64,
        qkd_sifted_bits: usize,
        decoy_yield_ratio: f64,
    ) -> Result<EpochRefreshReceipt, String> {
        let rollback_cp = self.capture_rollback_checkpoint();
        let new_pss_epoch = self
            .shielded_ledger
            .proactive_refresh_epoch()
            .map_err(|e| format!("PSS epoch refresh failed: {e}"))?;

        self.last_qber = qber;

        // Record PSS refresh & QKD pad availability for online validators and settle PoP epoch.
        self.record_online_validators_contribution(EpochContribution {
            pad_pages_supplied: 4,
            beaver_triples_contributed: 16,
            blocks_finalized: 1,
            pss_refreshes_completed: 1,
        });
        let settlement = self.tokenomics.settle_epoch();
        // H-14: Clear stale in-epoch PoP beacon/quorum/payout/cosign state on epoch settlement
        // so prior-epoch PoP votes never leak into the next epoch!
        self.current_epoch_beacon = None;
        self.epoch_pop_verified_validators.clear();
        self.epoch_pop_payout_targets.clear();
        self.pending_pop_commits
            .retain(|_, (ep, _, _, _, _, _, _)| *ep > settlement.epoch);
        self.cosigned_pop_sessions
            .retain(|&(_, ep)| ep > settlement.epoch);

        self.push_event(format!(
            "EPOCH REFRESH: PSS -> Epoch #{new_pss_epoch} | PoP Epoch #{} settled (subsidy {} vern) | BB84 QBER={:.4}%",
            settlement.epoch,
            settlement.subsidy_minted,
            qber * 100.0
        ));
        if let Err(e) = self.try_persist_snapshot() {
            if let Some(cp) = rollback_cp {
                self.restore_rollback_checkpoint(cp);
            }
            return Err(e);
        }

        Ok(EpochRefreshReceipt {
            pss_epoch: new_pss_epoch,
            settled_tokenomics_epoch: settlement.epoch,
            subsidy_minted_vern: settlement.subsidy_minted,
            fee_rewards_distributed_vern: settlement.fee_rewards_distributed,
            fees_burned_in_epoch_vern: settlement.fees_burned_in_epoch,
            total_burned_vern: settlement.total_burned,
            qber,
            qkd_sifted_bits,
            decoy_yield_ratio,
        })
    }

    /// Effective required LWMA-1 SHA3-256 difficulty for permissionless public CPU mining.
    pub fn public_mining_required_difficulty(&self) -> u64 {
        let min_public_diff = if self.hardened_mode {
            PUBLIC_MINING_MIN_DIFF_HARDENED
        } else {
            PUBLIC_MINING_MIN_DIFF_DEVNET
        };
        self.difficulty_controller
            .current_difficulty()
            .max(min_public_diff)
    }

    /// Deterministic public mining block reward in `vern`, strictly bounded by the remaining
    /// `smooth_epoch_reward(epoch)` budget and cumulative supply ceiling.
    pub fn public_mining_reward_vern(&self) -> u64 {
        let epoch = self.tokenomics.current_epoch();
        let max_epoch = smooth_epoch_reward(epoch);
        let remaining_epoch = max_epoch.saturating_sub(self.tokenomics.minted_in_current_epoch());
        let (eff_epoch, epoch_budget) = if remaining_epoch == 0 {
            let next_ep = epoch.saturating_add(1);
            (next_ep, smooth_epoch_reward(next_ep))
        } else {
            (epoch, remaining_epoch)
        };
        let cap = max_cumulative_supply_at_epoch(eff_epoch);
        let supply_headroom = cap.saturating_sub(self.tokenomics.total_minted());
        PUBLIC_MINING_BLOCK_REWARD_VERN
            .min(epoch_budget)
            .min(supply_headroom)
    }

    /// Compute the strict monotonic lower bound for public mining `solve_timestamp_secs` (CRIT-01).
    /// When `difficulty_controller` has no samples yet (`mtp == 0`), anchors at the wall-clock and
    /// node startup floor (`now_secs - MAX_FUTURE_DRIFT_SECS`) so fabricated `solve_ts = 0` or
    /// ancient timestamps can NEVER seed LWMA-1 and pin difficulty to its floor.
    pub fn public_mining_min_solve_timestamp(&self, now_secs: u64) -> u64 {
        let mtp = self.difficulty_controller.median_time_past();
        if self.difficulty_controller.sample_count() == 0 || mtp == 0 {
            let wall_floor = now_secs.saturating_sub(crate::tokenomics::MAX_FUTURE_DRIFT_SECS);
            let boot_floor = self
                .genesis_boot_ts
                .saturating_sub(crate::tokenomics::MAX_FUTURE_DRIFT_SECS);
            wall_floor.max(boot_floor).max(self.last_public_mining_ts)
        } else {
            mtp.max(self.last_public_mining_ts)
        }
    }

    /// Validate a PoW-committed `solve_timestamp_secs` against BOTH the monotonic floor
    /// (`>= min_solve_ts`, anchored even when `mtp == 0` and `>= last_public_mining_ts`) AND the
    /// bounded future skew ceiling (`<= now_secs + MAX_FUTURE_DRIFT_SECS`) (CRIT-01).
    pub fn validate_public_mining_timestamp(
        &self,
        solve_ts: u64,
        now_secs: u64,
    ) -> Result<(), &'static str> {
        let max_ts = now_secs.saturating_add(crate::tokenomics::MAX_FUTURE_DRIFT_SECS);
        if solve_ts > max_ts {
            return Err("solve_timestamp_secs exceeds wall_clock + MAX_FUTURE_DRIFT_SECS");
        }
        let min_ts = self.public_mining_min_solve_timestamp(now_secs);
        if solve_ts < min_ts {
            return Err("solve_timestamp_secs is below monotonic LWMA-1 timestamp floor");
        }
        Ok(())
    }

    /// JSON work template for `GET /mine/work` (and `409 Conflict` resync responses).
    pub fn public_mining_work_json(&self) -> String {
        let height = self.public_mining_height;
        let epoch = self.tokenomics.current_epoch();
        let challenge = compute_public_mining_challenge(self.chain_id, height, &self.prev_work_hash);
        let diff = self.public_mining_required_difficulty();
        let reward = self.public_mining_reward_vern();
        let enabled = !self.is_safety_or_kernel_frozen();
        let now_secs = now_unix_secs();
        let min_ts = self.public_mining_min_solve_timestamp(now_secs);
        let suggested_ts = now_secs.max(min_ts);
        format!(
            concat!(
                "{{",
                "\"mining_enabled\":{},",
                "\"height\":{},",
                "\"epoch\":{},",
                "\"challenge_hex\":\"{}\",",
                "\"prev_work_hash\":\"{}\",",
                "\"network_difficulty\":{},",
                "\"reward_vern\":{},",
                "\"solve_timestamp_secs\":{},",
                "\"min_solve_timestamp_secs\":{},",
                "\"hardened_mode\":{}",
                "}}"
            ),
            enabled,
            height,
            epoch,
            hex_encode(&challenge),
            hex_encode(&self.prev_work_hash),
            diff,
            reward,
            suggested_ts,
            min_ts,
            self.hardened_mode,
        )
    }

    /// Whether ASI compute-cartel anti-monopolization guards are enforced on `POST /mine/submit`.
    #[inline]
    pub fn mining_anti_cartel_enforced(&self) -> bool {
        self.hardened_mode || self.config.enforce_mining_anti_cartel
    }

    /// Record an accepted public mining block winner into the bounded 16-block sliding window.
    pub fn record_recent_public_miner(&mut self, payout_address: String, timestamp_secs: u64) {
        if self.recent_public_miners.len() >= PUBLIC_MINING_ANTI_CARTEL_WINDOW {
            self.recent_public_miners.pop_front();
        }
        self.recent_public_miners
            .push_back((payout_address, timestamp_secs));
    }

    /// Count distinct payout addresses present in the recent 16-block public mining window.
    pub fn unique_public_miners_in_window(&self) -> usize {
        let mut unique: BTreeSet<&str> = BTreeSet::new();
        for (addr, _) in &self.recent_public_miners {
            unique.insert(addr.as_str());
        }
        unique.len()
    }

    /// Render Prometheus 0.0.4 text exposition metrics for `GET /metrics`.
    pub fn prometheus_metrics(&self) -> String {
        let verified_peers = self
            .external_peers
            .values()
            .filter(|p| p.verified_healthy)
            .count();
        let announced_peers = self.external_peers.len();
        let active_validators = self.bft.online_ids().len();
        let safety_frozen = u8::from(self.is_safety_or_kernel_frozen());
        let hardened = u8::from(self.hardened_mode);
        let uptime_secs = self.started_at.elapsed().as_secs();
        let net_diff = self.public_mining_required_difficulty();
        let unique_miners_window = self.unique_public_miners_in_window();
        format!(
            concat!(
                "# HELP vernam_block_height Total finalized blocks on this Vernam node.\n",
                "# TYPE vernam_block_height counter\n",
                "vernam_block_height {}\n",
                "# HELP vernam_public_mining_height Current permissionless LWMA-1 public mining height.\n",
                "# TYPE vernam_public_mining_height counter\n",
                "vernam_public_mining_height {}\n",
                "# HELP vernam_public_mining_unique_miners_window Distinct payout addresses in the recent 16-block public mining window.\n",
                "# TYPE vernam_public_mining_unique_miners_window gauge\n",
                "vernam_public_mining_unique_miners_window {}\n",
                "# HELP vernam_safety_frozen 1 if Emergency Safety Freeze is active, else 0.\n",
                "# TYPE vernam_safety_frozen gauge\n",
                "vernam_safety_frozen {}\n",
                "# HELP vernam_peers_verified Number of outbound-verified healthy external peers.\n",
                "# TYPE vernam_peers_verified gauge\n",
                "vernam_peers_verified {}\n",
                "# HELP vernam_peers_announced Total external peers tracked in peer table.\n",
                "# TYPE vernam_peers_announced gauge\n",
                "vernam_peers_announced {}\n",
                "# HELP vernam_circulating_supply_vern Current circulating VRNM supply in vern.\n",
                "# TYPE vernam_circulating_supply_vern gauge\n",
                "vernam_circulating_supply_vern {}\n",
                "# HELP vernam_total_burned_vern Cumulative permanently burned VRNM in vern.\n",
                "# TYPE vernam_total_burned_vern counter\n",
                "vernam_total_burned_vern {}\n",
                "# HELP vernam_total_minted_vern Cumulative minted VRNM supply in vern.\n",
                "# TYPE vernam_total_minted_vern counter\n",
                "vernam_total_minted_vern {}\n",
                "# HELP vernam_network_difficulty Current LWMA-1 network mining difficulty.\n",
                "# TYPE vernam_network_difficulty gauge\n",
                "vernam_network_difficulty {}\n",
                "# HELP vernam_active_validators Number of online active BFT validators.\n",
                "# TYPE vernam_active_validators gauge\n",
                "vernam_active_validators {}\n",
                "# HELP vernam_hardened_mode 1 if node runs in hardened mode, else 0.\n",
                "# TYPE vernam_hardened_mode gauge\n",
                "vernam_hardened_mode {}\n",
                "# HELP vernam_uptime_seconds Node process uptime in seconds.\n",
                "# TYPE vernam_uptime_seconds counter\n",
                "vernam_uptime_seconds {}\n",
                "# HELP vernam_express_txs Total settled Express transactions including committed waves.\n",
                "# TYPE vernam_express_txs counter\n",
                "vernam_express_txs {}\n",
                "# HELP vernam_wave_height Total committed authenticated binary waves.\n",
                "# TYPE vernam_wave_height counter\n",
                "vernam_wave_height {}\n",
                "# HELP vernam_wave_txs_committed Total transactions committed via authenticated binary waves.\n",
                "# TYPE vernam_wave_txs_committed counter\n",
                "vernam_wave_txs_committed {}\n",
                "# HELP vernam_wave_sessions_active Active WOTS+-delegated wave sessions.\n",
                "# TYPE vernam_wave_sessions_active gauge\n",
                "vernam_wave_sessions_active {}\n",
            ),
            self.blocks_finalized,
            self.public_mining_height,
            unique_miners_window,
            safety_frozen,
            verified_peers,
            announced_peers,
            self.tokenomics.circulating_supply(),
            self.tokenomics.total_burned(),
            self.tokenomics.total_minted(),
            net_diff,
            active_validators,
            hardened,
            uptime_secs,
            self.express_txs,
            self.wave_engine.wave_height,
            self.wave_engine.wave_txs_committed,
            self.wave_engine.active_sessions_count(),
        )
    }

    /// Serialize complete live node telemetry as JSON for `GET /status`.
    pub fn status_json(&self) -> String {
        let active_validators = self.bft.online_ids().len();
        let qkd_status = self.qkd_channel.status("testnet-mesh");
        let public_mining_diff = self.public_mining_required_difficulty();
        let public_mining_reward = self.public_mining_reward_vern();
        let public_mining_enabled = !self.is_safety_or_kernel_frozen();

        let mut validators_json = String::from("[");
        for (i, v) in self.bft.validators.iter().enumerate() {
            if i > 0 {
                validators_json.push(',');
            }
            let vault = self.tokenomics.vault(v.id as u64);
            let (status_str, bond, rewards, voting_power) = match vault {
                Some(vlt) => (
                    validator_status_str(vlt.status),
                    vlt.bond,
                    vlt.reward_balance,
                    vlt.voting_power(),
                ),
                None => ("Unknown", 0, 0, 0),
            };
            let wot_verified = self.wot_registry.is_verified(v.id);
            validators_json.push_str(&format!(
                "{{\"id\":{},\"label\":\"V{}\",\"online\":{},\"height\":{},\"status\":\"{}\",\"voting_power\":{},\"bond_vern\":{},\"reward_balance_vern\":{},\"wot_verified\":{}}}",
                v.id, v.id, v.online, v.ledger.height, status_str, voting_power, bond, rewards, wot_verified
            ));
        }
        validators_json.push(']');

        let mut events_json = String::from("[");
        for (i, ev) in self.recent_events.iter().enumerate() {
            if i > 0 {
                events_json.push(',');
            }
            events_json.push('"');
            events_json.push_str(&json_escape(ev));
            events_json.push('"');
        }
        events_json.push(']');

        format!(
            concat!(
                "{{",
                "\"blocks_finalized\":{},",
                "\"public_mining_height\":{},",
                "\"public_mining_difficulty\":{},",
                "\"public_mining_reward_vern\":{},",
                "\"public_mining_enabled\":{},",
                "\"express_txs\":{},",
                "\"shielded_txs\":{},",
                "\"pss_epoch\":{},",
                "\"tokenomics_epoch\":{},",
                "\"total_burned_vern\":{},",
                "\"circulating_supply_vern\":{},",
                "\"total_minted_vern\":{},",
                "\"faucet_treasury_remaining_vern\":{},",
                "\"network_difficulty\":{},",
                "\"last_qber\":{:.6},",
                "\"qkd_delivered_bytes\":{},",
                "\"active_validators\":{},",
                "\"verified_humans\":{},",
                "\"beaver_pool_remaining\":{},",
                "\"num_buckets\":{},",
                "\"bucket_size\":{},",
                "\"max_accounts\":{},",
                "\"persistence_enabled\":{},",
                "\"hardened_mode\":{},",
                "\"allow_dev_faucet\":{},",
                "\"safety_frozen\":{},",
                "\"wave_height\":{},",
                "\"wave_txs_committed\":{},",
                "\"wave_sessions_active\":{},",
                "\"wave_total_supply_vern\":{},",
                "\"wave_conserved_supply_vern\":{},",
                "\"wave_total_burned_vern\":{},",
                "\"wave_state_digest\":\"{}\",",
                "\"validators\":{},",
                "\"recent_events\":{}",
                "}}"
            ),
            self.blocks_finalized,
            self.public_mining_height,
            public_mining_diff,
            public_mining_reward,
            public_mining_enabled,
            self.express_txs,
            self.shielded_txs,
            self.shielded_ledger.epoch(),
            self.tokenomics.current_epoch(),
            self.tokenomics.total_burned(),
            self.tokenomics.circulating_supply(),
            self.tokenomics.total_minted(),
            self.faucet_treasury_remaining_vern,
            self.difficulty_controller.current_difficulty(),
            self.last_qber,
            qkd_status.total_delivered_bytes,
            active_validators,
            self.wot_registry.verified_count(),
            self.beaver_pool.len(),
            self.shielded_ledger.num_buckets(),
            self.shielded_ledger.bucket_size(),
            self.config.max_accounts,
            self.store.is_some(),
            self.hardened_mode,
            self.allow_dev_faucet,
            !public_mining_enabled,
            self.wave_engine.wave_height,
            self.wave_engine.wave_txs_committed,
            self.wave_engine.active_sessions_count(),
            self.wave_engine.total_supply,
            self.wave_engine.sum_conserved_supply(),
            self.wave_engine.total_burned,
            hex_encode_32(&self.wave_engine.canonical_state_digest()),
            validators_json,
            events_json,
        )
    }
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn validator_status_str(status: ValidatorStatus) -> &'static str {
    match status {
        ValidatorStatus::Active => "Active",
        ValidatorStatus::Offline => "Offline",
        ValidatorStatus::Jailed => "Jailed",
        ValidatorStatus::Ejected => "Ejected",
        ValidatorStatus::Probation => "Probation",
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

// ============================================================================
// 3. Zero-Dependency Flat JSON Parser & Escaper
// ============================================================================

/// Escape a string for safe inclusion inside a JSON string literal.
pub fn json_escape(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 8);
    for ch in input.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

/// Scan a JSON string literal starting at `bytes[start] == b'"'`, returning the byte offset
/// immediately AFTER the closing `"` if well-formed, or `None` if unterminated/invalid.
fn scan_json_string(bytes: &[u8], start: usize) -> Option<usize> {
    let len = bytes.len();
    if start >= len || bytes[start] != b'"' {
        return None;
    }
    let mut i = start + 1;
    while i < len {
        let b = bytes[i];
        if b < 0x20 {
            // Unescaped ASCII control characters (including NUL, CR, LF) are invalid in JSON strings.
            return None;
        }
        if b == b'\\' {
            i += 1;
            if i >= len {
                return None;
            }
            match bytes[i] {
                b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {
                    i += 1;
                }
                b'u' => {
                    if i + 5 > len {
                        return None;
                    }
                    for &hx in &bytes[i + 1..i + 5] {
                        if !hx.is_ascii_hexdigit() {
                            return None;
                        }
                    }
                    i += 5;
                }
                _ => return None,
            }
            continue;
        }
        if b == b'"' {
            return Some(i + 1);
        }
        i += 1;
    }
    None
}

/// Unescape a validated JSON string literal (`"..."` including quotes) into a `String`.
fn unescape_json_string_literal(raw: &str) -> Option<String> {
    let bytes = raw.as_bytes();
    let end = scan_json_string(bytes, 0)?;
    let inner = &raw[1..end - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if (ch as u32) < 0x20 {
            return None;
        }
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        match chars.next()? {
            '"' => out.push('"'),
            '\\' => out.push('\\'),
            '/' => out.push('/'),
            'b' => out.push('\u{0008}'),
            'f' => out.push('\u{000c}'),
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            'u' => {
                let mut hex = [0u8; 4];
                for slot in &mut hex {
                    let c = chars.next()?;
                    if !c.is_ascii_hexdigit() {
                        return None;
                    }
                    *slot = c as u8;
                }
                let hex_str = std::str::from_utf8(&hex).ok()?;
                let code = u32::from_str_radix(hex_str, 16).ok()?;
                let decoded = char::from_u32(code)?;
                out.push(decoded);
            }
            _ => return None,
        }
    }
    Some(out)
}

/// Skip one JSON value starting at `bytes[start]` iteratively (zero recursion, bounded depth).
fn skip_json_value(bytes: &[u8], start: usize) -> Option<usize> {
    let len = bytes.len();
    if start >= len {
        return None;
    }
    match bytes[start] {
        b'"' => scan_json_string(bytes, start),
        b'{' | b'[' => {
            let mut stack = [0u8; MAX_JSON_DEPTH];
            let mut depth = 0usize;
            let mut i = start;
            while i < len {
                match bytes[i] {
                    b'"' => {
                        i = scan_json_string(bytes, i)?;
                    }
                    b'{' => {
                        if depth >= MAX_JSON_DEPTH {
                            return None;
                        }
                        stack[depth] = b'}';
                        depth += 1;
                        i += 1;
                    }
                    b'[' => {
                        if depth >= MAX_JSON_DEPTH {
                            return None;
                        }
                        stack[depth] = b']';
                        depth += 1;
                        i += 1;
                    }
                    b'}' | b']' => {
                        if depth == 0 || stack[depth - 1] != bytes[i] {
                            return None;
                        }
                        depth -= 1;
                        i += 1;
                        if depth == 0 {
                            return Some(i);
                        }
                    }
                    b if b < 0x20 && !matches!(b, b' ' | b'\t' | b'\r' | b'\n') => return None,
                    _ => {
                        i += 1;
                    }
                }
            }
            None
        }
        _ => {
            let mut i = start;
            while i < len && !matches!(bytes[i], b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n')
            {
                if bytes[i] < 0x20 {
                    return None;
                }
                i += 1;
            }
            if i == start { None } else { Some(i) }
        }
    }
}

/// Find the byte slice starting at the value of a top-level `"key": <value>` entry inside a JSON
/// object, rejecting key-substring spoofing, nested-object spoofing, string-embedded keys, and
/// excessive nesting depth (> `MAX_JSON_DEPTH`).
fn find_json_value_start<'a>(json: &'a str, key: &str) -> Option<&'a str> {
    let bytes = json.as_bytes();
    let len = bytes.len();
    let mut i = 0;

    while i < len && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i >= len || bytes[i] != b'{' {
        return None;
    }
    i += 1;

    loop {
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len || bytes[i] == b'}' {
            return None;
        }
        // Key MUST begin with '"' immediately after '{' or ',' (+ whitespace).
        if bytes[i] != b'"' {
            return None;
        }
        let key_end = scan_json_string(bytes, i)?;
        let raw_key_inner = &json[i + 1..key_end - 1];
        let matched = if !raw_key_inner.contains('\\') {
            raw_key_inner == key
        } else {
            unescape_json_string_literal(&json[i..key_end]).as_deref() == Some(key)
        };
        i = key_end;

        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len || bytes[i] != b':' {
            return None;
        }
        i += 1;
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            return None;
        }
        if matched {
            return Some(&json[i..]);
        }

        i = skip_json_value(bytes, i)?;
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len || bytes[i] == b'}' {
            return None;
        }
        if bytes[i] != b',' {
            return None;
        }
        i += 1;
    }
}

/// Parse an unsigned 64-bit integer value for top-level `key` from a JSON object.
pub fn parse_json_u64(json: &str, key: &str) -> Option<u64> {
    let rest = find_json_value_start(json, key)?;
    let bytes = rest.as_bytes();
    if bytes.is_empty() || !bytes[0].is_ascii_digit() {
        return None;
    }
    let mut end = 0;
    while end < bytes.len() && bytes[end].is_ascii_digit() {
        end += 1;
    }
    // Reject trailing non-delimiter characters like `123abc` or `12.5`.
    if end < bytes.len() {
        let next = bytes[end];
        if !matches!(next, b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n') {
            return None;
        }
    }
    rest[..end].parse::<u64>().ok()
}

/// Parse a string value for top-level `key` from a JSON object.
pub fn parse_json_str(json: &str, key: &str) -> Option<String> {
    let rest = find_json_value_start(json, key)?;
    let bytes = rest.as_bytes();
    let end = scan_json_string(bytes, 0)?;
    // Verify clean delimiter after the closing quote.
    let mut k = end;
    while k < bytes.len() && bytes[k].is_ascii_whitespace() {
        k += 1;
    }
    if k < bytes.len() && !matches!(bytes[k], b',' | b'}' | b']') {
        return None;
    }
    unescape_json_string_literal(&rest[..end])
}

/// Parse a top-level JSON array of strings (`["a", "b", ...]`), bounded by `max_items`.
pub fn parse_json_str_array(json: &str, key: &str, max_items: usize) -> Option<Vec<String>> {
    let rest = find_json_value_start(json, key)?;
    let bytes = rest.as_bytes();
    if bytes.is_empty() || bytes[0] != b'[' {
        return None;
    }
    let len = bytes.len();
    let mut i = 1;
    let mut items = Vec::new();
    while i < len && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i < len && bytes[i] == b']' {
        return Some(items);
    }
    loop {
        if items.len() >= max_items {
            return None;
        }
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len || bytes[i] != b'"' {
            return None;
        }
        let end = scan_json_string(bytes, i)?;
        items.push(unescape_json_string_literal(&rest[i..end])?);
        i = end;
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            return None;
        }
        if bytes[i] == b']' {
            return Some(items);
        }
        if bytes[i] != b',' {
            return None;
        }
        i += 1;
    }
}

/// Parse a top-level JSON array of unsigned 64-bit integers (`[1, 2, ...]`), bounded by `max_items`.
pub fn parse_json_u64_array(json: &str, key: &str, max_items: usize) -> Option<Vec<u64>> {
    let rest = find_json_value_start(json, key)?;
    let bytes = rest.as_bytes();
    if bytes.is_empty() || bytes[0] != b'[' {
        return None;
    }
    let len = bytes.len();
    let mut i = 1;
    let mut items = Vec::new();
    while i < len && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i < len && bytes[i] == b']' {
        return Some(items);
    }
    loop {
        if items.len() >= max_items {
            return None;
        }
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len || !bytes[i].is_ascii_digit() {
            return None;
        }
        let start = i;
        while i < len && bytes[i].is_ascii_digit() {
            i += 1;
        }
        let v = rest[start..i].parse::<u64>().ok()?;
        items.push(v);
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            return None;
        }
        if bytes[i] == b']' {
            return Some(items);
        }
        if bytes[i] != b',' {
            return None;
        }
        i += 1;
    }
}

#[inline]
fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Parse a hex-encoded `u128` scalar (accepting optional `"0x"` / `"0X"` prefix).
pub fn parse_hex_u128(s: &str) -> Option<u128> {
    let trimmed = s.trim();
    let hex = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    if hex.is_empty() || hex.len() > 32 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u128::from_str_radix(hex, 16).ok()
}

/// Parse an exact 16-byte (32-hex-char) Carter-Wegman tag (accepting optional `"0x"` prefix).
pub fn parse_hex_16(s: &str) -> Option<[u8; 16]> {
    let trimmed = s.trim();
    let hex = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    let bytes = hex.as_bytes();
    if bytes.len() != 32 {
        return None;
    }
    let mut out = [0u8; 16];
    for i in 0..16 {
        let hi = hex_nibble(bytes[i * 2])?;
        let lo = hex_nibble(bytes[i * 2 + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Some(out)
}

/// Parse a 64-char hex string (with optional `0x` prefix) into `[u8; 32]`.
pub fn parse_hex_32(s: &str) -> Option<[u8; 32]> {
    let trimmed = s.trim();
    let hex = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = hex_nibble(bytes[i * 2])?;
        let lo = hex_nibble(bytes[i * 2 + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Some(out)
}

/// Parse an even-length hex byte string (accepting optional `"0x"` prefix).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn parse_hex_bytes(s: &str) -> Option<Vec<u8>> {
    let trimmed = s.trim();
    let hex = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    let bytes = hex.as_bytes();
    if bytes.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

// ============================================================================
// 3B. Bounded Per-IP Rate Limiter & P2P Subnet Diversity Helpers
// ============================================================================

#[derive(Debug, Clone)]
struct IpWindowEntry {
    window_start: Instant,
    count: u32,
    last_seen_seq: u64,
}

/// Zero-dependency, memory-bounded per-IP fixed-window rate limiter.
///
/// Caps tracked distinct client IPs at `max_tracked_ips` (default [`MAX_TRACKED_IPS`] = 4096)
/// with oldest-entry eviction so an IP-spoofing flood can never OOM the server.
#[derive(Debug)]
pub struct IpRateLimiter {
    entries: HashMap<IpAddr, IpWindowEntry>,
    order: VecDeque<(IpAddr, u64)>,
    seq: u64,
    max_requests_per_window: u32,
    window: Duration,
    max_tracked_ips: usize,
}

impl IpRateLimiter {
    /// Create a rate limiter allowing `max_requests_per_sec` per 1-second window per IP,
    /// capped at [`MAX_TRACKED_IPS`] tracked IPs.
    pub fn new(max_requests_per_sec: u32) -> Self {
        Self::with_config(
            max_requests_per_sec,
            Duration::from_secs(1),
            MAX_TRACKED_IPS,
        )
    }

    /// Create a rate limiter with custom window size and IP tracking capacity.
    pub fn with_config(
        max_requests_per_window: u32,
        window: Duration,
        max_tracked_ips: usize,
    ) -> Self {
        let cap = max_tracked_ips.max(1);
        Self {
            entries: HashMap::new(),
            order: VecDeque::new(),
            seq: 0,
            max_requests_per_window,
            window,
            max_tracked_ips: cap,
        }
    }

    /// Update the per-window request limit dynamically.
    pub fn set_limit(&mut self, max_requests_per_window: u32) {
        self.max_requests_per_window = max_requests_per_window;
    }

    /// Number of distinct client IPs currently tracked in memory.
    pub fn tracked_ips(&self) -> usize {
        self.entries.len()
    }

    /// Check whether a request from `ip` is allowed at the current wall-clock time.
    pub fn allow(&mut self, ip: IpAddr) -> bool {
        self.allow_at(ip, Instant::now())
    }

    /// Deterministic rate-limit check at explicit timestamp `now` (ideal for unit tests).
    pub fn allow_at(&mut self, ip: IpAddr, now: Instant) -> bool {
        if self.max_requests_per_window == 0 {
            return false;
        }
        self.seq = self.seq.wrapping_add(1);
        let seq = self.seq;

        if let Some(entry) = self.entries.get_mut(&ip) {
            entry.last_seen_seq = seq;
            self.order.push_back((ip, seq));
            let allowed = if now.saturating_duration_since(entry.window_start) >= self.window {
                entry.window_start = now;
                entry.count = 1;
                true
            } else if entry.count < self.max_requests_per_window {
                entry.count += 1;
                true
            } else {
                false
            };
            self.compact_order_if_needed();
            return allowed;
        }

        if self.entries.len() >= self.max_tracked_ips {
            self.evict_oldest();
        }
        self.entries.insert(
            ip,
            IpWindowEntry {
                window_start: now,
                count: 1,
                last_seen_seq: seq,
            },
        );
        self.order.push_back((ip, seq));
        self.compact_order_if_needed();
        true
    }

    fn evict_oldest(&mut self) {
        while let Some((cand_ip, cand_seq)) = self.order.pop_front() {
            let is_live = self
                .entries
                .get(&cand_ip)
                .is_some_and(|e| e.last_seen_seq == cand_seq);
            if is_live {
                self.entries.remove(&cand_ip);
                return;
            }
        }
        if let Some(oldest_ip) = self
            .entries
            .iter()
            .min_by_key(|(_, e)| e.last_seen_seq)
            .map(|(&ip, _)| ip)
        {
            self.entries.remove(&oldest_ip);
        }
    }

    fn compact_order_if_needed(&mut self) {
        if self.order.len() > self.max_tracked_ips.saturating_mul(2) {
            let entries = &self.entries;
            self.order.retain(|(ip, seq)| {
                entries
                    .get(ip)
                    .is_some_and(|e| e.last_seen_seq == *seq)
            });
        }
    }
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone, PartialEq, Eq)]
enum PeerSubnetKey {
    V4([u8; 3]),
    V6([u16; 3]),
    Host(String),
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn parse_peer_host_port(addr: &str) -> Result<(&str, u16), &'static str> {
    if addr.is_empty()
        || addr.len() > MAX_PEER_ADDR_LEN
        || addr.chars().any(|c| c.is_whitespace() || c.is_control())
    {
        return Err("malformed peer 'addr'");
    }
    let (host, port_str) = if let Some(rest) = addr.strip_prefix('[') {
        rest.split_once("]:").ok_or("malformed peer 'addr'")?
    } else {
        let (h, p) = addr.rsplit_once(':').ok_or("malformed peer 'addr'")?;
        if h.contains(':') {
            return Err("malformed peer 'addr'");
        }
        (h, p)
    };
    if host.is_empty()
        || host
            .chars()
            .any(|c| !(c.is_ascii_alphanumeric() || matches!(c, '.' | '-' | ':')))
    {
        return Err("malformed peer 'addr'");
    }
    let port = port_str.parse::<u16>().map_err(|_| "malformed peer 'addr'")?;
    if port == 0 {
        return Err("malformed peer 'addr'");
    }
    Ok((host, port))
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn is_ssrf_blocked_v4(v4: Ipv4Addr) -> bool {
    v4.is_link_local()
        || v4.is_multicast()
        || v4.is_unspecified()
        || v4.is_broadcast()
        || v4.octets() == [169, 254, 169, 254]
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn is_ssrf_blocked_host(host: &str) -> bool {
    if let Ok(ip) = host.parse::<IpAddr>() {
        return match ip {
            IpAddr::V4(v4) => is_ssrf_blocked_v4(v4),
            IpAddr::V6(v6) => {
                v6.is_multicast()
                    || v6.is_unspecified()
                    || (v6.segments()[0] & 0xffc0) == 0xfe80
                    || v6.to_ipv4_mapped().is_some_and(is_ssrf_blocked_v4)
            }
        };
    }
    false
}

/// Canonical SHA3-256 signing digest for `POST /pop/commit` (`VRNM_HTTP_POP_COMMIT_V3`, C-04, C-06).
/// Cryptographically binds `validator_id`, `epoch`, `pad_pages_mined`, `beaver_triples_mined`,
/// EVERY `page_digest`, `batch_commitment`, EVERY `beaver_triple_digest`, and `beaver_commitment`,
/// eliminating zero-key polynomial collision MITM auto-slashing.
#[allow(clippy::too_many_arguments)]
pub fn pop_http_commit_sign_bytes(
    validator_id: u64,
    epoch: u64,
    pad_pages_mined: usize,
    beaver_triples_mined: usize,
    page_digests: &[[u8; 32]],
    batch_commitment: &[u8; 32],
    beaver_triple_digests: &[[u8; 32]],
    beaver_commitment: &[u8; 32],
) -> [u8; 32] {
    let mut digest_buf = Vec::with_capacity(
        16 + (page_digests.len() + beaver_triple_digests.len()) * 32,
    );
    digest_buf.extend_from_slice(&(page_digests.len() as u64).to_le_bytes());
    for d in page_digests {
        digest_buf.extend_from_slice(d);
    }
    digest_buf.extend_from_slice(&(beaver_triple_digests.len() as u64).to_le_bytes());
    for d in beaver_triple_digests {
        digest_buf.extend_from_slice(d);
    }
    let digests_hash = sha3_256(&digest_buf);
    domain_digest_256(
        b"VRNM_HTTP_POP_COMMIT_V3",
        &[
            &validator_id.to_le_bytes(),
            &epoch.to_le_bytes(),
            &(pad_pages_mined as u64).to_le_bytes(),
            &(beaver_triples_mined as u64).to_le_bytes(),
            batch_commitment,
            beaver_commitment,
            &digests_hash,
        ],
    )
}

/// Canonical wire tag for `PopTransportProvenance` bound into both `VRNM_HTTP_POP_SUBMIT_V4`
/// (`H-15`) and `VRNM_POP_RECEIPT_V3`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub const fn pop_provenance_wire_tag(provenance: PopTransportProvenance) -> u8 {
    match provenance {
        PopTransportProvenance::SimulatedDevnet => 0,
        PopTransportProvenance::Tier1EtsiQkd => 1,
        PopTransportProvenance::Tier2MultiPath => 2,
        PopTransportProvenance::Tier3Bsm => 3,
        PopTransportProvenance::Tier4CourierVault => 4,
    }
}

/// Canonical SHA3-256 signing digest for `POST /pop/submit` (`VRNM_HTTP_POP_SUBMIT_V4`, C-04, C-05,
/// C-06, H-15). Binds QKD yield telemetry (`signal_yield`, `decoy_yield`, `vacuum_yield`) and
/// transport `provenance_tag` so Byzantine counterparties and MITMs can never downgrade provenance
/// or tamper yields under the provider's signature.
#[allow(clippy::too_many_arguments)]
pub fn pop_http_submit_sign_bytes(
    validator_id: u64,
    epoch: u64,
    pad_pages_mined: usize,
    beaver_triples_mined: usize,
    audited_pad_index: u64,
    audited_triple_index: u64,
    raw_samples: &[Vec<u8>],
    sacrificed_a: u128,
    sacrificed_b: u128,
    sacrificed_c: u128,
    page_digests: &[u128],
    batch_commitment: &[u8; 16],
    sample_commitment_tag: &[u8; 16],
    challenged_slots_tag: &[u8; 16],
    qber_bits: u64,
    sifted_bits: u64,
    signal_yield_bits: u64,
    decoy_yield_bits: u64,
    vacuum_yield_bits: u64,
    decoy_ratio_bits: u64,
    y1_bits: u64,
    counterparty_id: u64,
    pages_commitment_root: &[u8; 32],
    beaver_commitment_root: &[u8; 32],
    counterparty_mac: &[u8; 16],
    blocks_finalized: u64,
    pss_refreshes_completed: u64,
    raw_payout_str: &str,
    diff_nonce_opt: Option<u64>,
    provenance_tag: Option<u8>,
) -> [u8; 32] {
    let mut submit_preimage = Vec::with_capacity(640);
    submit_preimage.extend_from_slice(b"VRNM_HTTP_POP_SUBMIT_V4");
    submit_preimage.extend_from_slice(&validator_id.to_le_bytes());
    submit_preimage.extend_from_slice(&epoch.to_le_bytes());
    submit_preimage.extend_from_slice(&(pad_pages_mined as u64).to_le_bytes());
    submit_preimage.extend_from_slice(&(beaver_triples_mined as u64).to_le_bytes());
    submit_preimage.extend_from_slice(&audited_pad_index.to_le_bytes());
    submit_preimage.extend_from_slice(&audited_triple_index.to_le_bytes());
    submit_preimage.extend_from_slice(&(raw_samples.len() as u64).to_le_bytes());
    for s in raw_samples {
        submit_preimage.extend_from_slice(&(s.len() as u64).to_le_bytes());
        submit_preimage.extend_from_slice(s);
    }
    submit_preimage.extend_from_slice(&sacrificed_a.to_le_bytes());
    submit_preimage.extend_from_slice(&sacrificed_b.to_le_bytes());
    submit_preimage.extend_from_slice(&sacrificed_c.to_le_bytes());
    submit_preimage.extend_from_slice(&(page_digests.len() as u64).to_le_bytes());
    for d in page_digests {
        submit_preimage.extend_from_slice(&d.to_le_bytes());
    }
    submit_preimage.extend_from_slice(batch_commitment);
    submit_preimage.extend_from_slice(sample_commitment_tag);
    submit_preimage.extend_from_slice(challenged_slots_tag);
    submit_preimage.extend_from_slice(&qber_bits.to_le_bytes());
    submit_preimage.extend_from_slice(&sifted_bits.to_le_bytes());
    submit_preimage.extend_from_slice(&signal_yield_bits.to_le_bytes());
    submit_preimage.extend_from_slice(&decoy_yield_bits.to_le_bytes());
    submit_preimage.extend_from_slice(&vacuum_yield_bits.to_le_bytes());
    submit_preimage.extend_from_slice(&decoy_ratio_bits.to_le_bytes());
    submit_preimage.extend_from_slice(&y1_bits.to_le_bytes());
    submit_preimage.extend_from_slice(&counterparty_id.to_le_bytes());
    submit_preimage.extend_from_slice(pages_commitment_root);
    submit_preimage.extend_from_slice(beaver_commitment_root);
    submit_preimage.extend_from_slice(counterparty_mac);
    submit_preimage.extend_from_slice(&blocks_finalized.to_le_bytes());
    submit_preimage.extend_from_slice(&pss_refreshes_completed.to_le_bytes());
    submit_preimage.extend_from_slice(&(raw_payout_str.len() as u64).to_le_bytes());
    submit_preimage.extend_from_slice(raw_payout_str.as_bytes());
    submit_preimage.extend_from_slice(&diff_nonce_opt.unwrap_or(0).to_le_bytes());
    submit_preimage.push(u8::from(diff_nonce_opt.is_some()));
    submit_preimage.push(u8::from(provenance_tag.is_some()));
    submit_preimage.push(provenance_tag.unwrap_or(0));
    sha3_256(&submit_preimage)
}

/// H-23: Canonical counterparty receipt + provenance signing bytes (`VRNM_POP_RECEIPT_V3`),
/// matching [`crate::pop_mining::AuthenticatedPopSubmission::receipt_sign_bytes`] so
/// `POST /pop/submit` cryptographically verifies counterparty attestation and attributes
/// tampered `counterparty_mac` exclusively to the malicious counterparty (slashing them 50%
/// instead of framing the honest provider!).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub fn pop_http_receipt_sign_bytes(
    peer_receipt: &BilateralDeliveryReceipt,
    provenance: PopTransportProvenance,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(232);
    out.extend_from_slice(b"VRNM_POP_RECEIPT_V3");
    out.extend_from_slice(&peer_receipt.provider_id.to_le_bytes());
    out.extend_from_slice(&peer_receipt.counterparty_id.to_le_bytes());
    out.extend_from_slice(&peer_receipt.epoch.to_le_bytes());
    out.extend_from_slice(&(peer_receipt.pad_pages_delivered as u64).to_le_bytes());
    out.extend_from_slice(&(peer_receipt.beaver_triples_delivered as u64).to_le_bytes());
    out.extend_from_slice(&peer_receipt.pages_commitment_root);
    out.extend_from_slice(&peer_receipt.beaver_commitment_root);
    out.extend_from_slice(&peer_receipt.observed_qkd.qber.to_bits().to_le_bytes());
    // CRIT-6: Exact bit-for-bit parity with `BilateralDeliveryReceipt::compute_mac` and
    // `AuthenticatedPopSubmission::receipt_sign_bytes` so a malicious provider can NEVER alter
    // `sifted_bits` (or yields) after receiving an honest counterparty signature to frame/slash!
    out.extend_from_slice(&(peer_receipt.observed_qkd.sifted_bits as u64).to_le_bytes());
    out.extend_from_slice(&peer_receipt.observed_qkd.signal_yield.to_bits().to_le_bytes());
    out.extend_from_slice(&peer_receipt.observed_qkd.decoy_yield.to_bits().to_le_bytes());
    out.extend_from_slice(&peer_receipt.observed_qkd.vacuum_yield.to_bits().to_le_bytes());
    out.extend_from_slice(
        &peer_receipt
            .observed_qkd
            .decoy_yield_ratio
            .to_bits()
            .to_le_bytes(),
    );
    out.extend_from_slice(
        &peer_receipt
            .observed_qkd
            .single_photon_yield_lower_bound
            .to_bits()
            .to_le_bytes(),
    );
    out.extend_from_slice(&peer_receipt.counterparty_mac);
    let prov_tag: u8 = match provenance {
        PopTransportProvenance::Tier1EtsiQkd => 1,
        PopTransportProvenance::Tier2MultiPath => 2,
        PopTransportProvenance::Tier3Bsm => 3,
        PopTransportProvenance::Tier4CourierVault => 4,
        PopTransportProvenance::SimulatedDevnet => 0,
    };
    out.push(prov_tag);
    out
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn parse_pop_provenance_str(raw: &str) -> Result<PopTransportProvenance, &'static str> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "tier1_etsi_qkd" | "tier1" => Ok(PopTransportProvenance::Tier1EtsiQkd),
        "tier2_multi_path" | "tier2" => Ok(PopTransportProvenance::Tier2MultiPath),
        "tier3_bsm" | "tier3" => Ok(PopTransportProvenance::Tier3Bsm),
        "tier4_courier_vault" | "tier4" => Ok(PopTransportProvenance::Tier4CourierVault),
        "simulated_devnet" | "devnet" => Ok(PopTransportProvenance::SimulatedDevnet),
        _ => Err("unknown 'provenance' tier (expected tier1_etsi_qkd|tier2_multi_path|tier3_bsm|tier4_courier_vault|simulated_devnet)"),
    }
}

/// Extract a `/24` (IPv4) or `/48` (IPv6) eclipse-defense subnet key for `addr`, preferring the
/// permanently stored `resolved_ip` (H-29) so `peer_ip_cache` TTL expiry or eviction can never
/// downgrade a peer to a raw hostname string.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn peer_subnet_key_with_ip(addr: &str, resolved_ip: Option<IpAddr>) -> Option<PeerSubnetKey> {
    let (host, _) = parse_peer_host_port(addr).ok()?;
    let ip_opt = resolved_ip
        .map(crate::p2p_mesh::canonicalize_ip)
        .or_else(|| crate::p2p_mesh::cached_or_literal_peer_ip(addr));
    if let Some(ip) = ip_opt {
        return match ip {
            IpAddr::V4(v4) => {
                if v4.is_loopback() {
                    None
                } else {
                    let o = v4.octets();
                    Some(PeerSubnetKey::V4([o[0], o[1], o[2]]))
                }
            }
            IpAddr::V6(v6) => {
                if v6.is_loopback() {
                    None
                } else {
                    let s = v6.segments();
                    Some(PeerSubnetKey::V6([s[0], s[1], s[2]]))
                }
            }
        };
    }
    if host.eq_ignore_ascii_case("localhost") {
        None
    } else {
        Some(PeerSubnetKey::Host(host.to_ascii_lowercase()))
    }
}

// ============================================================================
// 4. Minimal HTTP/1.1 Parser, Router & Server (`TestnetServer`)
// ============================================================================

/// Parsed HTTP/1.1 request.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone)]
pub struct HttpRequest {
    pub method: String,
    pub path: String,
    pub body: String,
    pub raw_body: Vec<u8>,
    pub auth_header: Option<String>,
    pub content_type: Option<String>,
    pub host: Option<String>,
    pub origin: Option<String>,
    pub sec_fetch_site: Option<String>,
    pub keep_alive: bool,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl HttpRequest {
    /// Construct a JSON POST request (helper for programmatic/test callers).
    pub fn post_json(path: impl Into<String>, body: impl Into<String>) -> Self {
        Self {
            method: "POST".to_string(),
            path: path.into(),
            body: body.into(),
            raw_body: Vec::new(),
            auth_header: None,
            content_type: Some("application/json".to_string()),
            host: None,
            origin: None,
            sec_fetch_site: None,
            keep_alive: false,
        }
    }

    /// Construct a binary POST request (`application/octet-stream`) for wave/session routes.
    pub fn post_binary(path: impl Into<String>, raw_body: Vec<u8>) -> Self {
        Self {
            method: "POST".to_string(),
            path: path.into(),
            body: String::new(),
            raw_body,
            auth_header: None,
            content_type: Some("application/octet-stream".to_string()),
            host: None,
            origin: None,
            sec_fetch_site: None,
            keep_alive: false,
        }
    }

    /// Construct a GET request (helper for programmatic/test callers).
    pub fn get(path: impl Into<String>) -> Self {
        Self {
            method: "GET".to_string(),
            path: path.into(),
            body: String::new(),
            raw_body: Vec::new(),
            auth_header: None,
            content_type: None,
            host: None,
            origin: None,
            sec_fetch_site: None,
            keep_alive: false,
        }
    }
}

/// Serialized HTTP/1.1 response.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[derive(Debug, Clone)]
pub struct HttpResponse {
    pub status_code: u16,
    pub status_text: &'static str,
    pub content_type: &'static str,
    pub body: String,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl HttpResponse {
    fn json(status_code: u16, status_text: &'static str, body: String) -> Self {
        Self {
            status_code,
            status_text,
            content_type: "application/json; charset=utf-8",
            body,
        }
    }

    fn ok_json(body: String) -> Self {
        Self::json(200, "OK", body)
    }

    fn err_json(status_code: u16, status_text: &'static str, msg: &str) -> Self {
        Self::json(
            status_code,
            status_text,
            format!("{{\"error\":\"{}\"}}", json_escape(msg)),
        )
    }

    fn html(body: String) -> Self {
        Self {
            status_code: 200,
            status_text: "OK",
            content_type: "text/html; charset=utf-8",
            body,
        }
    }

    fn prometheus(body: String) -> Self {
        Self {
            status_code: 200,
            status_text: "OK",
            content_type: "text/plain; version=0.0.4; charset=utf-8",
            body,
        }
    }

    fn no_content() -> Self {
        Self {
            status_code: 204,
            status_text: "No Content",
            content_type: "text/plain; charset=utf-8",
            body: String::new(),
        }
    }

    /// Encode this response into an HTTP/1.1 byte buffer with defense-in-depth security headers:
    /// - `X-Content-Type-Options: nosniff`
    /// - `X-Frame-Options: DENY` (clickjacking defense, `M-4`)
    /// - `Referrer-Policy: no-referrer` (`M-4`)
    /// - `Content-Security-Policy` (`frame-ancestors 'none'; object-src 'none'; base-uri 'none'`,
    ///   with a fresh per-response cryptographic script nonce on HTML explorer responses, `M-4`)
    /// - `Cache-Control: no-store` on JSON/API responses (`M-4`)
    /// - Never emits wildcard `Access-Control-Allow-Origin: *` by default (`M-14`).
    pub fn to_http_bytes(&self) -> Vec<u8> {
        self.to_http_bytes_with_keep_alive(false)
    }

    /// Encode this response with optional HTTP/1.1 `Connection: keep-alive` support.
    pub fn to_http_bytes_with_keep_alive(&self, keep_alive: bool) -> Vec<u8> {
        let cors_header = std::env::var("VRNM_CORS_ORIGIN")
            .ok()
            .filter(|s| !s.is_empty() && !s.contains('\r') && !s.contains('\n'))
            .map(|origin| {
                format!(
                    "Access-Control-Allow-Origin: {origin}\r\n\
                     Access-Control-Allow-Methods: GET, POST, OPTIONS\r\n\
                     Access-Control-Allow-Headers: Content-Type, Authorization\r\n"
                )
            })
            .unwrap_or_default();

        let (body_cow, csp_header, cache_header): (std::borrow::Cow<'_, str>, String, &'static str) =
            if self.content_type.starts_with("text/html") {
                let mut nonce_bytes = [0u8; 16];
                crate::field::fill_os_random(&mut nonce_bytes);
                let nonce = hex_encode(&nonce_bytes);
                let replaced = self
                    .body
                    .replacen("<script>", &format!("<script nonce=\"{nonce}\">"), 1);
                let csp = format!(
                    "Content-Security-Policy: default-src 'self'; script-src 'nonce-{nonce}'; style-src 'self' 'unsafe-inline'; frame-ancestors 'none'; object-src 'none'; base-uri 'none'\r\n"
                );
                (std::borrow::Cow::Owned(replaced), csp, "Cache-Control: no-store\r\n")
            } else {
                let csp = "Content-Security-Policy: default-src 'none'; frame-ancestors 'none'; object-src 'none'; base-uri 'none'\r\n".to_string();
                (std::borrow::Cow::Borrowed(&self.body), csp, "Cache-Control: no-store\r\n")
            };

        let conn_header = if keep_alive {
            "Connection: keep-alive\r\nKeep-Alive: timeout=2, max=10000\r\n"
        } else {
            "Connection: close\r\n"
        };

        let header = format!(
            "HTTP/1.1 {} {}\r\n\
             Content-Type: {}\r\n\
             Content-Length: {}\r\n\
             X-Content-Type-Options: nosniff\r\n\
             X-Frame-Options: DENY\r\n\
             Referrer-Policy: no-referrer\r\n\
             {}{}{}{}\r\n",
            self.status_code,
            self.status_text,
            self.content_type,
            body_cow.len(),
            csp_header,
            cache_header,
            cors_header,
            conn_header,
        );
        let mut buf = Vec::with_capacity(header.len() + body_cow.len());
        buf.extend_from_slice(header.as_bytes());
        buf.extend_from_slice(body_cow.as_bytes());
        buf
    }
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs()
}

/// Compute a canonical 32-byte commitment binding `chain.snap` to `aux_state.bin` (M-19).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn compute_snapshot_aux_commitment(
    snapshot_epoch: u64,
    snap: &PersistedChainSnapshot,
) -> [u8; 32] {
    domain_digest_256(
        b"VRNM_TESTNET_SNAP_AUX_BIND_V1",
        &[
            &snapshot_epoch.to_le_bytes(),
            &snap.blocks_finalized.to_le_bytes(),
            &snap.express_txs.to_le_bytes(),
            &snap.shielded_txs.to_le_bytes(),
            &snap.pss_epoch.to_le_bytes(),
            &snap.tokenomics_epoch.to_le_bytes(),
            &snap.circulating_supply.to_le_bytes(),
            &snap.total_burned.to_le_bytes(),
        ],
    )
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
struct DecodedTestnetAuxState {
    bound_snapshot_epoch: u64,
    bound_blocks_finalized: u64,
    bound_snapshot_commitment: [u8; 32],
    tokenomics: TokenomicsEngine,
    difficulty_controller: NetworkDifficultyController,
    safety_frozen: bool,
    freeze_reason: Option<String>,
    slashed_equivocators: Vec<u64>,
    address_balances: BTreeMap<VernamAddress, u64>,
    spent_leaves: Vec<(VernamAddress, u32, [u8; 32])>,
    uss_shares: BTreeMap<([u8; 32], u64), Vec<u8>>,
    burned_uss: BTreeSet<([u8; 32], u64)>,
    pop_replay_registry: Option<PopReplayRegistry>,
    used_pop_commit_digests: BTreeSet<[u8; 32]>,
    used_pop_submit_digests: BTreeSet<[u8; 32]>,
    auth_keys: Option<AccountAuthKeyBook>,
    seen_fraud_proof_ids: BTreeSet<Digest32>,
    spent_leaf_registry_bytes: Option<Vec<u8>>,
    uss_verifier_store_bytes: Option<Vec<u8>>,
    spent_legacy_path_b_nullifiers: BTreeMap<Digest32, u64>,
    current_epoch_beacon: Option<(u64, u128)>,
    epoch_pop_verified_validators: BTreeSet<u64>,
    epoch_pop_payout_targets: BTreeMap<u64, (String, VernamAddress)>,
    staged_epoch_pop_submissions: BTreeMap<u64, StagedHttpPopSubmission>,
    cosigned_pop_sessions: BTreeSet<(u64, u64)>,
    public_mining_height: u64,
    prev_work_hash: [u8; 32],
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn decode_testnet_aux_state(bytes: &[u8]) -> Result<DecodedTestnetAuxState, String> {
    if bytes.len() < 8 + 8 + 8 + 32 {
        return Err("invalid aux_state.bin length".to_string());
    }
    // M-19, M-23, CRIT-03, L-06, M-17, HIGH-7, v6.2: Strict fail-closed sequence-bound VTNAUX10..04 format.
    let (
        has_seen_fraud_ids,
        has_v2_auth_stores,
        has_path_b_nullifiers,
        has_epoch_pop_state,
        has_staged_pop_subs,
        has_public_mining_state,
    ) = match &bytes[0..8] {
        b"VTNAUX10" => (true, true, true, true, true, true),
        b"VTNAUX09" => (true, true, true, true, true, false),
        b"VTNAUX08" => (true, true, true, true, false, false),
        b"VTNAUX07" => (true, true, true, false, false, false),
        b"VTNAUX06" => (true, true, false, false, false, false),
        b"VTNAUX05" => (true, false, false, false, false, false),
        b"VTNAUX04" => (false, false, false, false, false, false),
        _ => {
            return Err(
                "invalid aux_state.bin magic (expected sequence-bound VTNAUX10/VTNAUX09/VTNAUX08/VTNAUX07/VTNAUX06/VTNAUX05)"
                    .to_string(),
            );
        }
    };
    let mut off = 8usize;
    let read_u32 = |o: &mut usize| -> Result<u32, String> {
        if *o + 4 > bytes.len() {
            return Err("truncated aux_state.bin u32".to_string());
        }
        let v = u32::from_le_bytes(bytes[*o..*o + 4].try_into().unwrap());
        *o += 4;
        Ok(v)
    };
    let read_u64 = |o: &mut usize| -> Result<u64, String> {
        if *o + 8 > bytes.len() {
            return Err("truncated aux_state.bin u64".to_string());
        }
        let v = u64::from_le_bytes(bytes[*o..*o + 8].try_into().unwrap());
        *o += 8;
        Ok(v)
    };
    let read_slice = |o: &mut usize, len: usize| -> Result<&[u8], String> {
        if *o + len > bytes.len() {
            return Err("truncated aux_state.bin slice".to_string());
        }
        let s = &bytes[*o..*o + len];
        *o += len;
        Ok(s)
    };

    let bound_snapshot_epoch = read_u64(&mut off)?;
    let bound_blocks_finalized = read_u64(&mut off)?;
    let mut bound_snapshot_commitment = [0u8; 32];
    bound_snapshot_commitment.copy_from_slice(read_slice(&mut off, 32)?);

    let tok_len = read_u32(&mut off)? as usize;
    let tok_slice = read_slice(&mut off, tok_len)?;
    let tokenomics = TokenomicsEngine::from_bytes(tok_slice)
        .map_err(|e| format!("failed to restore TokenomicsEngine: {e}"))?;

    let diff_len = read_u32(&mut off)? as usize;
    let diff_slice = read_slice(&mut off, diff_len)?;
    let difficulty_controller = NetworkDifficultyController::from_bytes(diff_slice)
        .map_err(|e| format!("failed to restore NetworkDifficultyController: {e}"))?;

    if off >= bytes.len() {
        return Err("truncated safety_frozen flag".to_string());
    }
    let safety_frozen = bytes[off] != 0;
    off += 1;
    let reason_len = read_u32(&mut off)? as usize;
    let reason_slice = read_slice(&mut off, reason_len)?;
    let freeze_reason = if reason_slice.is_empty() {
        None
    } else {
        Some(
            String::from_utf8(reason_slice.to_vec())
                .map_err(|_| "invalid UTF-8 freeze_reason".to_string())?,
        )
    };
    let slashed_cnt = read_u32(&mut off)? as usize;
    let mut slashed_equivocators = Vec::with_capacity(slashed_cnt);
    for _ in 0..slashed_cnt {
        slashed_equivocators.push(read_u64(&mut off)?);
    }

    let addr_cnt = read_u32(&mut off)? as usize;
    let mut address_balances = BTreeMap::new();
    for _ in 0..addr_cnt {
        let mut ab = [0u8; 32];
        ab.copy_from_slice(read_slice(&mut off, 32)?);
        let bal = read_u64(&mut off)?;
        address_balances.insert(VernamAddress::from_bytes(ab), bal);
    }

    let leaf_cnt = read_u32(&mut off)? as usize;
    let mut spent_leaves = Vec::with_capacity(leaf_cnt);
    for _ in 0..leaf_cnt {
        let mut ab = [0u8; 32];
        ab.copy_from_slice(read_slice(&mut off, 32)?);
        let leaf_idx = read_u32(&mut off)?;
        let mut tx_hash = [0u8; 32];
        tx_hash.copy_from_slice(read_slice(&mut off, 32)?);
        spent_leaves.push((VernamAddress::from_bytes(ab), leaf_idx, tx_hash));
    }

    let uss_cnt = read_u32(&mut off)? as usize;
    let mut uss_shares = BTreeMap::new();
    for _ in 0..uss_cnt {
        let mut acct = [0u8; 32];
        acct.copy_from_slice(read_slice(&mut off, 32)?);
        let slot_id = read_u64(&mut off)?;
        let raw_len = read_u32(&mut off)? as usize;
        let raw = read_slice(&mut off, raw_len)?.to_vec();
        uss_shares.insert((acct, slot_id), raw);
    }

    let burned_cnt = read_u32(&mut off)? as usize;
    let mut burned_uss = BTreeSet::new();
    for _ in 0..burned_cnt {
        let mut acct = [0u8; 32];
        acct.copy_from_slice(read_slice(&mut off, 32)?);
        let slot_id = read_u64(&mut off)?;
        burned_uss.insert((acct, slot_id));
    }

    let mut used_pop_commit_digests = BTreeSet::new();
    let mut used_pop_submit_digests = BTreeSet::new();
    let replay_len = read_u32(&mut off)? as usize;
    let replay_slice = read_slice(&mut off, replay_len)?;
    let pop_replay_registry = Some(
        PopReplayRegistry::from_bytes(replay_slice)
            .map_err(|e| format!("failed to restore PopReplayRegistry: {e}"))?,
    );
    let commit_cnt = read_u32(&mut off)? as usize;
    for _ in 0..commit_cnt {
        let mut d = [0u8; 32];
        d.copy_from_slice(read_slice(&mut off, 32)?);
        used_pop_commit_digests.insert(d);
    }
    let submit_cnt = read_u32(&mut off)? as usize;
    for _ in 0..submit_cnt {
        let mut d = [0u8; 32];
        d.copy_from_slice(read_slice(&mut off, 32)?);
        used_pop_submit_digests.insert(d);
    }
    let ak_len = read_u32(&mut off)? as usize;
    let ak_slice = read_slice(&mut off, ak_len)?;
    let auth_keys = Some(
        AccountAuthKeyBook::from_bytes(ak_slice)
            .map_err(|e| format!("failed to restore AccountAuthKeyBook: {e}"))?,
    );
    let mut seen_fraud_proof_ids = BTreeSet::new();
    if has_seen_fraud_ids {
        let fraud_cnt = read_u32(&mut off)? as usize;
        if fraud_cnt > 16_384 {
            return Err("aux_state.bin seen_fraud_proof_ids exceeds cap".to_string());
        }
        for _ in 0..fraud_cnt {
            let mut pid = [0u8; 32];
            pid.copy_from_slice(read_slice(&mut off, 32)?);
            seen_fraud_proof_ids.insert(pid);
        }
    }

    let mut spent_leaf_registry_bytes = None;
    let mut uss_verifier_store_bytes = None;
    if has_v2_auth_stores {
        let reg_len = read_u32(&mut off)? as usize;
        spent_leaf_registry_bytes = Some(read_slice(&mut off, reg_len)?.to_vec());
        let uss_len = read_u32(&mut off)? as usize;
        uss_verifier_store_bytes = Some(read_slice(&mut off, uss_len)?.to_vec());
    }

    let mut spent_legacy_path_b_nullifiers = BTreeMap::new();
    if has_path_b_nullifiers {
        let pb_cnt = read_u32(&mut off)? as usize;
        if pb_cnt > 1_048_576 {
            return Err("aux_state.bin spent_legacy_path_b_nullifiers exceeds cap".to_string());
        }
        for _ in 0..pb_cnt {
            let mut n = [0u8; 32];
            n.copy_from_slice(read_slice(&mut off, 32)?);
            let h = read_u64(&mut off)?;
            spent_legacy_path_b_nullifiers.insert(n, h);
        }
    }

    let mut current_epoch_beacon = None;
    let mut epoch_pop_verified_validators = BTreeSet::new();
    let mut epoch_pop_payout_targets = BTreeMap::new();
    let mut cosigned_pop_sessions = BTreeSet::new();
    if has_epoch_pop_state {
        let has_beacon = read_slice(&mut off, 1)?[0];
        if has_beacon == 1 {
            let b_ep = read_u64(&mut off)?;
            let mut gamma_bytes = [0u8; 16];
            gamma_bytes.copy_from_slice(read_slice(&mut off, 16)?);
            current_epoch_beacon = Some((b_ep, u128::from_le_bytes(gamma_bytes)));
        } else if has_beacon != 0 {
            return Err("invalid current_epoch_beacon tag in aux_state.bin".to_string());
        }
        let ver_cnt = read_u32(&mut off)? as usize;
        if ver_cnt > 16_384 {
            return Err("aux_state.bin epoch_pop_verified_validators exceeds cap".to_string());
        }
        for _ in 0..ver_cnt {
            epoch_pop_verified_validators.insert(read_u64(&mut off)?);
        }
        let pay_cnt = read_u32(&mut off)? as usize;
        if pay_cnt > 16_384 {
            return Err("aux_state.bin epoch_pop_payout_targets exceeds cap".to_string());
        }
        for _ in 0..pay_cnt {
            let vid = read_u64(&mut off)?;
            let s_len = read_u32(&mut off)? as usize;
            if s_len > 256 {
                return Err("aux_state.bin payout address string exceeds cap".to_string());
            }
            let s_raw = read_slice(&mut off, s_len)?;
            let addr_str = String::from_utf8(s_raw.to_vec())
                .map_err(|_| "invalid UTF-8 payout address in aux_state.bin".to_string())?;
            let mut ab = [0u8; 32];
            ab.copy_from_slice(read_slice(&mut off, 32)?);
            epoch_pop_payout_targets.insert(vid, (addr_str, VernamAddress::from_bytes(ab)));
        }
        let cosign_cnt = read_u32(&mut off)? as usize;
        if cosign_cnt > 16_384 {
            return Err("aux_state.bin cosigned_pop_sessions exceeds cap".to_string());
        }
        for _ in 0..cosign_cnt {
            let vid = read_u64(&mut off)?;
            let ep = read_u64(&mut off)?;
            cosigned_pop_sessions.insert((vid, ep));
        }
    }
    let mut staged_epoch_pop_submissions = BTreeMap::new();
    if has_staged_pop_subs {
        let staged_cnt = read_u32(&mut off)? as usize;
        if staged_cnt > 1_024 {
            return Err("HIGH-7: aux_state.bin staged_epoch_pop_submissions exceeds cap".to_string());
        }
        for _ in 0..staged_cnt {
            let sub = StagedHttpPopSubmission::decode_from(bytes, &mut off)?;
            staged_epoch_pop_submissions.insert(sub.validator_id, sub);
        }
    }

    let mut public_mining_height = 0u64;
    let mut prev_work_hash = [0u8; 32];
    if has_public_mining_state {
        public_mining_height = read_u64(&mut off)?;
        prev_work_hash.copy_from_slice(read_slice(&mut off, 32)?);
    }

    if off != bytes.len() {
        return Err("trailing bytes in aux_state.bin".to_string());
    }
    Ok(DecodedTestnetAuxState {
        bound_snapshot_epoch,
        bound_blocks_finalized,
        bound_snapshot_commitment,
        tokenomics,
        difficulty_controller,
        safety_frozen,
        freeze_reason,
        slashed_equivocators,
        address_balances,
        spent_leaves,
        uss_shares,
        burned_uss,
        pop_replay_registry,
        used_pop_commit_digests,
        used_pop_submit_digests,
        auth_keys,
        seen_fraud_proof_ids,
        spent_leaf_registry_bytes,
        uss_verifier_store_bytes,
        spent_legacy_path_b_nullifiers,
        current_epoch_beacon,
        epoch_pop_verified_validators,
        epoch_pop_payout_targets,
        staged_epoch_pop_submissions,
        cosigned_pop_sessions,
        public_mining_height,
        prev_work_hash,
    })
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

/// Run a 4-validator unbiasable threshold entropy beacon round for `epoch` and return `gamma`.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn run_testnet_beacon_round(epoch: u64) -> Result<u128, String> {
    let cfg = BeaconConfig::bft(4).map_err(|e| format!("{e}"))?;
    let mut nodes: Vec<VernamBeacon> = (0..4u32)
        .map(|id| VernamBeacon::new(cfg, epoch, id).map_err(|e| format!("{e}")))
        .collect::<Result<_, _>>()?;
    let pad_len = cfg.share_payload_bytes();
    for dealer in 0..4usize {
        let mut pairs: Vec<(u32, OtpChannelKey, OtpChannelKey)> = (0..4u32)
            .map(|recip| {
                let (s_k, r_k) = OtpChannelKey::generate_pair(pad_len);
                (recip, s_k, r_k)
            })
            .collect();
        let key_refs: Vec<(u32, &OtpChannelKey)> =
            pairs.iter().map(|(r, sk, _)| (*r, sk)).collect();
        let envs = nodes[dealer]
            .generate_commit_envelopes(&key_refs)
            .map_err(|e| format!("{e}"))?;
        for env in envs {
            let r = env.recipient_id as usize;
            nodes[r]
                .receive_commit_envelope(&env, &pairs[r].2)
                .map_err(|e| format!("{e}"))?;
        }
        pairs.clear();
    }
    for node in &mut nodes {
        node.lock_commit_phase().map_err(|e| format!("{e}"))?;
    }
    // C-07: Exchange committee recovery shares before full-committee degree-(t-1) reveal checks.
    let mut rec_shares = Vec::new();
    for d in 0..4u32 {
        for holder in &nodes {
            rec_shares.push(
                holder
                    .generate_recovery_share(d)
                    .map_err(|e| format!("{e}"))?,
            );
        }
    }
    for node in &mut nodes {
        for rs in &rec_shares {
            node.receive_recovery_share(rs)
                .map_err(|e| format!("{e}"))?;
        }
    }
    let mut reveals = Vec::with_capacity(4);
    for node in &mut nodes {
        reveals.push(node.generate_reveal().map_err(|e| format!("{e}"))?);
    }
    for r in &reveals {
        for node in &mut nodes {
            node.receive_reveal(r).map_err(|e| format!("{e}"))?;
        }
    }
    let out = nodes[0].finalize_epoch().map_err(|e| format!("{e}"))?;
    Ok(out.gamma)
}

/// Enforce optional `VRNM_API_TOKEN` bearer authentication on mutating/admin endpoints.
/// When `VRNM_API_TOKEN` is unset or empty, requests remain open for local devnets/tests.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn check_api_auth(req: &HttpRequest) -> Result<(), HttpResponse> {
    let Ok(expected) = std::env::var("VRNM_API_TOKEN") else {
        return Ok(());
    };
    if expected.is_empty() {
        return Ok(());
    }
    let Some(header) = req.auth_header.as_deref() else {
        return Err(HttpResponse::err_json(
            401,
            "Unauthorized",
            "missing Authorization: Bearer token",
        ));
    };
    let Some(provided) = header.strip_prefix("Bearer ") else {
        return Err(HttpResponse::err_json(
            401,
            "Unauthorized",
            "expected Authorization: Bearer <token>",
        ));
    };
    if !ct_eq_bytes(provided.as_bytes(), expected.as_bytes()) {
        return Err(HttpResponse::err_json(
            401,
            "Unauthorized",
            "invalid bearer token",
        ));
    }
    Ok(())
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn find_header_end(buf: &[u8]) -> Option<usize> {
    buf.windows(4).position(|w| w == b"\r\n\r\n")
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn is_valid_http_header_name(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().all(|b| {
            b > 0x20
                && b < 0x7f
                && !matches!(
                    b,
                    b'(' | b')'
                        | b'<'
                        | b'>'
                        | b'@'
                        | b','
                        | b';'
                        | b':'
                        | b'\\'
                        | b'"'
                        | b'/'
                        | b'['
                        | b']'
                        | b'?'
                        | b'='
                        | b'{'
                        | b'}'
                )
        })
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn has_disallowed_header_value_bytes(val: &str) -> bool {
    val.bytes()
        .any(|b| b == 0 || (b < 0x20 && b != b'\t') || b == 0x7f)
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
enum HttpReadError {
    CleanEof,
    RateLimited,
    PayloadTooLarge(String),
    BadRequest(String),
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[inline]
fn is_wave_binary_path(path: &str) -> bool {
    matches!(path, "/tx/wave" | "/p2p/wave")
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
#[inline]
fn is_session_register_path(path: &str) -> bool {
    matches!(path, "/session/register" | "/p2p/session")
}

/// Read and parse a single HTTP/1.1 request from `stream` with an overall wall-clock deadline,
/// persistent keep-alive buffer preservation, route-aware binary body limits (`HTTP 413`),
/// and strict request-smuggling / control-byte / header-count hardening.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn read_http_request_buffered(
    stream: &mut TcpStream,
    raw: &mut Vec<u8>,
    first_byte_timeout: Duration,
    allow_clean_eof: bool,
    followup_limit: Option<(&Mutex<IpRateLimiter>, IpAddr)>,
) -> Result<HttpRequest, HttpReadError> {
    let mut chunk = vec![0u8; 65_536];
    let mut deadline: Option<Instant> = if raw.is_empty() {
        None
    } else {
        Some(Instant::now() + HTTP_READ_DEADLINE)
    };

    let header_end = loop {
        if let Some(pos) = find_header_end(raw) {
            if pos > MAX_HTTP_HEADER_BYTES {
                return Err(HttpReadError::BadRequest(
                    "HTTP headers exceed maximum allowed size".to_string(),
                ));
            }
            break pos;
        }
        if raw.len() > MAX_HTTP_HEADER_BYTES {
            return Err(HttpReadError::BadRequest(
                "HTTP headers exceed maximum allowed size".to_string(),
            ));
        }
        let read_timeout = match deadline {
            Some(dl) => {
                let Some(rem) = dl.checked_duration_since(Instant::now()) else {
                    return Err(HttpReadError::BadRequest(
                        "HTTP request read deadline exceeded".to_string(),
                    ));
                };
                if rem.is_zero() {
                    return Err(HttpReadError::BadRequest(
                        "HTTP request read deadline exceeded".to_string(),
                    ));
                }
                rem
            }
            None => first_byte_timeout,
        };
        let _ = stream.set_read_timeout(Some(read_timeout));
        let n = match stream.read(&mut chunk) {
            Ok(n) => n,
            Err(ref e)
                if allow_clean_eof
                    && raw.is_empty()
                    && matches!(
                        e.kind(),
                        io::ErrorKind::WouldBlock
                            | io::ErrorKind::TimedOut
                            | io::ErrorKind::ConnectionReset
                            | io::ErrorKind::BrokenPipe
                    ) =>
            {
                return Err(HttpReadError::CleanEof);
            }
            Err(e) => {
                return Err(HttpReadError::BadRequest(format!(
                    "failed to read HTTP request: {e}"
                )));
            }
        };
        if n == 0 {
            if allow_clean_eof && raw.is_empty() {
                return Err(HttpReadError::CleanEof);
            }
            return Err(HttpReadError::BadRequest(
                "connection closed before HTTP header terminator".to_string(),
            ));
        }
        if deadline.is_none() {
            deadline = Some(Instant::now() + HTTP_READ_DEADLINE);
        }
        raw.extend_from_slice(&chunk[..n]);
    };

    // The first request was charged on accept. Charge subsequent requests only
    // after their headers arrive, before reading a potentially large body.
    if let Some((limiter, ip)) = followup_limit
        && !limiter.lock().unwrap_or_else(|e| e.into_inner()).allow(ip)
    {
        return Err(HttpReadError::RateLimited);
    }

    let deadline = deadline.unwrap_or_else(|| Instant::now() + HTTP_READ_DEADLINE);
    let header_bytes = &raw[..header_end];
    if header_bytes.contains(&0) {
        return Err(HttpReadError::BadRequest(
            "HTTP headers contain NUL byte".to_string(),
        ));
    }
    let header_str = std::str::from_utf8(header_bytes).map_err(|_| {
        HttpReadError::BadRequest("HTTP headers contain invalid UTF-8".to_string())
    })?;

    let mut lines = header_str.split("\r\n");
    let request_line = lines
        .next()
        .ok_or_else(|| HttpReadError::BadRequest("missing HTTP request line".to_string()))?;
    if request_line.is_empty() || request_line.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return Err(HttpReadError::BadRequest(
            "malformed HTTP request line".to_string(),
        ));
    }
    let mut parts = request_line.split(' ');
    let method_str = parts
        .next()
        .ok_or_else(|| HttpReadError::BadRequest("missing HTTP method".to_string()))?;
    let raw_target = parts
        .next()
        .ok_or_else(|| HttpReadError::BadRequest("missing HTTP request target".to_string()))?;
    let version = parts
        .next()
        .ok_or_else(|| HttpReadError::BadRequest("missing HTTP version".to_string()))?;
    if parts.next().is_some() {
        return Err(HttpReadError::BadRequest(
            "malformed HTTP request line: unexpected trailing tokens".to_string(),
        ));
    }
    if method_str.is_empty()
        || method_str.len() > 16
        || !method_str.bytes().all(|b| b.is_ascii_uppercase())
    {
        return Err(HttpReadError::BadRequest("invalid HTTP method".to_string()));
    }
    if raw_target.is_empty()
        || (!raw_target.starts_with('/') && !(method_str == "OPTIONS" && raw_target == "*"))
    {
        return Err(HttpReadError::BadRequest(
            "invalid HTTP request target".to_string(),
        ));
    }
    if version != "HTTP/1.1" && version != "HTTP/1.0" {
        return Err(HttpReadError::BadRequest(
            "unsupported HTTP version".to_string(),
        ));
    }
    let method = method_str.to_string();
    let path = raw_target
        .split('?')
        .next()
        .unwrap_or(raw_target)
        .to_string();

    let mut content_length: usize = 0;
    let mut seen_content_length = false;
    let mut seen_transfer_encoding = false;
    let mut header_count: usize = 0;
    let mut auth_header: Option<String> = None;
    let mut content_type: Option<String> = None;
    let mut host: Option<String> = None;
    let mut origin: Option<String> = None;
    let mut sec_fetch_site: Option<String> = None;
    let mut keep_alive = false;
    let mut close = false;
    for line in lines {
        header_count += 1;
        if header_count > MAX_HTTP_HEADERS {
            return Err(HttpReadError::BadRequest(
                "too many HTTP headers".to_string(),
            ));
        }
        if line.is_empty() || line.contains('\r') || line.contains('\n') {
            return Err(HttpReadError::BadRequest(
                "malformed HTTP header line".to_string(),
            ));
        }
        let Some((name, val)) = line.split_once(':') else {
            return Err(HttpReadError::BadRequest(
                "malformed HTTP header: missing colon".to_string(),
            ));
        };
        if !is_valid_http_header_name(name) {
            return Err(HttpReadError::BadRequest(
                "malformed HTTP header name".to_string(),
            ));
        }
        if has_disallowed_header_value_bytes(val) {
            return Err(HttpReadError::BadRequest(
                "HTTP header contains disallowed control bytes".to_string(),
            ));
        }
        if name.eq_ignore_ascii_case("content-length") {
            if seen_content_length {
                return Err(HttpReadError::BadRequest(
                    "duplicate Content-Length header".to_string(),
                ));
            }
            seen_content_length = true;
            let trimmed_val = val.trim();
            if trimmed_val.is_empty() || !trimmed_val.bytes().all(|b| b.is_ascii_digit()) {
                return Err(HttpReadError::BadRequest(
                    "invalid Content-Length header".to_string(),
                ));
            }
            content_length = trimmed_val
                .parse::<usize>()
                .map_err(|_| HttpReadError::BadRequest("invalid Content-Length header".to_string()))?;
        } else if name.eq_ignore_ascii_case("transfer-encoding") {
            seen_transfer_encoding = true;
        } else if name.eq_ignore_ascii_case("authorization") {
            if auth_header.is_some() {
                return Err(HttpReadError::BadRequest(
                    "L-04: duplicate Authorization header".to_string(),
                ));
            }
            auth_header = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("content-type") {
            if content_type.is_some() {
                return Err(HttpReadError::BadRequest(
                    "L-04: duplicate Content-Type header".to_string(),
                ));
            }
            content_type = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("host") {
            if host.is_some() {
                return Err(HttpReadError::BadRequest(
                    "L-04: duplicate Host header".to_string(),
                ));
            }
            host = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("origin") {
            if origin.is_some() {
                return Err(HttpReadError::BadRequest(
                    "L-04: duplicate Origin header".to_string(),
                ));
            }
            origin = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("sec-fetch-site") {
            if sec_fetch_site.is_some() {
                return Err(HttpReadError::BadRequest(
                    "L-04: duplicate Sec-Fetch-Site header".to_string(),
                ));
            }
            sec_fetch_site = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("connection") {
            for token in val.split(',').map(str::trim) {
                keep_alive |= token.eq_ignore_ascii_case("keep-alive");
                close |= token.eq_ignore_ascii_case("close");
            }
        }
    }
    if version == "HTTP/1.1" && host.as_deref().is_none_or(|h| h.is_empty()) {
        return Err(HttpReadError::BadRequest(
            "L-04: HTTP/1.1 request missing Host header".to_string(),
        ));
    }
    if seen_transfer_encoding && seen_content_length {
        return Err(HttpReadError::BadRequest(
            "conflicting Transfer-Encoding and Content-Length headers".to_string(),
        ));
    }
    if seen_transfer_encoding {
        return Err(HttpReadError::BadRequest(
            "Transfer-Encoding request header is not supported".to_string(),
        ));
    }
    let max_body = if is_wave_binary_path(&path) {
        MAX_WAVE_BODY_BYTES
    } else if is_session_register_path(&path) {
        MAX_SESSION_REG_BYTES
    } else {
        MAX_HTTP_BODY_BYTES
    };
    if content_length > max_body {
        return Err(HttpReadError::PayloadTooLarge(format!(
            "HTTP body {content_length} bytes exceeds maximum allowed size {max_body} bytes"
        )));
    }

    let body_start = header_end + 4;
    let total_needed = body_start + content_length;
    while raw.len() < total_needed {
        let Some(remaining_time) = deadline.checked_duration_since(Instant::now()) else {
            return Err(HttpReadError::BadRequest(
                "HTTP request body read deadline exceeded".to_string(),
            ));
        };
        if remaining_time.is_zero() {
            return Err(HttpReadError::BadRequest(
                "HTTP request body read deadline exceeded".to_string(),
            ));
        }
        let _ = stream.set_read_timeout(Some(remaining_time));
        let n = stream
            .read(&mut chunk)
            .map_err(|e| HttpReadError::BadRequest(format!("failed to read HTTP body: {e}")))?;
        if n == 0 {
            return Err(HttpReadError::BadRequest(
                "truncated HTTP request body".to_string(),
            ));
        }
        raw.extend_from_slice(&chunk[..n]);
    }

    let body_bytes = raw[body_start..total_needed].to_vec();
    raw.drain(..total_needed);

    let is_binary_ct = content_type
        .as_deref()
        .and_then(|ct| ct.split(';').next())
        .map(|m| m.trim().to_ascii_lowercase())
        .is_some_and(|m| m == "application/octet-stream" || m == "application/vnd.vernam.wave");

    let (body, raw_body) = if (is_wave_binary_path(&path) || is_session_register_path(&path))
        && is_binary_ct
    {
        (String::new(), body_bytes)
    } else {
        let s = String::from_utf8(body_bytes).map_err(|_| {
            HttpReadError::BadRequest("HTTP request body is not valid UTF-8".to_string())
        })?;
        (s, Vec::new())
    };

    Ok(HttpRequest {
        method,
        path,
        body,
        raw_body,
        auth_header,
        content_type,
        host,
        origin,
        sec_fetch_site,
        keep_alive: keep_alive && !close,
    })
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
struct ConnSlotGuard {
    active: Arc<AtomicUsize>,
    per_ip: Arc<Mutex<HashMap<IpAddr, usize>>>,
    ip: Option<IpAddr>,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl Drop for ConnSlotGuard {
    fn drop(&mut self) {
        if let Some(ip) = self.ip {
            let mut map = self.per_ip.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(cnt) = map.get_mut(&ip) {
                *cnt = cnt.saturating_sub(1);
                if *cnt == 0 {
                    map.remove(&ip);
                }
            }
        }
        self.active.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Acquire both a per-IP active connection slot (`<= MAX_CONNS_PER_IP`, `H-6`) AND a global
/// active connection slot (`<= MAX_CONCURRENT_CONNS`), returning `Err(true)` on per-IP saturation
/// and `Err(false)` on global saturation.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn try_acquire_conn_slot(
    active: &Arc<AtomicUsize>,
    per_ip: &Arc<Mutex<HashMap<IpAddr, usize>>>,
    ip: Option<IpAddr>,
) -> Result<ConnSlotGuard, bool> {
    if let Some(addr) = ip {
        let mut map = per_ip.lock().unwrap_or_else(|e| e.into_inner());
        let cnt = map.get(&addr).copied().unwrap_or(0);
        if cnt >= MAX_CONNS_PER_IP {
            return Err(true);
        }
        map.insert(addr, cnt + 1);
    }
    let mut current = active.load(Ordering::Acquire);
    loop {
        if current >= MAX_CONCURRENT_CONNS {
            if let Some(addr) = ip {
                let mut map = per_ip.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(cnt) = map.get_mut(&addr) {
                    *cnt = cnt.saturating_sub(1);
                    if *cnt == 0 {
                        map.remove(&addr);
                    }
                }
            }
            return Err(false);
        }
        match active.compare_exchange_weak(
            current,
            current + 1,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => {
                return Ok(ConnSlotGuard {
                    active: Arc::clone(active),
                    per_ip: Arc::clone(per_ip),
                    ip,
                });
            }
            Err(observed) => current = observed,
        }
    }
}

/// Default wake cadence for the background external peer health probe loop (`10s`).
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const PEER_HEALTH_PROBE_INTERVAL: Duration = Duration::from_secs(10);

/// Maximum number of peers probed per background health-check cycle.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const PEER_HEALTH_MAX_PER_CYCLE: usize = 8;

/// Age in seconds after which a verified peer is re-probed to confirm live health.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const PEER_HEALTH_STALE_SECS: u64 = 30;

/// Maximum peers targeted per mined block gossip fan-out.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_MINED_BLOCK_GOSSIP_PEERS: usize = 16;

/// Maximum concurrent background gossip fan-out tasks.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const MAX_CONCURRENT_GOSSIP_TASKS: usize = 4;

/// Maximum concurrent peer connections per mined-block gossip fan-out task.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
const TESTNET_MINED_BLOCK_GOSSIP_CONCURRENCY: usize = MAX_MINED_BLOCK_GOSSIP_PEERS;

/// Subsystem-wide hard cap on concurrent outbound mined-block gossip worker threads.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
static TESTNET_GOSSIP_FANOUT_LIMITER: crate::http_fanout::FanoutLimiter =
    crate::http_fanout::FanoutLimiter::new(32);

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
static ACTIVE_MINED_BLOCK_GOSSIP_TASKS: AtomicUsize = AtomicUsize::new(0);

/// Return the current number of active background mined-block gossip fan-out tasks.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub fn active_mined_block_gossip_tasks() -> usize {
    ACTIVE_MINED_BLOCK_GOSSIP_TASKS.load(Ordering::Acquire)
}

/// Zero-external-crate, VPS-ready live Vernam (`VRNM`) Testnet HTTP/1.1 Server + Web Explorer.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub struct TestnetServer {
    listener: TcpListener,
    state: Arc<Mutex<TestnetState>>,
    rate_limiter: Arc<Mutex<IpRateLimiter>>,
    active_conns: Arc<AtomicUsize>,
    per_ip_conns: Arc<Mutex<HashMap<IpAddr, usize>>>,
    shutdown: Arc<AtomicBool>,
    probe_stop: Arc<AtomicBool>,
    probe_thread: Mutex<Option<thread::JoinHandle<()>>>,
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl Drop for TestnetServer {
    fn drop(&mut self) {
        self.stop_peer_health_probe_loop();
    }
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
impl TestnetServer {
    /// Bind a new [`TestnetServer`] on `config.bind_addr` and initialize all live Vernam engines.
    pub fn bind(mut config: TestnetConfig) -> io::Result<Self> {
        // Do not initialize or replay durable state when the port is already in use.
        let listener = TcpListener::bind(&config.bind_addr)?;
        if config.bind_addr.ends_with(":0") {
            config.bind_addr = listener.local_addr()?.to_string();
        }
        let state = TestnetState::new(config)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
        Ok(Self {
            listener,
            state: Arc::new(Mutex::new(state)),
            rate_limiter: Arc::new(Mutex::new(IpRateLimiter::new(DEFAULT_RATE_LIMIT_PER_SEC))),
            active_conns: Arc::new(AtomicUsize::new(0)),
            per_ip_conns: Arc::new(Mutex::new(HashMap::new())),
            shutdown: Arc::new(AtomicBool::new(false)),
            probe_stop: Arc::new(AtomicBool::new(false)),
            probe_thread: Mutex::new(None),
        })
    }

    /// Start the background peer health probe loop and serve HTTP/1.1 connections indefinitely.
    pub fn start(&self) {
        self.serve_forever();
    }

    /// Spawn the shutdown-aware background peer health probe loop (default 10s cadence).
    /// Idempotent: calling multiple times never spawns duplicate threads.
    pub fn start_peer_health_probe_loop(&self) {
        self.start_peer_health_probe_loop_with_interval(PEER_HEALTH_PROBE_INTERVAL);
    }

    /// Spawn the shutdown-aware background peer health probe loop with a custom wake interval
    /// (used in tests for fast deterministic verification).
    pub fn start_peer_health_probe_loop_with_interval(&self, interval: Duration) {
        let mut slot = self.probe_thread.lock().unwrap_or_else(|e| e.into_inner());
        if slot.is_some() {
            return;
        }
        self.probe_stop.store(false, Ordering::Release);
        let stop = Arc::clone(&self.probe_stop);
        let state = Arc::clone(&self.state);
        let shutdown = Arc::clone(&self.shutdown);
        let sleep_slice = Duration::from_millis(50);
        if let Ok(handle) = thread::Builder::new()
            .name("vernam-peer-probe".to_string())
            .spawn(move || {
                let stopping = || stop.load(Ordering::Acquire) || shutdown.load(Ordering::Acquire);
                while !stopping() {
                    let _ = Self::run_peer_health_probe_cycle(&state, now_unix_secs());
                    let mut waited = Duration::ZERO;
                    while waited < interval && !stopping() {
                        let step = (interval - waited).min(sleep_slice);
                        thread::sleep(step);
                        waited += step;
                    }
                }
            })
        {
            *slot = Some(handle);
        }
    }

    /// Signal the background peer health probe thread to stop and join it cleanly.
    pub fn stop_peer_health_probe_loop(&self) {
        let mut slot = self.probe_thread.lock().unwrap_or_else(|e| e.into_inner());
        self.probe_stop.store(true, Ordering::Release);
        if let Some(handle) = slot.take() {
            let _ = handle.join();
        }
    }

    /// Execute one bounded peer health probe cycle (at most `PEER_HEALTH_MAX_PER_CYCLE` peers),
    /// respecting `PeerBanManager` and exponential failure backoff.
    pub fn run_peer_health_probe_cycle(
        state: &Arc<Mutex<TestnetState>>,
        now_secs: u64,
    ) -> usize {
        let candidates: Vec<String> = {
            let guard = state.lock().unwrap_or_else(|e| e.into_inner());
            let mut due: Vec<(bool, bool, u64, String)> = guard
                .external_peers
                .iter()
                .filter_map(|(addr, rec)| {
                    if guard
                        .peer_ban_manager
                        .is_banned_with_ip(addr, rec.resolved_ip, now_secs)
                    {
                        return None;
                    }
                    let configured = guard.mining_peers.contains(addr);
                    let needs_probe = configured || !rec.verified_healthy
                        || now_secs.saturating_sub(rec.last_probe_secs) >= PEER_HEALTH_STALE_SECS;
                    if !needs_probe {
                        return None;
                    }
                    if rec.consecutive_failures > 0 {
                        let shift = rec.consecutive_failures.min(5);
                        let backoff = 10u64.saturating_mul(1u64 << shift).min(300);
                        if now_secs < rec.last_probe_secs.saturating_add(backoff) {
                            return None;
                        }
                    }
                    // Keep configured peers ahead of a backlog of public announcements.
                    Some((!configured, rec.verified_healthy, rec.last_probe_secs, addr.clone()))
                })
                .collect();
            due.sort();
            due.into_iter()
                .take(PEER_HEALTH_MAX_PER_CYCLE)
                .map(|(_, _, _, addr)| addr)
                .collect()
        };
        let mut probed = 0usize;
        for peer_addr in candidates {
            let _ = Self::probe_external_peer_health(state, &peer_addr);
            probed += 1;
        }
        probed
    }

    /// Clone the clean shutdown flag (`Arc<AtomicBool>`).
    pub fn shutdown_handle(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.shutdown)
    }

    /// Return the actual bound local socket address (useful when binding `127.0.0.1:0` in tests).
    pub fn local_addr(&self) -> io::Result<SocketAddr> {
        self.listener.local_addr()
    }

    /// Clone a handle to the shared thread-safe [`TestnetState`].
    pub fn state(&self) -> Arc<Mutex<TestnetState>> {
        Arc::clone(&self.state)
    }

    /// Configure the per-IP request rate limit (requests per 1-second window).
    pub fn set_rate_limit(&self, max_requests_per_sec: u32) {
        self.rate_limiter
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .set_limit(max_requests_per_sec);
    }

    fn write_early_error_and_close(tcp: &mut TcpStream, resp: &[u8]) {
        // M-15: Never block the single accept thread waiting on a 20 ms `tcp.read()` drain!
        let _ = tcp.set_write_timeout(Some(Duration::from_millis(50)));
        let _ = tcp.write_all(resp);
        let _ = tcp.flush();
        let _ = tcp.shutdown(Shutdown::Both);
    }

    fn check_rate_limit(&self, tcp: &mut TcpStream) -> bool {
        let allowed = match tcp.peer_addr() {
            Ok(sa) => self
                .rate_limiter
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .allow(sa.ip()),
            Err(_) => true,
        };
        if !allowed {
            let resp = HttpResponse::err_json(
                429,
                "Too Many Requests",
                "per-IP rate limit exceeded",
            )
            .to_http_bytes();
            Self::write_early_error_and_close(tcp, &resp);
        }
        allowed
    }

    /// Accept and serve HTTP/1.1 connections indefinitely with bounded concurrency
    /// (`MAX_CONCURRENT_CONNS`), per-IP concurrent connection cap (`MAX_CONNS_PER_IP`, `H-6`),
    /// and per-IP rate limiting, returning HTTP 429 / 503 when exceeded.
    pub fn serve_forever(&self) {
        self.start_peer_health_probe_loop();
        for stream in self.listener.incoming() {
            match stream {
                Ok(mut tcp) => {
                    if !self.check_rate_limit(&mut tcp) {
                        continue;
                    }
                    let peer_ip = tcp.peer_addr().ok().map(|sa| sa.ip());
                    let slot_guard = match try_acquire_conn_slot(
                        &self.active_conns,
                        &self.per_ip_conns,
                        peer_ip,
                    ) {
                        Ok(g) => g,
                        Err(true) => {
                            let resp = HttpResponse::err_json(
                                429,
                                "Too Many Requests",
                                "per-IP concurrent connection limit exceeded",
                            )
                            .to_http_bytes();
                            Self::write_early_error_and_close(&mut tcp, &resp);
                            continue;
                        }
                        Err(false) => {
                            let resp = HttpResponse::err_json(
                                503,
                                "Service Unavailable",
                                "server saturated: too many concurrent connections",
                            )
                            .to_http_bytes();
                            Self::write_early_error_and_close(&mut tcp, &resp);
                            continue;
                        }
                    };
                    let state = Arc::clone(&self.state);
                    let rate_limiter = Arc::clone(&self.rate_limiter);
                    thread::spawn(move || {
                        let _guard = slot_guard;
                        Self::handle_connection(
                            &state,
                            &rate_limiter,
                            &mut tcp,
                            MAX_HTTP_KEEPALIVE_REQUESTS,
                        );
                    });
                }
                Err(_) => continue,
            }
        }
    }

    /// Accept and serve HTTP/1.1 connections (including persistent keep-alive streams) until
    /// `self.shutdown_handle()` is set to `true`.
    pub fn serve_until_shutdown(&self) -> io::Result<()> {
        self.listener.set_nonblocking(true)?;
        while !self.shutdown.load(Ordering::Acquire) {
            match self.listener.accept() {
                Ok((mut tcp, _)) => {
                    let _ = tcp.set_nonblocking(false);
                    if !self.check_rate_limit(&mut tcp) {
                        continue;
                    }
                    let peer_ip = tcp.peer_addr().ok().map(|sa| sa.ip());
                    let slot_guard = match try_acquire_conn_slot(
                        &self.active_conns,
                        &self.per_ip_conns,
                        peer_ip,
                    ) {
                        Ok(g) => g,
                        Err(true) => {
                            let resp = HttpResponse::err_json(
                                429,
                                "Too Many Requests",
                                "per-IP concurrent connection limit exceeded",
                            )
                            .to_http_bytes();
                            Self::write_early_error_and_close(&mut tcp, &resp);
                            continue;
                        }
                        Err(false) => {
                            let resp = HttpResponse::err_json(
                                503,
                                "Service Unavailable",
                                "server saturated: too many concurrent connections",
                            )
                            .to_http_bytes();
                            Self::write_early_error_and_close(&mut tcp, &resp);
                            continue;
                        }
                    };
                    let state = Arc::clone(&self.state);
                    let rate_limiter = Arc::clone(&self.rate_limiter);
                    thread::spawn(move || {
                        let _guard = slot_guard;
                        Self::handle_connection(
                            &state,
                            &rate_limiter,
                            &mut tcp,
                            MAX_HTTP_KEEPALIVE_REQUESTS,
                        );
                    });
                }
                Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(2));
                }
                Err(_) => continue,
            }
        }
        Ok(())
    }

    /// Accept and serve exactly `count` HTTP/1.1 requests synchronously, then exit cleanly.
    /// Ideal for deterministic integration and unit tests.
    pub fn serve_n_requests(&self, count: usize) {
        let mut remaining = count;
        while remaining > 0 {
            if let Ok((mut tcp, _)) = self.listener.accept() {
                if self.check_rate_limit(&mut tcp) {
                    remaining -= Self::handle_connection(
                        &self.state,
                        &self.rate_limiter,
                        &mut tcp,
                        remaining.min(MAX_HTTP_KEEPALIVE_REQUESTS),
                    );
                } else {
                    remaining -= 1;
                }
            }
        }
    }

    /// H-14: Validate the HTTP `Host` header against loopback (`localhost`, `127.0.0.1`, `::1`),
    /// the local bound socket IP, or explicit `VRNM_ALLOWED_HOSTS` allowlist entries to defeat
    /// DNS-rebinding bypasses of same-origin CSRF checks on BOTH `GET` and `POST`.
    fn validate_http_host(local_addr: Option<SocketAddr>, raw_host: &str) -> Result<(), &'static str> {
        let h_trim = raw_host.trim();
        if h_trim.is_empty() {
            return Err("H-14: empty Host header rejected");
        }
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
                .parse::<IpAddr>()
                .is_ok_and(|ip| ip.is_loopback());
        let matches_local_sock = local_addr.is_some_and(|la| {
            host_only
                .parse::<IpAddr>()
                .is_ok_and(|ip| ip == la.ip())
        });
        let matches_env_allowlist = std::env::var("VRNM_ALLOWED_HOSTS")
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
            return Err("H-14: DNS-rebinding protection rejected disallowed Host header");
        }
        Ok(())
    }

    fn handle_connection(
        state: &Arc<Mutex<TestnetState>>,
        rate_limiter: &Mutex<IpRateLimiter>,
        stream: &mut TcpStream,
        request_limit: usize,
    ) -> usize {
        let _ = stream.set_nodelay(true);
        let _ = stream.set_write_timeout(Some(HTTP_WRITE_TIMEOUT));
        let local_addr = stream.local_addr().ok();
        let peer_ip = stream.peer_addr().ok().map(|sa| sa.ip());
        let mut read_buf = Vec::with_capacity(4096);

        let mut served = 0;
        for req_idx in 0..request_limit {
            let first_timeout = if req_idx == 0 {
                HTTP_READ_DEADLINE
            } else {
                HTTP_KEEPALIVE_IDLE_TIMEOUT
            };
            let (response, keep_alive) = match read_http_request_buffered(
                stream,
                &mut read_buf,
                first_timeout,
                req_idx > 0,
                peer_ip.filter(|_| req_idx > 0).map(|ip| (rate_limiter, ip)),
            ) {
                Ok(req) => {
                    let wants_ka = req.keep_alive && (req_idx + 1 < request_limit);
                    let resp = if let Some(ref h) = req.host
                        && let Err(msg) = Self::validate_http_host(local_addr, h)
                    {
                        HttpResponse::err_json(403, "Forbidden", msg)
                    } else {
                        Self::route_request(state, &req)
                    };
                    (resp, wants_ka)
                }
                Err(HttpReadError::CleanEof) => break,
                Err(HttpReadError::RateLimited) => (
                    HttpResponse::err_json(429, "Too Many Requests", "per-IP rate limit exceeded"),
                    false,
                ),
                Err(HttpReadError::PayloadTooLarge(err)) => (
                    HttpResponse::err_json(413, "Payload Too Large", &err),
                    false,
                ),
                Err(HttpReadError::BadRequest(err)) => {
                    (HttpResponse::err_json(400, "Bad Request", &err), false)
                }
            };
            served += 1;
            let bytes = response.to_http_bytes_with_keep_alive(keep_alive);
            if stream.write_all(&bytes).is_err() {
                break;
            }
            if !keep_alive {
                let _ = stream.flush();
                break;
            }
        }
        served
    }

    fn peers_json(guard: &TestnetState) -> String {
        let height = guard.blocks_finalized;
        let qber = guard.last_qber;
        let adv = std::env::var("VRNM_ADVERTISE")
            .ok()
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| guard.config.bind_addr.clone());
        let adv_esc = json_escape(&adv);
        let node_id = guard.wave_engine.local_validator_id;
        let mut arr = String::from("[");
        arr.push_str(&format!(
            "{{\"node_id\":{node_id},\"addr\":\"{adv_esc}\",\"height\":{height},\"pop_score\":100,\"qber\":{qber:.6},\"healthy\":true}}"
        ));
        // M-23: NEVER advertise unprobed announced peers as `"healthy": true`!
        for (addr, peer) in &guard.external_peers {
            if !peer.verified_healthy {
                continue;
            }
            let esc = json_escape(addr);
            arr.push_str(&format!(
                ",{{\"node_id\":{},\"addr\":\"{esc}\",\"height\":{},\"pop_score\":{},\"qber\":{:.6},\"healthy\":true}}",
                peer.node_id, peer.height, peer.pop_score, peer.qber
            ));
        }
        arr.push(']');
        arr
    }

    /// Perform an outbound HTTP `GET /health` reachability probe against an announced external
    /// peer OUTSIDE the global `TestnetState` lock, promoting `verified_healthy = true` ONLY
    /// when the remote endpoint responds with HTTP `200 OK` (M-23 / H-22).
    pub fn probe_external_peer_health(state: &Arc<Mutex<TestnetState>>, addr: &str) -> bool {
        let norm_key = addr.trim().to_ascii_lowercase();
        let (host, port) = match parse_peer_host_port(&norm_key) {
            Ok(hp) => hp,
            Err(_) => return false,
        };
        if is_ssrf_blocked_host(host) {
            return false;
        }
        let (hardened, is_banned) = {
            let guard = state.lock().unwrap_or_else(|e| e.into_inner());
            let now_secs = now_unix_secs();
            let banned = guard
                .peer_ban_manager
                .is_banned_with_ip(&norm_key, None, now_secs);
            (guard.hardened_mode, banned)
        };
        if is_banned {
            return false;
        }
        let resolved_ip = host
            .parse::<IpAddr>()
            .ok()
            .map(crate::p2p_mesh::canonicalize_ip)
            .or_else(|| crate::p2p_mesh::resolve_peer_ip(&norm_key));
        let Some(ip) = resolved_ip else {
            return false;
        };
        if crate::p2p_node::is_ssrf_blocked_ip_with_policy(ip, hardened) {
            return false;
        }
        {
            let guard = state.lock().unwrap_or_else(|e| e.into_inner());
            if guard
                .peer_ban_manager
                .is_banned_with_ip(&norm_key, Some(ip), now_unix_secs())
            {
                return false;
            }
        }
        let target_sock = std::net::SocketAddr::new(ip, port);
        let configured = {
            let g = state.lock().unwrap_or_else(|e| e.into_inner());
            g.mining_peers.contains(&norm_key)
        };
        if configured {
            return Self::probe_mining_peer(state, &norm_key, target_sock, hardened);
        }
        let reachable = match connect_peer_timeout(&target_sock, Duration::from_millis(750)) {
            Ok(mut stream) => {
                let _ = stream.set_read_timeout(Some(Duration::from_millis(750)));
                let _ = stream.set_write_timeout(Some(Duration::from_millis(750)));
                let req = format!(
                    "GET /health HTTP/1.1\r\nHost: {norm_key}\r\nConnection: close\r\n\r\n"
                );
                if stream.write_all(req.as_bytes()).is_ok() {
                    let mut buf = [0u8; 256];
                    match stream.read(&mut buf) {
                        Ok(n) if n >= 12 => {
                            let head = std::str::from_utf8(&buf[..n]).unwrap_or("");
                            head.starts_with("HTTP/1.1 200") || head.starts_with("HTTP/1.0 200")
                        }
                        _ => false,
                    }
                } else {
                    false
                }
            }
            Err(_) => false,
        };
        let now_secs = now_unix_secs();
        let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
        if reachable {
            if let Some(peer) = guard.external_peers.get_mut(&norm_key) {
                peer.verified_healthy = true;
                peer.last_probe_secs = now_secs;
                peer.consecutive_failures = 0;
            }
        } else {
            // M-3: Prune unreachable unverified peers immediately so dead announcements cannot
            // permanently occupy `external_peers` slots!
            if guard
                .external_peers
                .get(&norm_key)
                .is_some_and(|p| !p.verified_healthy)
            {
                guard.external_peers.remove(&norm_key);
            } else if let Some(peer) = guard.external_peers.get_mut(&norm_key) {
                peer.verified_healthy = false;
                peer.last_probe_secs = now_secs;
                peer.consecutive_failures = peer.consecutive_failures.saturating_add(1);
                let failures = peer.consecutive_failures;
                if failures >= 4 {
                    guard.peer_ban_manager.record_offense_with_ip(
                        &norm_key,
                        Some(ip),
                        BanReason::MalformedMessage,
                        now_secs,
                    );
                }
            }
        }
        reachable
    }

    /// Best-effort bounded background gossip push of a newly mined public block
    /// (`POST /p2p/mined_block`) to known external peers with strict SSRF enforcement.
    pub fn spawn_mined_block_gossip(
        peers: Vec<(String, Option<IpAddr>)>,
        hardened: bool,
        payload_json: String,
    ) {
        if peers.is_empty() {
            return;
        }
        let prev = ACTIVE_MINED_BLOCK_GOSSIP_TASKS.fetch_add(1, Ordering::AcqRel);
        if prev >= MAX_CONCURRENT_GOSSIP_TASKS {
            ACTIVE_MINED_BLOCK_GOSSIP_TASKS.fetch_sub(1, Ordering::AcqRel);
            return;
        }
        let spawn_res = thread::Builder::new()
            .name("vernam-mine-gossip".to_string())
            .spawn(move || {
                struct ActiveReset;
                impl Drop for ActiveReset {
                    fn drop(&mut self) {
                        ACTIVE_MINED_BLOCK_GOSSIP_TASKS.fetch_sub(1, Ordering::AcqRel);
                    }
                }
                let _reset = ActiveReset;
                let target_peers: Vec<(String, Option<IpAddr>)> =
                    peers.into_iter().take(MAX_MINED_BLOCK_GOSSIP_PEERS).collect();
                crate::http_fanout::fanout_for_each(
                    &target_peers,
                    TESTNET_MINED_BLOCK_GOSSIP_CONCURRENCY,
                    &TESTNET_GOSSIP_FANOUT_LIMITER,
                    None,
                    None,
                    "vernam-mine-peer",
                    |(peer_addr, cached_ip), _rem| {
                        let norm_key = peer_addr.trim().to_ascii_lowercase();
                        let Ok((host, port)) = parse_peer_host_port(&norm_key) else {
                            return;
                        };
                        if is_ssrf_blocked_host(host) {
                            return;
                        }
                        let resolved_ip = (*cached_ip)
                            .or_else(|| {
                                host.parse::<IpAddr>()
                                    .ok()
                                    .map(crate::p2p_mesh::canonicalize_ip)
                            })
                            .or_else(|| crate::p2p_mesh::resolve_peer_ip(&norm_key));
                        let Some(ip) = resolved_ip else {
                            return;
                        };
                        if crate::p2p_node::is_ssrf_blocked_ip_with_policy(ip, hardened) {
                            return;
                        }
                        let sock = std::net::SocketAddr::new(ip, port);
                        if let Ok(mut stream) =
                            connect_peer_timeout(&sock, Duration::from_millis(750))
                        {
                            let _ = stream.set_read_timeout(Some(Duration::from_millis(750)));
                            let _ = stream.set_write_timeout(Some(Duration::from_millis(750)));
                            let req = format!(
                                "POST /p2p/mined_block HTTP/1.1\r\nHost: {norm_key}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                                payload_json.len(),
                                payload_json
                            );
                            if stream.write_all(req.as_bytes()).is_ok() {
                                let _ = stream.flush();
                                let mut buf = [0u8; 256];
                                let _ = stream.read(&mut buf);
                            }
                        }
                    },
                );
            });
        if spawn_res.is_err() {
            ACTIVE_MINED_BLOCK_GOSSIP_TASKS.fetch_sub(1, Ordering::AcqRel);
        }
    }

    /// Enforce browser CSRF defenses on all mutating HTTP `POST` routes (H-36).
    fn check_post_csrf(req: &HttpRequest) -> Option<HttpResponse> {
        if req.method != "POST" {
            return None;
        }
        if let Some(ref sfs) = req.sec_fetch_site
            && sfs.trim().eq_ignore_ascii_case("cross-site")
        {
            return Some(HttpResponse::err_json(
                403,
                "Forbidden",
                "cross-site POST request rejected (Sec-Fetch-Site: cross-site)",
            ));
        }
        if let Some(ref origin) = req.origin {
            let orig = origin.trim();
            if !orig.is_empty() {
                let allowed_env = std::env::var("VRNM_CORS_ORIGIN").ok();
                let env_match = allowed_env.as_deref().is_some_and(|a| a == orig);
                let same_host = req.host.as_deref().is_some_and(|h| {
                    let h = h.trim();
                    orig.eq_ignore_ascii_case(&format!("http://{h}"))
                        || orig.eq_ignore_ascii_case(&format!("https://{h}"))
                });
                if !env_match && !same_host {
                    return Some(HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "cross-origin POST request rejected",
                    ));
                }
            }
        }
        let ct_media = req
            .content_type
            .as_deref()
            .and_then(|ct| ct.split(';').next())
            .map(|m| m.trim().to_ascii_lowercase());
        let allowed_ct = match ct_media.as_deref() {
            Some("application/json") => true,
            Some("application/octet-stream") | Some("application/vnd.vernam.wave")
                if is_wave_binary_path(&req.path) || is_session_register_path(&req.path) =>
            {
                true
            }
            _ => false,
        };
        if !allowed_ct {
            return Some(HttpResponse::err_json(
                415,
                "Unsupported Media Type",
                "POST requests require Content-Type: application/json (or application/octet-stream for wave/session routes)",
            ));
        }
        None
    }

    /// Route a parsed [`HttpRequest`] against `state` and produce an [`HttpResponse`].
    pub fn route_request(state: &Arc<Mutex<TestnetState>>, req: &HttpRequest) -> HttpResponse {
        if req.method == "OPTIONS" {
            return HttpResponse::no_content();
        }
        if let Some(csrf_err) = Self::check_post_csrf(req) {
            return csrf_err;
        }

        match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/") => HttpResponse::html(VERNAM_EXPLORER_HTML.to_string()),

            ("GET", "/health") => HttpResponse::ok_json(
                concat!(
                    "{\"status\":\"ok\",\"network\":\"vernam-vrnm-testnet\",\"version\":\"",
                    env!("CARGO_PKG_VERSION"),
                    "\"}"
                )
                .to_string(),
            ),

            ("GET", "/healthz") => HttpResponse::ok_json(
                concat!(
                    "{\"status\":\"alive\",\"version\":\"",
                    env!("CARGO_PKG_VERSION"),
                    "\"}"
                )
                .to_string(),
            ),

            ("GET", "/ready") => {
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.is_safety_or_kernel_frozen() {
                    HttpResponse::json(
                        503,
                        "Service Unavailable",
                        "{\"status\":\"not_ready\",\"safety_frozen\":true,\"error\":\"chain halted under Emergency Safety Freeze\"}".to_string(),
                    )
                } else {
                    HttpResponse::ok_json(format!(
                        "{{\"status\":\"ready\",\"safety_frozen\":false,\"blocks_finalized\":{},\"public_mining_height\":{}}}",
                        guard.blocks_finalized, guard.public_mining_height
                    ))
                }
            }

            ("GET", "/metrics") => {
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                HttpResponse::prometheus(guard.prometheus_metrics())
            }

            ("GET", "/mine/work") => {
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                HttpResponse::ok_json(guard.public_mining_work_json())
            }

            ("POST", "/mine/submit") => {
                let Some(height) = parse_json_u64(&req.body, "height") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing integer field 'height'");
                };
                let Some(challenge_hex) = parse_json_str(&req.body, "challenge_hex") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing string field 'challenge_hex'");
                };
                let Some(challenge) = parse_hex_32(&challenge_hex) else {
                    return HttpResponse::err_json(400, "Bad Request", "invalid 64-char hex 'challenge_hex'");
                };
                let Some(raw_payout) = parse_json_str(&req.body, "payout_address") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing string field 'payout_address'");
                };
                let payout_str = raw_payout.trim().to_string();
                let Ok((_, payout_addr)) = VernamAddress::from_bech32m(&payout_str) else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "invalid Bech32m 'payout_address' (expected vrnm1... or tvrnm1...)",
                    );
                };
                if payout_addr.as_bytes().iter().all(|&b| b == 0) {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "zero 'payout_address' is forbidden",
                    );
                }
                let Some(nonce) = parse_json_u64(&req.body, "nonce") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing integer field 'nonce'");
                };
                let Some(solve_ts) = parse_json_u64(&req.body, "solve_timestamp_secs") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing integer field 'solve_timestamp_secs'",
                    );
                };

                let (resp, gossip_job) = {
                    let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    if guard.is_safety_or_kernel_frozen() {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "chain halted under Emergency Safety Freeze; /mine/submit suspended",
                        );
                    }
                    let expected_height = guard.public_mining_height;
                    let expected_prev = guard.prev_work_hash;
                    let expected_chal = compute_public_mining_challenge(
                        guard.chain_id,
                        expected_height,
                        &expected_prev,
                    );
                    if height != expected_height || !ct_eq_32(&challenge, &expected_chal) {
                        let fresh = guard.public_mining_work_json();
                        let fresh_inner = fresh.trim_start_matches('{');
                        return HttpResponse::json(
                            409,
                            "Conflict",
                            format!(
                                "{{\"error\":\"stale mining height or challenge; resync immediately\",{fresh_inner}"
                            ),
                        );
                    }
                    let now_secs = now_unix_secs();
                    if let Err(msg) = guard.validate_public_mining_timestamp(solve_ts, now_secs) {
                        return HttpResponse::err_json(400, "Bad Request", msg);
                    }
                    let required_diff = guard.public_mining_required_difficulty();
                    let digest = compute_public_mining_pow_digest(
                        &expected_chal,
                        &payout_str,
                        solve_ts,
                        nonce,
                    );
                    if !NetworkDifficultyController::meets_target(&digest, required_diff) {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid PoW: SHA3-256 digest does not meet required network difficulty",
                        );
                    }

                    let canonical_payout = payout_str.to_ascii_lowercase();
                    if guard.mining_anti_cartel_enforced() {
                        // 1. Sliding-window dominance cap: reject if accepting this block would give
                        //    `payout_address` > 8 of the last 16 blocks (> 50%).
                        let existing_wins = guard
                            .recent_public_miners
                            .iter()
                            .filter(|(addr, _)| addr == &canonical_payout)
                            .count();
                        let evicted_is_same =
                            guard.recent_public_miners.len() >= PUBLIC_MINING_ANTI_CARTEL_WINDOW
                                && guard
                                    .recent_public_miners
                                    .front()
                                    .is_some_and(|(addr, _)| addr == &canonical_payout);
                        let projected_wins = existing_wins
                            .saturating_sub(usize::from(evicted_is_same))
                            .saturating_add(1);
                        if projected_wins > PUBLIC_MINING_ANTI_CARTEL_MAX_WINS {
                            return HttpResponse::err_json(
                                429,
                                "Too Many Requests",
                                "anti-cartel guard: payout address exceeded 50% share of recent 16-block mining window",
                            );
                        }
                        // 2. Per-address minimum solve cooldown (>= 2s) to prevent sub-second
                        //    LWMA-1 difficulty-oscillation bursts from a single cluster.
                        if let Some((_, last_ts)) = guard
                            .recent_public_miners
                            .iter()
                            .rev()
                            .find(|(addr, _)| addr == &canonical_payout)
                            && solve_ts.saturating_sub(*last_ts)
                                < PUBLIC_MINING_ANTI_CARTEL_COOLDOWN_SECS
                        {
                            return HttpResponse::err_json(
                                429,
                                "Too Many Requests",
                                "anti-cartel guard: per-address mining cooldown active (minimum 2s between solves)",
                            );
                        }
                    }

                    let rollback_cp = guard.capture_rollback_checkpoint();
                    let cur_epoch = guard.tokenomics.current_epoch();
                    let rem_epoch_budget = smooth_epoch_reward(cur_epoch)
                        .saturating_sub(guard.tokenomics.minted_in_current_epoch());
                    if rem_epoch_budget == 0 {
                        let _ = guard.tokenomics.settle_epoch();
                    }
                    let reward_vern = guard.public_mining_reward_vern();
                    if reward_vern == 0 {
                        if let Some(cp) = rollback_cp {
                            guard.restore_rollback_checkpoint(cp);
                        }
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "supply cap reached; no remaining mining reward budget",
                        );
                    }
                    if let Err(e) = guard.tokenomics.mint_pop_mining_payout(reward_vern) {
                        if let Some(cp) = rollback_cp {
                            guard.restore_rollback_checkpoint(cp);
                        }
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            &format!("tokenomics payout rejected: {e}"),
                        );
                    }
                    let new_bal = {
                        let entry = guard.address_balances.entry(payout_addr).or_insert(0);
                        *entry = entry.saturating_add(reward_vern);
                        *entry
                    };
                    let active_ep = guard.tokenomics.current_epoch();
                    if guard.tokenomics.minted_in_current_epoch() >= smooth_epoch_reward(active_ep) {
                        let _ = guard.tokenomics.settle_epoch();
                    }
                    let next_diff_raw = match guard
                        .difficulty_controller
                        .record_solve_validated(solve_ts, now_secs)
                    {
                        Ok(d) => d,
                        Err(e) => {
                            if let Some(cp) = rollback_cp {
                                guard.restore_rollback_checkpoint(cp);
                            }
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                &format!("invalid solve_timestamp_secs for LWMA-1: {e}"),
                            );
                        }
                    };
                    guard.last_public_mining_ts = guard.last_public_mining_ts.max(solve_ts);
                    guard.public_mining_height = guard.public_mining_height.saturating_add(1);
                    guard.blocks_finalized = guard.blocks_finalized.saturating_add(1);
                    guard.prev_work_hash = digest;
                    guard.record_recent_public_miner(canonical_payout, solve_ts);
                    let next_diff = guard.public_mining_required_difficulty().max(next_diff_raw);
                    guard.push_event(format!(
                        "PUBLIC MINE: height #{height} mined by {payout_str} (+{reward_vern} vern, diff={required_diff})"
                    ));
                    if let Err(e) = guard.try_persist_snapshot() {
                        if let Some(cp) = rollback_cp {
                            guard.restore_rollback_checkpoint(cp);
                        }
                        return HttpResponse::err_json(500, "Internal Server Error", &e);
                    }

                    let mut peers: Vec<_> = guard.external_peers.iter()
                        .map(|(addr, rec)| (
                            !guard.mining_peers.contains(addr),
                            !rec.verified_healthy,
                            addr.clone(),
                            rec.resolved_ip,
                        ))
                        .collect();
                    peers.sort();
                    let gossip_peers = peers.into_iter()
                        .take(MAX_MINED_BLOCK_GOSSIP_PEERS)
                        .map(|(_, _, addr, ip)| (addr, ip))
                        .collect();
                    let gossip_payload = mining_history::proof_json(
                        height, &expected_chal, &expected_prev, &payout_str, nonce, required_diff, solve_ts,
                    );
                    guard.remember_mined_proof(gossip_payload.clone());
                    let resp = HttpResponse::ok_json(format!(
                        concat!(
                            "{{",
                            "\"accepted\":true,",
                            "\"height\":{},",
                            "\"next_height\":{},",
                            "\"epoch\":{},",
                            "\"work_hash\":\"{}\",",
                            "\"payout_address\":\"{}\",",
                            "\"payout_vern\":{},",
                            "\"new_balance_vern\":{},",
                            "\"network_difficulty\":{},",
                            "\"next_difficulty\":{},",
                            "\"total_minted_vern\":{},",
                            "\"circulating_supply_vern\":{}",
                            "}}"
                        ),
                        height,
                        guard.public_mining_height,
                        guard.tokenomics.current_epoch(),
                        hex_encode(&digest),
                        json_escape(&payout_str),
                        reward_vern,
                        new_bal,
                        required_diff,
                        next_diff,
                        guard.tokenomics.total_minted(),
                        guard.tokenomics.circulating_supply(),
                    ));
                    (resp, (gossip_peers, guard.hardened_mode, gossip_payload))
                };
                Self::spawn_mined_block_gossip(gossip_job.0, gossip_job.1, gossip_job.2);
                resp
            }

            ("POST", "/p2p/mined_block") => {
                let Some(height) = parse_json_u64(&req.body, "height") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing integer field 'height'");
                };
                let Some(challenge_hex) = parse_json_str(&req.body, "challenge_hex") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing string field 'challenge_hex'");
                };
                let Some(challenge) = parse_hex_32(&challenge_hex) else {
                    return HttpResponse::err_json(400, "Bad Request", "invalid 64-char hex 'challenge_hex'");
                };
                let Some(prev_hex) = parse_json_str(&req.body, "prev_work_hash") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing string field 'prev_work_hash'");
                };
                let Some(prev_hash) = parse_hex_32(&prev_hex) else {
                    return HttpResponse::err_json(400, "Bad Request", "invalid 64-char hex 'prev_work_hash'");
                };
                let Some(raw_payout) = parse_json_str(&req.body, "payout_address") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing string field 'payout_address'");
                };
                let payout_str = raw_payout.trim().to_string();
                let Ok((_, payout_addr)) = VernamAddress::from_bech32m(&payout_str) else {
                    return HttpResponse::err_json(400, "Bad Request", "invalid Bech32m 'payout_address'");
                };
                if payout_addr.as_bytes().iter().all(|&b| b == 0) {
                    return HttpResponse::err_json(400, "Bad Request", "zero 'payout_address' is forbidden");
                }
                let Some(nonce) = parse_json_u64(&req.body, "nonce") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing integer field 'nonce'");
                };
                let Some(claimed_diff) = parse_json_u64(&req.body, "required_diff") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing integer field 'required_diff'",
                    );
                };
                let Some(solve_ts) = parse_json_u64(&req.body, "solve_timestamp_secs") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing integer field 'solve_timestamp_secs'",
                    );
                };

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "chain halted under Emergency Safety Freeze; /p2p/mined_block suspended",
                    );
                }
                if height < guard.public_mining_height {
                    return HttpResponse::ok_json(format!(
                        "{{\"accepted\":false,\"duplicate\":true,\"local_height\":{}}}",
                        guard.public_mining_height
                    ));
                }
                if height != guard.public_mining_height || !ct_eq_32(&prev_hash, &guard.prev_work_hash) {
                    return HttpResponse::json(
                        409,
                        "Conflict",
                        format!(
                            "{{\"error\":\"mined block height or prev_work_hash mismatch\",\"local_height\":{},\"local_prev_work_hash\":\"{}\"}}",
                            guard.public_mining_height,
                            hex_encode(&guard.prev_work_hash),
                        ),
                    );
                }
                let expected_chal = compute_public_mining_challenge(
                    guard.chain_id,
                    height,
                    &guard.prev_work_hash,
                );
                if !ct_eq_32(&challenge, &expected_chal) {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "gossiped mined block challenge does not match local chain_id/height/prev_work_hash",
                    );
                }
                // CRIT-01: Require exact match against local LWMA-1 required difficulty AND strict
                // monotonic bounded solve timestamp BEFORE committing any state!
                let local_diff = guard.public_mining_required_difficulty();
                if claimed_diff != local_diff {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        &format!(
                            "gossiped mined block required_diff mismatch (claimed {claimed_diff} != local {local_diff})"
                        ),
                    );
                }
                let now_secs = now_unix_secs();
                if let Err(msg) = guard.validate_public_mining_timestamp(solve_ts, now_secs) {
                    return HttpResponse::err_json(400, "Bad Request", msg);
                }
                let digest = compute_public_mining_pow_digest(
                    &expected_chal,
                    &payout_str,
                    solve_ts,
                    nonce,
                );
                if !NetworkDifficultyController::meets_target(&digest, local_diff) {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "gossiped mined block failed independent SHA3-256 PoW verification",
                    );
                }

                let rollback_cp = guard.capture_rollback_checkpoint();
                let cur_epoch = guard.tokenomics.current_epoch();
                let rem_epoch_budget = smooth_epoch_reward(cur_epoch)
                    .saturating_sub(guard.tokenomics.minted_in_current_epoch());
                if rem_epoch_budget == 0 {
                    let _ = guard.tokenomics.settle_epoch();
                }
                let reward_vern = guard.public_mining_reward_vern();
                if reward_vern == 0 {
                    if let Some(cp) = rollback_cp {
                        guard.restore_rollback_checkpoint(cp);
                    }
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "supply cap reached; cannot apply gossiped mined block",
                    );
                }
                if let Err(e) = guard.tokenomics.mint_pop_mining_payout(reward_vern) {
                    if let Some(cp) = rollback_cp {
                        guard.restore_rollback_checkpoint(cp);
                    }
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        &format!("tokenomics payout rejected on gossiped block: {e}"),
                    );
                }
                let new_bal = {
                    let entry = guard.address_balances.entry(payout_addr).or_insert(0);
                    *entry = entry.saturating_add(reward_vern);
                    *entry
                };
                let active_ep = guard.tokenomics.current_epoch();
                if guard.tokenomics.minted_in_current_epoch() >= smooth_epoch_reward(active_ep) {
                    let _ = guard.tokenomics.settle_epoch();
                }
                if let Err(e) = guard
                    .difficulty_controller
                    .record_solve_validated(solve_ts, now_secs)
                {
                    if let Some(cp) = rollback_cp {
                        guard.restore_rollback_checkpoint(cp);
                    }
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        &format!("gossiped mined block failed LWMA-1 timestamp validation: {e}"),
                    );
                }
                guard.last_public_mining_ts = guard.last_public_mining_ts.max(solve_ts);
                guard.public_mining_height = guard.public_mining_height.saturating_add(1);
                guard.blocks_finalized = guard.blocks_finalized.saturating_add(1);
                guard.prev_work_hash = digest;
                // Record gossiped winner for metrics/window accuracy without ever rejecting valid
                // cross-node gossip blocks (anti-cartel guard applies ONLY to POST /mine/submit).
                guard.record_recent_public_miner(payout_str.to_ascii_lowercase(), solve_ts);
                guard.push_event(format!(
                    "P2P MINED BLOCK: height #{height} synced for {payout_str} (+{reward_vern} vern, diff={local_diff})"
                ));
                if let Err(e) = guard.try_persist_snapshot() {
                    if let Some(cp) = rollback_cp {
                        guard.restore_rollback_checkpoint(cp);
                    }
                    return HttpResponse::err_json(500, "Internal Server Error", &e);
                }
                guard.remember_mined_proof(mining_history::proof_json(
                    height, &expected_chal, &prev_hash, &payout_str, nonce, local_diff, solve_ts,
                ));
                HttpResponse::ok_json(format!(
                    "{{\"accepted\":true,\"duplicate\":false,\"height\":{},\"next_height\":{},\"work_hash\":\"{}\",\"payout_vern\":{},\"new_balance_vern\":{}}}",
                    height,
                    guard.public_mining_height,
                    hex_encode(&digest),
                    reward_vern,
                    new_bal,
                ))
            }

            ("GET", "/p2p/tip") => {
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                guard.mining_tip_response()
            }
            ("GET", path) if path.starts_with("/p2p/mined_block/") => {
                let Some(height) = path.strip_prefix("/p2p/mined_block/")
                    .and_then(|s| s.parse::<u64>().ok()) else {
                    return HttpResponse::err_json(400, "Bad Request", "invalid block height");
                };
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                match guard.mined_proof(height) {
                    Some(body) => HttpResponse::ok_json(body),
                    None => HttpResponse::err_json(404, "Not Found", "mining proof unavailable"),
                }
            }

            ("GET", "/p2p/peers") => {
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                HttpResponse::ok_json(Self::peers_json(&guard))
            }

            ("POST", "/p2p/announce") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(raw_addr) = parse_json_str(&req.body, "addr") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing string field 'addr'");
                };
                let trimmed = raw_addr.trim();
                let (host, _port) = match parse_peer_host_port(trimmed) {
                    Ok(hp) => hp,
                    Err(msg) => return HttpResponse::err_json(400, "Bad Request", msg),
                };
                if is_ssrf_blocked_host(host) {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "SSRF protection: blocked peer IP address",
                    );
                }
                let node_id = parse_json_u64(&req.body, "node_id").unwrap_or(100);
                let height = parse_json_u64(&req.body, "height").unwrap_or(0);
                let pop_score = parse_json_u64(&req.body, "pop_score").unwrap_or(100);
                // H-35: NEVER call blocking `to_socket_addrs()` on an HTTP worker thread!
                // Accept literal IPs, non-hardened `localhost`, or already-cached DNS entries only.
                let pre_resolved_ip = host
                    .parse::<IpAddr>()
                    .ok()
                    .map(crate::p2p_mesh::canonicalize_ip)
                    .or_else(|| crate::p2p_mesh::cached_or_literal_peer_ip(trimmed))
                    .or_else(|| {
                        if host.eq_ignore_ascii_case("localhost") {
                            Some(IpAddr::V4(std::net::Ipv4Addr::LOCALHOST))
                        } else {
                            None
                        }
                    });
                let Some(resolved_ip) = pre_resolved_ip else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "H-35: /p2p/announce requires a literal IP address or pre-resolved cached host (blocking DNS disabled on HTTP worker thread)",
                    );
                };
                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.hardened_mode {
                    if crate::p2p_node::is_ssrf_blocked_ip_with_policy(resolved_ip, true) {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "SSRF protection: private/loopback/metadata IP blocked in hardened mode",
                        );
                    }
                } else if crate::p2p_node::is_ssrf_blocked_ip(resolved_ip) {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "SSRF protection: peer resolved to blocked metadata/link-local IP",
                    );
                }
                let self_adv = std::env::var("VRNM_ADVERTISE")
                    .ok()
                    .filter(|s| !s.is_empty())
                    .unwrap_or_else(|| guard.config.bind_addr.clone());
                let norm_key = trimmed.to_ascii_lowercase();
                if norm_key != self_adv.to_ascii_lowercase()
                    && norm_key != guard.config.bind_addr.to_ascii_lowercase()
                {
                    // M-23 (mirroring P2pNode H-33): Forbid unauthenticated overwrites of existing
                    // peer metadata (node_id, height, pop_score, verified_healthy)!
                    if guard.external_peers.contains_key(&norm_key) {
                        return HttpResponse::ok_json(Self::peers_json(&guard));
                    }
                    // M-3: Evict expired unverified probation peers before checking global/subnet caps
                    // so dead unauthenticated announcements can NEVER permanently exhaust `external_peers`.
                    let now_ts = now_unix_secs();
                    let TestnetState { mining_peers, external_peers, .. } = &mut *guard;
                    external_peers.retain(|addr, rec| {
                        mining_peers.contains(addr) || rec.verified_healthy
                            || now_ts.saturating_sub(rec.announced_at_secs) < UNVERIFIED_PEER_TTL_SECS
                    });
                    if guard.external_peers.len() >= MAX_EXTERNAL_PEERS {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "external peer table full",
                        );
                    }
                    // H-29: Derive subnet diversity keys from each peer's permanently stored
                    // `resolved_ip` so peer_ip_cache TTL expiry/eviction can never bypass caps!
                    if let Some(subnet) = peer_subnet_key_with_ip(&norm_key, Some(resolved_ip)) {
                        let same_subnet_count = guard
                            .external_peers
                            .iter()
                            .filter(|(k, rec)| {
                                peer_subnet_key_with_ip(k, rec.resolved_ip).as_ref()
                                    == Some(&subnet)
                            })
                            .count();
                        if same_subnet_count >= MAX_PEERS_PER_SUBNET {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "eclipse protection: per-subnet peer cap exceeded",
                            );
                        }
                    }
                    // M-23 (mirroring P2pNode H-22): Newly announced peers start with
                    // `verified_healthy = false` until outbound reachability succeeds!
                    guard.external_peers.insert(
                        norm_key,
                        ExternalPeerRecord {
                            node_id,
                            height,
                            pop_score,
                            qber: 0.0,
                            verified_healthy: false,
                            resolved_ip: Some(resolved_ip),
                            announced_at_secs: now_ts,
                            last_probe_secs: 0,
                            consecutive_failures: 0,
                        },
                    );
                    guard.push_event(format!("P2P PEER JOINED (unverified): node #{node_id} ({trimmed})"));
                }
                HttpResponse::ok_json(Self::peers_json(&guard))
            }

            ("POST", "/account/register") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(account_id_u64) = parse_json_u64(&req.body, "account_id") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'account_id'",
                    );
                };
                let Ok(account_id) = u32::try_from(account_id_u64) else {
                    return HttpResponse::err_json(400, "Bad Request", "account_id exceeds u32");
                };

                let count_opt = parse_json_u64(&req.body, "count");
                let explicit_pad_opt = parse_json_u64(&req.body, "pad_id");
                let explicit_r_opt = parse_json_str(&req.body, "r");
                let explicit_s_opt = parse_json_str(&req.body, "s");
                let ots_root_opt = parse_json_str(&req.body, "ots_root");
                let auth_pad_opt = parse_json_u64(&req.body, "auth_pad_id");
                let auth_tag_str_opt = parse_json_str(&req.body, "auth_tag");

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                // H-34 & HIGH-09: Enforce Emergency Safety Freeze & DurableKernel freeze FIRST on ALL /account/register paths.
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "EMERGENCY SAFETY FREEZE active: refusing POST /account/register",
                    );
                }
                if let Err(e) = guard.validate_account_id(account_id) {
                    return HttpResponse::err_json(400, "Bad Request", &e);
                }

                let already_registered = guard.auth_keys.is_registered(account_id);
                let has_express = guard.bft.validators[0].ledger.balance_of(account_id) > 0;
                let has_shielded = guard
                    .shielded_ledger
                    .reconstruct_balance(account_id as usize)
                    .unwrap_or(0)
                    > 0;
                let has_nonce = guard.sender_nonces.get(&account_id).copied().unwrap_or(0) > 0;

                // Non-custodial offline keygen commitment registration (zero secret keys sent to node).
                // H-28, H-34 & M-12: Disabled in hardened mode (403 Forbidden); in devnet mode
                // executes strictly AFTER safety-freeze/existing-account checks AND requires
                // cryptographic Proof-of-Possession (`ots_pubkey_hex` + `ots_pop_sig_hex`) over
                // `VRNM_OTS_ROOT_POP_V1` so unauthenticated callers can never pre-squat account IDs!
                if let Some(ots_root_hex) = ots_root_opt {
                    if guard.hardened_mode {
                        return HttpResponse::err_json(
                            403,
                            "Forbidden",
                            "M-12: POST /account/register ots_root is disabled in hardened mode; Bech32m addresses are self-authenticating via POST /tx/signed",
                        );
                    }
                    if guard.auth_commitments.contains_key(&account_id) {
                        return HttpResponse::err_json(
                            409,
                            "Conflict",
                            "account_id already has a registered ots_root commitment; unauthenticated overwrite forbidden",
                        );
                    }
                    if already_registered {
                        return HttpResponse::err_json(
                            409,
                            "Conflict",
                            "H-34: account_id already has registered CW-MAC keys; unauthenticated ots_root lockout forbidden",
                        );
                    }
                    if has_express || has_shielded || has_nonce {
                        return HttpResponse::err_json(
                            409,
                            "Conflict",
                            "H-34: cannot claim unauthenticated ots_root on an account with existing balance or nonce",
                        );
                    }
                    // L-21: Strict 64-char ASCII hex validation (no `.filter_map` silent drop!).
                    let Some(bytes) = decode_hex_bytes(&ots_root_hex).filter(|b| b.len() == 32)
                    else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid 64-hex 'ots_root' commitment",
                        );
                    };
                    let mut ots_root = [0u8; 32];
                    ots_root.copy_from_slice(&bytes);
                    // M-12: Require cryptographic Proof-of-Possession proving the caller controls
                    // the OTS private tree behind `ots_root`!
                    let Some(pk_bytes) = parse_json_str(&req.body, "ots_pubkey_hex")
                        .and_then(|s| decode_hex_bytes(&s))
                    else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "M-12: ots_root registration requires valid hex 'ots_pubkey_hex' Proof-of-Possession",
                        );
                    };
                    let Ok(ots_pk) = OtsPublicKey::from_bytes(&pk_bytes) else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "M-12: malformed 'ots_pubkey_hex'",
                        );
                    };
                    if !ct_eq_32(&ots_pk.root, &ots_root) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "M-12: ots_pubkey_hex root does not match ots_root",
                        );
                    }
                    let Some(sig_bytes) = parse_json_str(&req.body, "ots_pop_sig_hex")
                        .and_then(|s| decode_hex_bytes(&s))
                    else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "M-12: ots_root registration requires valid hex 'ots_pop_sig_hex' Proof-of-Possession",
                        );
                    };
                    let Ok(ots_sig) = OtsSignature::from_bytes(&sig_bytes) else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "M-12: malformed 'ots_pop_sig_hex'",
                        );
                    };
                    let pop_msg = domain_digest_256(
                        b"VRNM_OTS_ROOT_POP_V1",
                        &[
                            &guard.chain_id.to_le_bytes(),
                            &account_id.to_le_bytes(),
                            &ots_root,
                        ],
                    );
                    if verify_ots_signature(
                        &ots_pk,
                        TxDomain::KeyRotate,
                        guard.chain_id,
                        &pop_msg,
                        &ots_sig,
                    )
                    .is_err()
                    {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "M-12: invalid OTS Proof-of-Possession signature for ots_root",
                        );
                    }
                    let mut staged_leaves = match SpentLeafRegistry::from_bytes(
                        &guard.spent_leaf_registry.to_bytes(),
                    ) {
                        Ok(r) => r,
                        Err(e) => {
                            return HttpResponse::err_json(
                                500,
                                "Internal Server Error",
                                &format!("internal spent_leaf_registry clone failed: {e}"),
                            );
                        }
                    };
                    let pop_addr = ots_pk.address();
                    if let Err(e) = staged_leaves.mark_spent(pop_addr, ots_sig.leaf_index, pop_msg) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            &format!("M-12: replayed OTS Proof-of-Possession leaf: {e}"),
                        );
                    }
                    let rollback_cp = guard.capture_rollback_checkpoint();
                    let address_hash = domain_digest_256(
                        b"VRNM_ADDR_V1",
                        &[&account_id.to_le_bytes(), &ots_root],
                    );
                    guard.spent_leaf_registry = staged_leaves;
                    guard
                        .persisted_spent_leaves
                        .push((pop_addr, ots_sig.leaf_index, pop_msg));
                    guard.auth_commitments.insert(
                        account_id,
                        PersistedAuthCommitment {
                            account_id,
                            address_hash,
                            ots_root,
                            uss_commitment: [0u8; 16],
                        },
                    );
                    // H-15: Fail closed and roll back RAM on persistence failure!
                    if let Err(e) = guard.try_persist_snapshot() {
                        if let Some(cp) = rollback_cp {
                            guard.restore_rollback_checkpoint(cp);
                        }
                        return HttpResponse::err_json(500, "Internal Server Error", &e);
                    }
                    return HttpResponse::ok_json(format!(
                        "{{\"status\":\"commitment_registered\",\"account_id\":{},\"custodial_keygen\":false}}",
                        account_id
                    ));
                }

                // C-24: In hardened mode, ALL legacy CW-MAC registration (both server-generated
                // `count` AND client-supplied explicit `(pad_id, r, s)`) is strictly forbidden!
                if guard.hardened_mode {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "legacy CW-MAC account registration is disabled in hardened mode; submit cryptographic POST /tx/signed",
                    );
                }

                // C-24: Reject CW-MAC registration if account_id already has a non-custodial
                // `ots_root` commitment in `auth_commitments`.
                if guard.auth_commitments.contains_key(&account_id) {
                    return HttpResponse::err_json(
                        409,
                        "Conflict",
                        "account_id already has a registered non-custodial ots_root commitment; CW-MAC registration forbidden",
                    );
                }

                if !already_registered {
                    // C-24: Reject unauthenticated initial CW-MAC claim on an already-funded or
                    // previously active account (non-zero balance or nonce).
                    if has_express || has_shielded || has_nonce {
                        return HttpResponse::err_json(
                            409,
                            "Conflict",
                            "cannot claim initial CW-MAC keys for an account with existing balance or nonce",
                        );
                    }
                }
                let refill_auth = if already_registered {
                    if auth_pad_opt.is_none() && auth_tag_str_opt.is_none() {
                        return HttpResponse::err_json(
                            409,
                            "Conflict",
                            "account_id already registered; provide valid auth_pad_id and auth_tag to refill keys",
                        );
                    }
                    let Some(auth_pad_id) = auth_pad_opt else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "missing integer field 'auth_pad_id' for key refill",
                        );
                    };
                    let Some(tag_str) = auth_tag_str_opt else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "missing hex field 'auth_tag' for key refill",
                        );
                    };
                    let Some(auth_tag) = parse_hex_16(&tag_str) else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "invalid 32-char hex 'auth_tag'",
                        );
                    };
                    Some((auth_pad_id, auth_tag))
                } else {
                    None
                };

                if let Some(count_u64) = count_opt {
                    let Ok(count) = usize::try_from(count_u64) else {
                        return HttpResponse::err_json(400, "Bad Request", "invalid 'count'");
                    };
                    let rollback_cp = guard.capture_rollback_checkpoint();
                    let result = match refill_auth {
                        Some((auth_pad_id, auth_tag)) => guard
                            .auth_keys
                            .refill_generated(account_id, count, auth_pad_id, &auth_tag),
                        None => guard
                            .auth_keys
                            .register_new_generated(account_id, count)
                            .map_err(AuthenticatedOpError::BadRequest),
                    };
                    match result {
                        Ok(keys) => {
                            // C-24, HIGH-09 & H-15: Durably persist updated auth_keys, rolling back on failure!
                            if let Err(e) = guard.try_persist_snapshot() {
                                if let Some(cp) = rollback_cp {
                                    guard.restore_rollback_checkpoint(cp);
                                }
                                return HttpResponse::err_json(500, "Internal Server Error", &e);
                            }
                            let mut keys_json = String::from("[");
                            for (i, &(pad_id, r, s)) in keys.iter().enumerate() {
                                if i > 0 {
                                    keys_json.push(',');
                                }
                                keys_json.push_str(&format!(
                                    "{{\"pad_id\":{},\"r\":\"0x{:032x}\",\"s\":\"0x{:032x}\"}}",
                                    pad_id, r, s
                                ));
                            }
                            keys_json.push(']');
                            HttpResponse::ok_json(format!(
                                "{{\"status\":\"registered\",\"deprecated_custodial_keygen\":true,\"account_id\":{},\"keys\":{}}}",
                                account_id, keys_json
                            ))
                        }
                        Err(AuthenticatedOpError::Unauthorized(msg)) => {
                            HttpResponse::err_json(401, "Unauthorized", &msg)
                        }
                        Err(AuthenticatedOpError::BadRequest(msg)) => {
                            HttpResponse::err_json(400, "Bad Request", &msg)
                        }
                    }
                } else if let (Some(pad_id), Some(r_str), Some(s_str)) =
                    (explicit_pad_opt, explicit_r_opt, explicit_s_opt)
                {
                    let Some(r) = parse_hex_u128(&r_str) else {
                        return HttpResponse::err_json(400, "Bad Request", "invalid hex field 'r'");
                    };
                    let Some(s) = parse_hex_u128(&s_str) else {
                        return HttpResponse::err_json(400, "Bad Request", "invalid hex field 's'");
                    };
                    let rollback_cp = guard.capture_rollback_checkpoint();
                    let result = match refill_auth {
                        Some((auth_pad_id, auth_tag)) => guard.auth_keys.refill_explicit(
                            account_id,
                            pad_id,
                            r,
                            s,
                            auth_pad_id,
                            &auth_tag,
                        ),
                        None => guard
                            .auth_keys
                            .register_new_explicit(account_id, pad_id, r, s)
                            .map_err(AuthenticatedOpError::BadRequest),
                    };
                    match result {
                        Ok(()) => {
                            // C-24, HIGH-09 & H-15: Durably persist updated auth_keys, rolling back on failure!
                            if let Err(e) = guard.try_persist_snapshot() {
                                if let Some(cp) = rollback_cp {
                                    guard.restore_rollback_checkpoint(cp);
                                }
                                return HttpResponse::err_json(500, "Internal Server Error", &e);
                            }
                            HttpResponse::ok_json(format!(
                                "{{\"status\":\"registered\",\"account_id\":{},\"pad_id\":{},\"active_keys\":{}}}",
                                account_id,
                                pad_id,
                                guard.auth_keys.active_key_count(account_id),
                            ))
                        }
                        Err(AuthenticatedOpError::Unauthorized(msg)) => {
                            HttpResponse::err_json(401, "Unauthorized", &msg)
                        }
                        Err(AuthenticatedOpError::BadRequest(msg)) => {
                            HttpResponse::err_json(400, "Bad Request", &msg)
                        }
                    }
                } else {
                    HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "expected 'count' (1..=64) or explicit ('pad_id', 'r', 's')",
                    )
                }
            }

            ("POST", "/pop/mine") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "server-side self-mining disabled; submit real pre-commitments to POST /pop/commit and verified proofs to POST /pop/submit",
                )
            }

            ("POST", "/pop/commit") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(validator_id) = parse_json_u64(&req.body, "validator_id") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'validator_id'",
                    );
                };
                let Some(pad_pages_u64) = parse_json_u64(&req.body, "pad_pages_mined") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'pad_pages_mined'",
                    );
                };
                let Some(beaver_triples_u64) = parse_json_u64(&req.body, "beaver_triples_mined")
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'beaver_triples_mined'",
                    );
                };
                let pad_pages_mined = pad_pages_u64 as usize;
                let beaver_triples_mined = beaver_triples_u64 as usize;
                if pad_pages_mined == 0 || pad_pages_mined > MAX_REMOTE_POP_PAD_PAGES {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "pad_pages_mined must be in 1..=1024",
                    );
                }
                if beaver_triples_mined == 0 || beaver_triples_mined > MAX_REMOTE_POP_BEAVER_TRIPLES
                {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "beaver_triples_mined must be in 1..=4096",
                    );
                }
                let Some(digest_strs) =
                    parse_json_str_array(&req.body, "page_digests", MAX_REMOTE_POP_PAD_PAGES)
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid array field 'page_digests'",
                    );
                };
                if digest_strs.len() != pad_pages_mined {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "page_digests length does not match pad_pages_mined",
                    );
                }
                let mut page_digests = Vec::with_capacity(pad_pages_mined);
                for ds in &digest_strs {
                    let Some(d) = parse_hex_32(ds) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid 64-char SHA3-256 hex digest in 'page_digests'",
                        );
                    };
                    page_digests.push(d);
                }
                let Some(batch_commit_str) = parse_json_str(&req.body, "batch_commitment") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing hex field 'batch_commitment'",
                    );
                };
                let Some(batch_commitment) = parse_hex_32(&batch_commit_str) else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "invalid 64-char hex 'batch_commitment'",
                    );
                };

                // C-04 & C-05: Require collision-resistant SHA3-256 Beaver triple commitment!
                let Some(beaver_digest_strs) = parse_json_str_array(
                    &req.body,
                    "beaver_triple_digests",
                    MAX_REMOTE_POP_BEAVER_TRIPLES,
                ) else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid array field 'beaver_triple_digests'",
                    );
                };
                if beaver_digest_strs.len() != beaver_triples_mined {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "beaver_triple_digests length does not match beaver_triples_mined",
                    );
                }
                let mut beaver_triple_digests = Vec::with_capacity(beaver_triples_mined);
                for ds in &beaver_digest_strs {
                    let Some(d) = parse_hex_32(ds) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid 64-char SHA3-256 hex digest in 'beaver_triple_digests'",
                        );
                    };
                    beaver_triple_digests.push(d);
                }
                let Some(beaver_commitment) = parse_json_str(&req.body, "beaver_commitment")
                    .and_then(|s| parse_hex_32(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid 64-char hex 'beaver_commitment'",
                    );
                };
                let Some(commit_epoch_claimed) = parse_json_u64(&req.body, "epoch") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing integer field 'epoch'",
                    );
                };

                // Constant-time verification of BOTH SHA3-256 pre-challenge commitment roots (C-04).
                let expected_pre_commit =
                    compute_pages_sha3_root(validator_id, commit_epoch_claimed, &page_digests);
                if !ct_eq_32(&expected_pre_commit, &batch_commitment) {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "pre-commitment batch_commitment root verification failed",
                    );
                }
                let expected_beaver_commit = compute_beaver_sha3_root(
                    validator_id,
                    commit_epoch_claimed,
                    &beaver_triple_digests,
                );
                if !ct_eq_32(&expected_beaver_commit, &beaver_commitment) {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "pre-commitment beaver_commitment root verification failed",
                    );
                }

                // MED-05: Authenticate validator identity, epoch claim, pending-commit state,
                // and anti-replay digest STRICTLY BEFORE invoking `run_testnet_beacon_round` or
                // fixing `guard.current_epoch_beacon`!
                let (epoch, cached_gamma, active_validators, commit_msg) = {
                    let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    if guard.is_safety_or_kernel_frozen() {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "chain halted under Emergency Safety Freeze; /pop/commit suspended",
                        );
                    }
                    let vals = guard.active_committee_validator_ids();
                    if !vals.contains(&validator_id) {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "M-18: validator_id is not in active committee",
                        );
                    }
                    let Some(vault) = guard.tokenomics.vault(validator_id) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "unknown validator_id",
                        );
                    };
                    // H-14: Require full consensus eligibility (reject Jailed, Offline, Probation, Ejected).
                    if !vault.is_eligible_for_consensus() {
                        return HttpResponse::err_json(
                            403,
                            "Forbidden",
                            "H-14: validator is not eligible for consensus (jailed, offline, probation, or ejected)",
                        );
                    }
                    let ep = guard.tokenomics.current_epoch();
                    // C-06: Remove `commit_epoch_claimed != 0` exemption; epoch MUST match active epoch!
                    if commit_epoch_claimed != ep {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "commit epoch does not match active tokenomics epoch",
                        );
                    }
                    // C-02: Prevent replaying or overwriting an already-pending PoP commitment session
                    // for the same `(validator_id, epoch)`.
                    if let Some((pending_ep, _, _, _, _, _, _)) =
                        guard.pending_pop_commits.get(&validator_id)
                        && *pending_ep == ep
                    {
                        return HttpResponse::err_json(
                            409,
                            "Conflict",
                            "pending PoP commitment already exists for validator in active epoch",
                        );
                    }
                    let commit_msg = pop_http_commit_sign_bytes(
                        validator_id,
                        ep,
                        pad_pages_mined,
                        beaver_triples_mined,
                        &page_digests,
                        &batch_commitment,
                        &beaver_triple_digests,
                        &beaver_commitment,
                    );
                    if guard.used_pop_commit_digests.contains(&commit_msg) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "replayed /pop/commit signature rejected",
                        );
                    }
                    let sig_ok = parse_json_str(&req.body, "validator_sig_hex")
                        .and_then(|s| decode_hex_bytes(&s))
                        .is_some_and(|sig_bytes| {
                            let sig = ValidatorVoteSig {
                                validator_id,
                                ots_sig_bytes: sig_bytes,
                                uss_tag: None,
                            };
                            guard
                                .validator_auth_registry
                                .verify_validator_vote(validator_id, &commit_msg, &sig)
                        });
                    if !sig_ok {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "missing or invalid validator signature ('validator_sig_hex') on /pop/commit",
                        );
                    }
                    let cached = guard
                        .current_epoch_beacon
                        .and_then(|(b_ep, g)| if b_ep == ep { Some(g) } else { None });
                    (ep, cached, vals, commit_msg)
                };

                let computed_gamma = match cached_gamma {
                    Some(g) => g,
                    None => match run_testnet_beacon_round(epoch) {
                        Ok(g) => g,
                        Err(e) => {
                            return HttpResponse::err_json(
                                500,
                                "Internal Server Error",
                                &format!("threshold entropy beacon round failed: {e}"),
                            );
                        }
                    },
                };

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "chain halted under Emergency Safety Freeze; /pop/commit suspended",
                    );
                }
                let current_epoch = guard.tokenomics.current_epoch();
                if current_epoch != epoch {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "epoch advanced during beacon round; retry POST /pop/commit",
                    );
                }
                if let Some((pending_ep, _, _, _, _, _, _)) =
                    guard.pending_pop_commits.get(&validator_id)
                    && *pending_ep == epoch
                {
                    return HttpResponse::err_json(
                        409,
                        "Conflict",
                        "pending PoP commitment already exists for validator in active epoch",
                    );
                }
                if guard.used_pop_commit_digests.contains(&commit_msg) {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "replayed /pop/commit signature rejected",
                    );
                }
                let beacon_gamma = match guard.current_epoch_beacon {
                    Some((b_ep, g)) if b_ep == epoch => g,
                    _ => {
                        guard.current_epoch_beacon = Some((epoch, computed_gamma));
                        computed_gamma
                    }
                };

                let schedule = match BeaconPairingSchedule::derive(
                    epoch,
                    &active_validators,
                    beacon_gamma,
                ) {
                    Ok(s) => s,
                    Err(e) => {
                        return HttpResponse::err_json(
                            500,
                            "Internal Server Error",
                            &format!("beacon pairing derivation failed: {e}"),
                        );
                    }
                };
                let Some(expected_counterparty) = schedule.expected_counterparty(validator_id)
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "validator_id not present in beacon pairing schedule",
                    );
                };

                // L-05 & H-13: In hardened mode, require an UNUSED one-time pairwise
                // `PeerReceiptKey` from the queue for `(validator_id, expected_counterparty)`
                // BEFORE burning `commit_msg`. Never reuse Carter-Wegman (r, s) across epochs!
                if guard.hardened_mode {
                    let has_unused = guard
                        .registered_peer_receipt_keys
                        .get(&(validator_id, expected_counterparty))
                        .is_some_and(|q| !q.is_empty());
                    if !has_unused {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            &format!(
                                "H-13: no unused one-time PeerReceiptKey available for pair ({validator_id}, {expected_counterparty}) in hardened mode"
                            ),
                        );
                    }
                }

                let rollback_cp = guard.capture_rollback_checkpoint();
                guard.used_pop_commit_digests.insert(commit_msg);
                // MED-01, HIGH-09 & H-15: Durably persist used_pop_commit_digests & beacon
                // BEFORE returning, rolling back on persistence failure!
                if let Err(e) = guard.try_persist_snapshot() {
                    if let Some(cp) = rollback_cp {
                        guard.restore_rollback_checkpoint(cp);
                    }
                    return HttpResponse::err_json(500, "Internal Server Error", &e);
                }

                // H-13: Consume (pop & burn) the single-use key AFTER durable persistence succeeds!
                let peer_key = if guard.hardened_mode {
                    guard
                        .registered_peer_receipt_keys
                        .get_mut(&(validator_id, expected_counterparty))
                        .and_then(|q| q.pop_front())
                        .expect("verified non-empty above under mutex")
                } else {
                    guard
                        .registered_peer_receipt_keys
                        .get_mut(&(validator_id, expected_counterparty))
                        .and_then(|q| q.pop_front())
                        .unwrap_or_else(PeerReceiptKey::generate)
                };

                let commitment = PopCommitment {
                    validator_id,
                    epoch: commit_epoch_claimed,
                    pad_pages_mined,
                    beaver_triples_mined,
                    page_digests,
                    batch_commitment,
                    beaver_triple_digests,
                    beaver_commitment,
                };

                // C-14: Generate fresh post-commit `challenge_beacon_gamma != beacon_gamma` STRICTLY
                // AFTER the signed `PopCommitment` is authenticated and locked, and bind `PopChallenge`
                // deterministically to BOTH `challenge_beacon_gamma` AND `commitment`!
                let challenge_beacon_gamma = loop {
                    let g = crate::field::random_nonzero_field_elem();
                    if g != beacon_gamma {
                        break g;
                    }
                };
                let challenge = match PopAuditor::issue_beacon_challenge_for_commitment(
                    &commitment,
                    challenge_beacon_gamma,
                ) {
                    Ok(c) => c,
                    Err(e) => {
                        return HttpResponse::err_json(
                            500,
                            "Internal Server Error",
                            &format!("failed to issue commitment-bound PoP challenge: {e}"),
                        );
                    }
                };
                let challenge_r = challenge.challenge_r;
                let sample_mask_s = challenge.sample_mask_s;
                let batch_mask_s = challenge.batch_mask_s;
                let slots_mask_s = challenge.slots_mask_s;
                let beaver_slot_index = challenge.beaver_slot_index;
                let mut slots_json = String::from("[");
                for (i, &idx) in challenge.pad_slot_indices.iter().enumerate() {
                    if i > 0 {
                        slots_json.push(',');
                    }
                    slots_json.push_str(&(idx as u64).to_string());
                }
                slots_json.push(']');

                let current_diff = guard.difficulty_controller.current_difficulty();
                guard.pending_pop_commits.insert(
                    validator_id,
                    (
                        epoch,
                        beacon_gamma,
                        challenge_beacon_gamma,
                        expected_counterparty,
                        commitment,
                        challenge,
                        peer_key,
                    ),
                );

                // C-12: NEVER leak counterparty `peer_key_r`/`peer_key_s` in /pop/commit (not even in dev mode!).
                HttpResponse::ok_json(format!(
                    "{{\"status\":\"committed\",\"validator_id\":{},\"epoch\":{},\"beacon_gamma\":\"0x{:032x}\",\"expected_counterparty\":{},\"challenge_r\":\"0x{:032x}\",\"sample_mask_s\":\"0x{:032x}\",\"batch_mask_s\":\"0x{:032x}\",\"slots_mask_s\":\"0x{:032x}\",\"pad_slot_indices\":{},\"beaver_slot_index\":{},\"network_difficulty\":{},\"peer_key_redacted\":true}}",
                    validator_id,
                    epoch,
                    beacon_gamma,
                    expected_counterparty,
                    challenge_r,
                    sample_mask_s,
                    batch_mask_s,
                    slots_mask_s,
                    slots_json,
                    beaver_slot_index as u64,
                    current_diff,
                ))
            }

            ("POST", "/pop/cosign") => {
                // C-12 & L-05: Local devnet in-process counterparty receipt co-signing endpoint
                // (disabled in hardened mode and suspended under Emergency Safety Freeze!).
                {
                    let g = state.lock().unwrap_or_else(|e| e.into_inner());
                    if g.hardened_mode {
                        return HttpResponse::err_json(
                            403,
                            "Forbidden",
                            "devnet /pop/cosign is disabled in hardened mode; obtain receipt directly from peer counterparty",
                        );
                    }
                    if g.is_safety_or_kernel_frozen() {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "L-05: chain halted under Emergency Safety Freeze; /pop/cosign suspended",
                        );
                    }
                }
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(validator_id) = parse_json_u64(&req.body, "validator_id") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'validator_id'",
                    );
                };
                let Some(epoch) = parse_json_u64(&req.body, "epoch") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'epoch'",
                    );
                };
                let Some(page_hexes) =
                    parse_json_str_array(&req.body, "pad_pages_hex", MAX_REMOTE_POP_PAD_PAGES)
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid array field 'pad_pages_hex'",
                    );
                };
                let Some(qber_bits) = parse_json_u64(&req.body, "qber_bits") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing 'qber_bits'");
                };
                let Some(sifted_bits_u64) = parse_json_u64(&req.body, "sifted_bits") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing 'sifted_bits'");
                };
                let Some(decoy_ratio_bits) = parse_json_u64(&req.body, "decoy_ratio_bits") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing 'decoy_ratio_bits'");
                };
                let Some(y1_bits) = parse_json_u64(&req.body, "y1_bits") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing 'y1_bits'");
                };
                let mut delivered_pages = Vec::with_capacity(page_hexes.len());
                for ph in &page_hexes {
                    let Some(bytes) = decode_hex_bytes(ph) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid hex entry in 'pad_pages_hex'",
                        );
                    };
                    delivered_pages.push(bytes);
                }

                let Some(beaver_hexes) = parse_json_str_array(
                    &req.body,
                    "beaver_triples_hex",
                    MAX_REMOTE_POP_BEAVER_TRIPLES,
                ) else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "M-6: missing or invalid array field 'beaver_triples_hex' (required for full Beaver triple verification)",
                    );
                };
                let mut delivered_triples = Vec::with_capacity(beaver_hexes.len());
                for bh in &beaver_hexes {
                    let Some(bytes) = decode_hex_bytes(bh) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid hex entry in 'beaver_triples_hex'",
                        );
                    };
                    if bytes.len() != 48 {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "each 'beaver_triples_hex' entry must be 48 bytes (a || b || c LE)",
                        );
                    }
                    let a = u128::from_le_bytes(bytes[0..16].try_into().unwrap());
                    let b = u128::from_le_bytes(bytes[16..32].try_into().unwrap());
                    let c = u128::from_le_bytes(bytes[32..48].try_into().unwrap());
                    delivered_triples.push(BeaverTriple { a, b, c });
                }

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.hardened_mode {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "devnet /pop/cosign is disabled in hardened mode; obtain receipt directly from peer counterparty",
                    );
                }
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "L-05: chain halted under Emergency Safety Freeze; /pop/cosign suspended",
                    );
                }
                // H-13: Enforce strict at-most-once /pop/cosign per (validator_id, epoch) so a
                // caller can NEVER query the one-time Carter-Wegman key twice to recover (r, s)!
                if guard.cosigned_pop_sessions.contains(&(validator_id, epoch)) {
                    return HttpResponse::err_json(
                        409,
                        "Conflict",
                        "H-13: /pop/cosign already consumed for (validator_id, epoch); one-time PeerReceiptKey cannot be reused",
                    );
                }
                let Some((
                    session_epoch,
                    _gamma,
                    _challenge_gamma,
                    expected_counterparty,
                    commitment,
                    _challenge,
                    peer_key,
                )) = guard.pending_pop_commits.get(&validator_id)
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "no pending PoP commitment session for validator_id",
                    );
                };
                let session_epoch = *session_epoch;
                let expected_counterparty = *expected_counterparty;
                if session_epoch != epoch {
                    return HttpResponse::err_json(400, "Bad Request", "epoch mismatch");
                }
                if delivered_pages.len() != commitment.pad_pages_mined {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "delivered pad_pages_hex count does not match committed pad_pages_mined",
                    );
                }
                if delivered_triples.len() != commitment.beaver_triples_mined {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "delivered beaver_triples_hex count does not match committed beaver_triples_mined",
                    );
                }
                // Counterparty verifies every delivered page AND every delivered Beaver triple
                // matches the SHA3-256 pre-committed digests!
                for (i, page) in delivered_pages.iter().enumerate() {
                    let d = sha3_page_digest(page);
                    if !ct_eq_32(&d, &commitment.page_digests[i]) {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "delivered pad page does not match pre-committed SHA3-256 page_digest",
                        );
                    }
                }
                for (i, triple) in delivered_triples.iter().enumerate() {
                    let d = sha3_triple_digest(triple);
                    if !ct_eq_32(&d, &commitment.beaver_triple_digests[i]) {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "delivered Beaver triple does not match pre-committed SHA3-256 beaver_triple_digest",
                        );
                    }
                }
                let signal_yield_bits = parse_json_u64(&req.body, "signal_yield_bits")
                    .unwrap_or_else(|| 0.40_f64.to_bits());
                let decoy_yield_bits = parse_json_u64(&req.body, "decoy_yield_bits")
                    .unwrap_or_else(|| 0.16_f64.to_bits());
                let vacuum_yield_bits = parse_json_u64(&req.body, "vacuum_yield_bits")
                    .unwrap_or_else(|| 0.0_f64.to_bits());
                let observed_qkd = QkdTelemetry {
                    qber: f64::from_bits(qber_bits),
                    sifted_bits: sifted_bits_u64 as usize,
                    signal_yield: f64::from_bits(signal_yield_bits),
                    decoy_yield: f64::from_bits(decoy_yield_bits),
                    vacuum_yield: f64::from_bits(vacuum_yield_bits),
                    decoy_yield_ratio: f64::from_bits(decoy_ratio_bits),
                    single_photon_yield_lower_bound: f64::from_bits(y1_bits),
                };
                // C-02 & M-6: Reject mirror-back of counterparty's own pending commitment digests
                // AND verify every Beaver triple's algebraic relation, uniqueness, caps, and QKD!
                let (own_page_digests, own_triple_digests): (BTreeSet<[u8; 32]>, BTreeSet<[u8; 32]>) =
                    guard
                        .pending_pop_commits
                        .get(&expected_counterparty)
                        .filter(|(cp_ep, _, _, _, _, _, _)| *cp_ep == epoch)
                        .map(|(_, _, _, _, cp_c, _, _)| {
                            (
                                cp_c.page_digests.iter().copied().collect(),
                                cp_c.beaver_triple_digests.iter().copied().collect(),
                            )
                        })
                        .unwrap_or_default();
                let rcpt = match BilateralDeliveryReceipt::issue_from_peer_batch_with_policy_excluding_own(
                    validator_id,
                    expected_counterparty,
                    epoch,
                    &delivered_pages,
                    &delivered_triples,
                    observed_qkd,
                    peer_key,
                    &PopAuditPolicy::default(),
                    Some(&own_page_digests),
                    Some(&own_triple_digests),
                ) {
                    Ok(r) => r,
                    Err(e) => {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!("bilateral cosign audit rejected: {e}"),
                        );
                    }
                };
                let rollback_cp = guard.capture_rollback_checkpoint();
                guard.cosigned_pop_sessions.insert((validator_id, epoch));
                if let Err(e) = guard.try_persist_snapshot() {
                    if let Some(cp) = rollback_cp {
                        guard.restore_rollback_checkpoint(cp);
                    }
                    return HttpResponse::err_json(500, "Internal Server Error", &e);
                }
                HttpResponse::ok_json(format!(
                    "{{\"status\":\"cosigned\",\"validator_id\":{},\"counterparty_id\":{},\"epoch\":{},\"pages_commitment_root\":\"{}\",\"beaver_commitment_root\":\"{}\",\"counterparty_mac\":\"{}\"}}",
                    validator_id,
                    rcpt.counterparty_id,
                    epoch,
                    hex_encode(&rcpt.pages_commitment_root),
                    hex_encode(&rcpt.beaver_commitment_root),
                    hex_encode(&rcpt.counterparty_mac),
                ))
            }

            ("POST", "/pop/submit") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(validator_id) = parse_json_u64(&req.body, "validator_id") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'validator_id'",
                    );
                };
                let Some(epoch) = parse_json_u64(&req.body, "epoch") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'epoch'",
                    );
                };
                let Some(audited_pad_index_u64) = parse_json_u64(&req.body, "audited_pad_index")
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'audited_pad_index'",
                    );
                };
                let Some(audited_triple_index_u64) =
                    parse_json_u64(&req.body, "audited_triple_index")
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'audited_triple_index'",
                    );
                };
                let Some(sample_hexes) = parse_json_str_array(
                    &req.body,
                    "audited_pad_samples",
                    MAX_REMOTE_POP_PAD_PAGES,
                ) else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid array field 'audited_pad_samples'",
                    );
                };
                let mut raw_samples = Vec::with_capacity(sample_hexes.len());
                for sh in &sample_hexes {
                    let Some(bytes) = parse_hex_bytes(sh) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid hex entry in 'audited_pad_samples'",
                        );
                    };
                    raw_samples.push(bytes);
                }
                let Some(sacrificed_a) =
                    parse_json_str(&req.body, "sacrificed_a").and_then(|s| parse_hex_u128(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid hex field 'sacrificed_a'",
                    );
                };
                let Some(sacrificed_b) =
                    parse_json_str(&req.body, "sacrificed_b").and_then(|s| parse_hex_u128(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid hex field 'sacrificed_b'",
                    );
                };
                let Some(sacrificed_c) =
                    parse_json_str(&req.body, "sacrificed_c").and_then(|s| parse_hex_u128(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid hex field 'sacrificed_c'",
                    );
                };
                let Some(digest_strs) =
                    parse_json_str_array(&req.body, "page_digests", MAX_REMOTE_POP_PAD_PAGES)
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid array field 'page_digests'",
                    );
                };
                let mut page_digests = Vec::with_capacity(digest_strs.len());
                for ds in &digest_strs {
                    let Some(d) = parse_hex_u128(ds) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid hex entry in 'page_digests'",
                        );
                    };
                    page_digests.push(d);
                }
                let Some(batch_commitment) = parse_json_str(&req.body, "batch_commitment")
                    .and_then(|s| parse_hex_16(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid 32-char hex 'batch_commitment'",
                    );
                };
                let Some(sample_commitment_tag) =
                    parse_json_str(&req.body, "sample_commitment_tag")
                        .and_then(|s| parse_hex_16(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid 32-char hex 'sample_commitment_tag'",
                    );
                };
                let Some(challenged_slots_tag) = parse_json_str(&req.body, "challenged_slots_tag")
                    .and_then(|s| parse_hex_16(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid 32-char hex 'challenged_slots_tag'",
                    );
                };
                let Some(qber_bits) = parse_json_u64(&req.body, "qber_bits") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'qber_bits'",
                    );
                };
                let Some(sifted_bits_u64) = parse_json_u64(&req.body, "sifted_bits") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'sifted_bits'",
                    );
                };
                let Some(decoy_ratio_bits) = parse_json_u64(&req.body, "decoy_ratio_bits") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'decoy_ratio_bits'",
                    );
                };
                let Some(y1_bits) = parse_json_u64(&req.body, "y1_bits") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'y1_bits'",
                    );
                };
                let Some(counterparty_id) = parse_json_u64(&req.body, "counterparty_id") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'counterparty_id'",
                    );
                };
                let Some(pages_commitment_root) =
                    parse_json_str(&req.body, "pages_commitment_root")
                        .and_then(|s| parse_hex_32(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid 64-char hex field 'pages_commitment_root'",
                    );
                };
                let Some(beaver_commitment_root) =
                    parse_json_str(&req.body, "beaver_commitment_root")
                        .and_then(|s| parse_hex_32(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid 64-char hex field 'beaver_commitment_root'",
                    );
                };
                let Some(counterparty_mac) = parse_json_str(&req.body, "counterparty_mac")
                    .and_then(|s| parse_hex_16(&s))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid 32-char hex 'counterparty_mac'",
                    );
                };
                let blocks_finalized = parse_json_u64(&req.body, "blocks_finalized").unwrap_or(1);
                let pss_refreshes_completed =
                    parse_json_u64(&req.body, "pss_refreshes_completed").unwrap_or(1);
                let raw_payout_str = parse_json_str(&req.body, "payout_address")
                    .map(|s| s.trim().to_string())
                    .unwrap_or_default();
                let diff_nonce_opt = parse_json_u64(&req.body, "difficulty_nonce");
                let raw_provenance_opt = parse_json_str(&req.body, "provenance");
                let provenance = match raw_provenance_opt.as_deref() {
                    Some(p) => match parse_pop_provenance_str(p) {
                        Ok(tier) => Some(tier),
                        Err(e) => return HttpResponse::err_json(400, "Bad Request", e),
                    },
                    None => None,
                };
                let counterparty_sig_hex_opt = parse_json_str(&req.body, "counterparty_sig_hex");
                // H-15: Parse QKD yield fields BEFORE computing `submit_msg` so `validator_sig_hex`
                // cryptographically binds both QKD yields and transport provenance!
                let signal_yield_bits = parse_json_u64(&req.body, "signal_yield_bits")
                    .unwrap_or_else(|| 0.40_f64.to_bits());
                let decoy_yield_bits = parse_json_u64(&req.body, "decoy_yield_bits")
                    .unwrap_or_else(|| 0.16_f64.to_bits());
                let vacuum_yield_bits = parse_json_u64(&req.body, "vacuum_yield_bits")
                    .unwrap_or_else(|| 0.0_f64.to_bits());

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                // M-20 & HIGH-09: Block PoP settlement while FinalityGuard OR DurableKernel is frozen!
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "chain halted under Emergency Safety Freeze; /pop/submit suspended",
                    );
                }
                let Some((committed_pages, committed_triples)) = guard
                    .pending_pop_commits
                    .get(&validator_id)
                    .map(|(_, _, _, _, c, _, _)| (c.pad_pages_mined, c.beaver_triples_mined))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "no pending PoP commitment session for validator_id; call POST /pop/commit first",
                    );
                };
                let pad_pages_mined = parse_json_u64(&req.body, "pad_pages_mined")
                    .map(|v| v as usize)
                    .unwrap_or(committed_pages);
                let beaver_triples_mined = parse_json_u64(&req.body, "beaver_triples_mined")
                    .map(|v| v as usize)
                    .unwrap_or(committed_triples);

                // M-16: Capture rollback checkpoint STRICTLY BEFORE mutating
                // `used_pop_submit_digests` or removing `pending_pop_commits`!
                let rollback_cp = guard.capture_rollback_checkpoint();

                // C-02, H-29, C-13 & H-15: ALWAYS cryptographically authenticate /pop/submit
                // against `validator_auth_registry`, binding QKD yields + provenance tag!
                let submit_msg = pop_http_submit_sign_bytes(
                    validator_id,
                    epoch,
                    pad_pages_mined,
                    beaver_triples_mined,
                    audited_pad_index_u64,
                    audited_triple_index_u64,
                    &raw_samples,
                    sacrificed_a,
                    sacrificed_b,
                    sacrificed_c,
                    &page_digests,
                    &batch_commitment,
                    &sample_commitment_tag,
                    &challenged_slots_tag,
                    qber_bits,
                    sifted_bits_u64,
                    signal_yield_bits,
                    decoy_yield_bits,
                    vacuum_yield_bits,
                    decoy_ratio_bits,
                    y1_bits,
                    counterparty_id,
                    &pages_commitment_root,
                    &beaver_commitment_root,
                    &counterparty_mac,
                    blocks_finalized,
                    pss_refreshes_completed,
                    &raw_payout_str,
                    diff_nonce_opt,
                    provenance.map(pop_provenance_wire_tag),
                );
                if guard.used_pop_submit_digests.contains(&submit_msg) {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "replayed /pop/submit signature rejected without slashing",
                    );
                }
                let sig_ok = parse_json_str(&req.body, "validator_sig_hex")
                    .and_then(|s| decode_hex_bytes(&s))
                    .is_some_and(|sig_bytes| {
                        let sig = ValidatorVoteSig {
                            validator_id,
                            ots_sig_bytes: sig_bytes,
                            uss_tag: None,
                        };
                        guard
                            .validator_auth_registry
                            .verify_validator_vote(validator_id, &submit_msg, &sig)
                    });
                if !sig_ok {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing or invalid validator signature ('validator_sig_hex') on /pop/submit (rejected without slashing)",
                    );
                }

                // H-23: Verify counterparty_sig_hex and transport provenance BEFORE any slashable
                // check! In hardened mode BOTH `counterparty_sig_hex` and non-simulated
                // `provenance` are strictly mandatory; in devnet mode if `counterparty_sig_hex`
                // is supplied it is verified against `validator_auth_registry`.
                let effective_provenance = provenance.unwrap_or(PopTransportProvenance::SimulatedDevnet);
                if guard.hardened_mode {
                    if provenance.is_none() {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "H-23: hardened /pop/submit requires explicit non-simulated 'provenance' tier",
                        );
                    }
                    if let Err(e) = effective_provenance.verify_mainnet_provenance(false) {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!("H-23: invalid transport provenance: {e}"),
                        );
                    }
                }

                let qkd_telemetry = QkdTelemetry {
                    qber: f64::from_bits(qber_bits),
                    sifted_bits: sifted_bits_u64 as usize,
                    signal_yield: f64::from_bits(signal_yield_bits),
                    decoy_yield: f64::from_bits(decoy_yield_bits),
                    vacuum_yield: f64::from_bits(vacuum_yield_bits),
                    decoy_yield_ratio: f64::from_bits(decoy_ratio_bits),
                    single_photon_yield_lower_bound: f64::from_bits(y1_bits),
                };

                let peer_receipt = BilateralDeliveryReceipt {
                    provider_id: validator_id,
                    counterparty_id,
                    epoch,
                    pad_pages_delivered: committed_pages,
                    beaver_triples_delivered: committed_triples,
                    pages_commitment_root,
                    beaver_commitment_root,
                    observed_qkd: qkd_telemetry,
                    counterparty_mac,
                };

                let counterparty_sig_verified = if let Some(ref cp_sig_hex) = counterparty_sig_hex_opt {
                    let ok = decode_hex_bytes(cp_sig_hex).is_some_and(|sig_bytes| {
                        let sig = ValidatorVoteSig {
                            validator_id: counterparty_id,
                            ots_sig_bytes: sig_bytes,
                            uss_tag: None,
                        };
                        let rcpt_msg = pop_http_receipt_sign_bytes(&peer_receipt, effective_provenance);
                        guard
                            .validator_auth_registry
                            .verify_validator_vote(counterparty_id, &rcpt_msg, &sig)
                    });
                    if !ok {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "H-23: invalid counterparty signature ('counterparty_sig_hex') on /pop/submit (rejected without slashing)",
                        );
                    }
                    true
                } else if guard.hardened_mode {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "H-23: hardened /pop/submit requires counterparty signature ('counterparty_sig_hex') over receipt + provenance",
                    );
                } else {
                    false
                };

                guard.used_pop_submit_digests.insert(submit_msg);
                let Some((
                    session_epoch,
                    beacon_gamma,
                    challenge_beacon_gamma,
                    expected_counterparty,
                    commitment,
                    challenge,
                    peer_key,
                )) = guard.pending_pop_commits.remove(&validator_id)
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "no pending PoP commitment session for validator_id; call POST /pop/commit first",
                    );
                };

                let current_epoch = guard.tokenomics.current_epoch();
                if session_epoch != current_epoch {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "stale PoP commitment session from an already-settled epoch",
                    );
                }

                // H-14 & M-18: Re-verify active committee membership and consensus eligibility
                // right before evaluating or recording PoP submission (a validator may have been
                // jailed/ejected after /pop/commit!).
                let active_validators = guard.active_committee_validator_ids();
                if !active_validators.contains(&validator_id) {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "M-18: validator_id is not in active committee",
                    );
                }
                if !guard
                    .tokenomics
                    .vault(validator_id)
                    .is_some_and(|v| v.is_eligible_for_consensus())
                {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "H-14: validator is not eligible for consensus; /pop/submit rejected",
                    );
                }

                let schedule = match BeaconPairingSchedule::derive(
                    session_epoch,
                    &active_validators,
                    beacon_gamma,
                ) {
                    Ok(s) => s,
                    Err(e) => {
                        return HttpResponse::err_json(
                            500,
                            "Internal Server Error",
                            &format!("beacon pairing derivation failed: {e}"),
                        );
                    }
                };

                let resolved_slots = challenge.resolve_pad_indices(commitment.pad_pages_mined);
                let mut audited_pad_samples = Vec::with_capacity(raw_samples.len());
                for (i, sample) in raw_samples.into_iter().enumerate() {
                    let slot_idx = resolved_slots.get(i).copied().unwrap_or(i);
                    audited_pad_samples.push((slot_idx, sample));
                }
                let audit_pad_sample = audited_pad_samples
                    .first()
                    .map(|(_, s)| s.clone())
                    .unwrap_or_default();

                let proof = PopProof {
                    validator_id,
                    epoch,
                    pad_pages_mined,
                    beaver_triples_mined,
                    audited_pad_index: audited_pad_index_u64 as usize,
                    audited_triple_index: audited_triple_index_u64 as usize,
                    audit_pad_sample,
                    audited_pad_samples,
                    sacrificed_triple: BeaverTriple {
                        a: sacrificed_a,
                        b: sacrificed_b,
                        c: sacrificed_c,
                    },
                    page_digests,
                    batch_commitment,
                    sample_commitment_tag,
                    challenged_slots_tag,
                    qkd_telemetry,
                    blocks_finalized,
                    pss_refreshes_completed,
                };

                // C-12: Validate optional Bech32m payout address AND UNCONDITIONALLY verify LWMA-1
                // difficulty_nonce on EVERY /pop/submit before settling epoch or updating difficulty
                // (even when payout_address is omitted!).
                let payout_opt: Option<(String, VernamAddress)> = if raw_payout_str.is_empty() {
                    None
                } else {
                    let Ok((_net, addr)) = VernamAddress::from_bech32m(&raw_payout_str) else {
                        guard.used_pop_submit_digests.remove(&submit_msg);
                        guard.pending_pop_commits.insert(
                            validator_id,
                            (
                                session_epoch,
                                beacon_gamma,
                                challenge_beacon_gamma,
                                expected_counterparty,
                                commitment,
                                challenge,
                                peer_key,
                            ),
                        );
                        return HttpResponse::json(
                            400,
                            "Bad Request",
                            "{\"error\":\"invalid Bech32m 'payout_address' (expected vrnm1... or tvrnm1...)\",\"payout_vern\":0}"
                                .to_string(),
                        );
                    };
                    Some((raw_payout_str.clone(), addr))
                };

                let required_diff = guard.difficulty_controller.current_difficulty();
                let Some(diff_nonce) = diff_nonce_opt else {
                    guard.used_pop_submit_digests.remove(&submit_msg);
                    guard.pending_pop_commits.insert(
                        validator_id,
                        (
                            session_epoch,
                            beacon_gamma,
                            challenge_beacon_gamma,
                            expected_counterparty,
                            commitment,
                            challenge,
                            peer_key,
                        ),
                    );
                    return HttpResponse::json(
                        400,
                        "Bad Request",
                        format!(
                            "{{\"error\":\"missing integer 'difficulty_nonce' required at network_difficulty {}\",\"network_difficulty\":{},\"payout_vern\":0}}",
                            required_diff, required_diff
                        ),
                    );
                };
                if !verify_pop_difficulty(
                    challenge.challenge_r,
                    &commitment.batch_commitment,
                    &raw_payout_str,
                    diff_nonce,
                    required_diff,
                ) {
                    guard.used_pop_submit_digests.remove(&submit_msg);
                    guard.pending_pop_commits.insert(
                        validator_id,
                        (
                            session_epoch,
                            beacon_gamma,
                            challenge_beacon_gamma,
                            expected_counterparty,
                            commitment,
                            challenge,
                            peer_key,
                        ),
                    );
                    return HttpResponse::json(
                        400,
                        "Bad Request",
                        format!(
                            "{{\"error\":\"difficulty_nonce does not satisfy network_difficulty {}\",\"network_difficulty\":{},\"payout_vern\":0}}",
                            required_diff, required_diff
                        ),
                    );
                }

                // H-23: CRIT-06 counterparty MAC sabotage attribution! Because `/pop/commit`
                // redacts `peer_key`, an honest provider cannot verify `counterparty_mac`. If ALL
                // provider-verifiable fields match while `!peer_receipt.verify_mac(&peer_key)`:
                // - When `counterparty_sig_verified` is true -> return `CounterpartyReceiptMacFraud`
                //   slashing the malicious `counterparty_id` 50% (NOT the honest provider!).
                // - When `counterparty_sig_verified` is false (devnet unsigned receipt) -> NEVER
                //   slash the honest provider; reject non-slashably with 400!
                let provider_verifiable_ok = peer_receipt.provider_id == validator_id
                    && peer_receipt.epoch == session_epoch
                    && peer_receipt.pad_pages_delivered == commitment.pad_pages_mined
                    && peer_receipt.beaver_triples_delivered == commitment.beaver_triples_mined
                    && schedule.verify_assignment(validator_id, counterparty_id).is_ok()
                    && ct_eq_32(
                        &compute_pages_sha3_root(
                            commitment.validator_id,
                            session_epoch,
                            &commitment.page_digests,
                        ),
                        &peer_receipt.pages_commitment_root,
                    )
                    && ct_eq_32(
                        &compute_beaver_sha3_root(
                            commitment.validator_id,
                            session_epoch,
                            &commitment.beaver_triple_digests,
                        ),
                        &peer_receipt.beaver_commitment_root,
                    );
                let verify_res: Result<PopVerificationReceipt, PopError> =
                    if provider_verifiable_ok && !peer_receipt.verify_mac(&peer_key) {
                        if counterparty_sig_verified {
                            Err(PopError::CounterpartyReceiptMacFraud {
                                provider_id: validator_id,
                                counterparty_id,
                            })
                        } else {
                            Err(PopError::UnauthenticatedSubmission(format!(
                                "H-23: counterparty_mac invalid on provider-consistent receipt from counterparty V{counterparty_id}; supply counterparty_sig_hex to prove counterparty MAC sabotage without framing honest provider V{validator_id}"
                            )))
                        }
                    } else {
                        // H-22: Verify read-only against committed `pop_replay_registry` history so
                        // prior-epoch replays are caught immediately while intra-epoch staging
                        // NEVER mutates `pop_replay_registry` in greedy arrival order!
                        PopAuditor::verify_beacon_bilateral_proof_read_only(
                            &commitment,
                            &challenge,
                            &proof,
                            Some(&peer_receipt),
                            Some(&peer_key),
                            &schedule,
                            challenge_beacon_gamma,
                            &guard.pop_replay_registry,
                        )
                    };

                match verify_res {
                    Ok(mut receipt) => {
                        // H-23 & H-15: Scale pad/Beaver credit by transport provenance weight_bps
                        // when explicit provenance was supplied (and reject zero-weight provenance).
                        if let Some(prov) = provenance {
                            let w_bps = prov.weight_bps();
                            receipt.contribution.pad_pages_supplied = receipt
                                .contribution
                                .pad_pages_supplied
                                .saturating_mul(w_bps as u64)
                                / 10_000;
                            receipt.contribution.beaver_triples_contributed = receipt
                                .contribution
                                .beaver_triples_contributed
                                .saturating_mul(w_bps as u64)
                                / 10_000;
                            if w_bps == 0
                                || receipt.contribution.pad_pages_supplied == 0
                                || receipt.contribution.beaver_triples_contributed == 0
                            {
                                // MED-2: Atomically roll back `used_pop_submit_digests` and
                                // `pending_pop_commits` on error so RAM and disk never diverge!
                                if let Some(cp) = rollback_cp {
                                    guard.restore_rollback_checkpoint(cp);
                                } else {
                                    guard.used_pop_submit_digests.remove(&submit_msg);
                                    guard.pending_pop_commits.insert(
                                        validator_id,
                                        (
                                            session_epoch,
                                            beacon_gamma,
                                            challenge_beacon_gamma,
                                            expected_counterparty,
                                            commitment,
                                            challenge,
                                            peer_key,
                                        ),
                                    );
                                }
                                return HttpResponse::err_json(
                                    400,
                                    "Bad Request",
                                    "H-23: provenance-weighted usable pad or Beaver contribution is zero",
                                );
                            }
                        }
                        // H-41: Populate liveness strictly from server-verified epoch state.
                        receipt.contribution.blocks_finalized = guard.express_txs.max(1);
                        receipt.contribution.pss_refreshes_completed = 1;
                        guard.last_qber = receipt.qkd_telemetry.qber;

                        // H-22: Stage verified submission WITHOUT mutating `pop_replay_registry`
                        // or `tokenomics` yet so intra-epoch collisions are resolved in batch via
                        // directed Sattolo edge attribution (preventing f=1 arrival-order hijacking)!
                        let staged = StagedHttpPopSubmission {
                            validator_id: receipt.validator_id,
                            epoch: session_epoch,
                            commitment,
                            proof,
                            peer_receipt,
                            verified_receipt: receipt.clone(),
                        };
                        guard
                            .staged_epoch_pop_submissions
                            .insert(receipt.validator_id, staged);
                        guard
                            .epoch_pop_verified_validators
                            .insert(receipt.validator_id);
                        if let Some((payout_str, payout_addr)) = payout_opt {
                            guard
                                .epoch_pop_payout_targets
                                .insert(receipt.validator_id, (payout_str, payout_addr));
                        }

                        // H-14, H-16 & M-18: Compute BFT validator quorum over active eligible validators.
                        let eligible_set: BTreeSet<u64> = active_validators
                            .iter()
                            .copied()
                            .filter(|&vid| {
                                guard
                                    .tokenomics
                                    .vault(vid)
                                    .is_some_and(|vlt| vlt.is_eligible_for_consensus())
                            })
                            .collect();
                        let eligible_validators = eligible_set.len();
                        let required_quorum = if eligible_validators >= 4 {
                            (2 * eligible_validators) / 3 + 1
                        } else {
                            eligible_validators.max(1)
                        };
                        let verified_count = guard
                            .epoch_pop_verified_validators
                            .iter()
                            .filter(|vid| eligible_set.contains(vid))
                            .count();

                        if verified_count < required_quorum {
                            let tracked_pads = guard.pop_replay_registry.tracked_pad_fingerprints();
                            guard.push_event(format!(
                                "POP SUBMIT STAGED: V{} (counterparty V{}) epoch #{} ({}/{}) awaiting quorum | QBER={:.4}%",
                                receipt.validator_id,
                                counterparty_id,
                                session_epoch,
                                verified_count,
                                required_quorum,
                                receipt.qkd_telemetry.qber * 100.0,
                            ));
                            if let Err(e) = guard.try_persist_snapshot() {
                                if let Some(cp) = rollback_cp {
                                    guard.restore_rollback_checkpoint(cp);
                                }
                                return HttpResponse::err_json(500, "Internal Server Error", &e);
                            }
                            return HttpResponse::ok_json(format!(
                                "{{\"status\":\"pop_recorded_awaiting_quorum\",\"quorum_reached\":false,\"verified_validators\":{},\"required_quorum\":{},\"validator_id\":{},\"counterparty_id\":{},\"epoch\":{},\"pss_epoch\":{},\"beacon_gamma\":\"0x{:032x}\",\"usable_pad_pages\":{},\"usable_beaver_triples\":{},\"monobit_z\":{:.4},\"runs_z\":{:.4},\"qber\":{:.6},\"anti_replay_tracked_pads\":{},\"subsidy_minted_vern\":0,\"payout_address\":null,\"payout_vern\":0,\"network_difficulty\":{},\"total_burned_vern\":{},\"circulating_supply_vern\":{}}}",
                                verified_count,
                                required_quorum,
                                receipt.validator_id,
                                counterparty_id,
                                session_epoch,
                                guard.shielded_ledger.epoch(),
                                beacon_gamma,
                                receipt.usable_pad_pages,
                                receipt.usable_beaver_triples,
                                receipt.entropy_stats.monobit_z_score,
                                receipt.entropy_stats.runs_z_score,
                                receipt.qkd_telemetry.qber,
                                tracked_pads,
                                guard.difficulty_controller.current_difficulty(),
                                guard.tokenomics.total_burned(),
                                guard.tokenomics.circulating_supply(),
                            ));
                        }

                        // H-22: Quorum reached! Run batch directed-Sattolo intra-epoch collision
                        // attribution across ALL staged submissions BEFORE recording anything in
                        // `pop_replay_registry` or `tokenomics`!
                        let mut verified_page_owners: BTreeMap<[u8; 32], BTreeSet<u64>> =
                            BTreeMap::new();
                        let mut verified_beaver_owners: BTreeMap<[u8; 32], BTreeSet<u64>> =
                            BTreeMap::new();
                        let mut opened_page_owners: BTreeMap<[u8; 32], BTreeSet<u64>> =
                            BTreeMap::new();
                        let mut opened_beaver_owners: BTreeMap<[u8; 32], BTreeSet<u64>> =
                            BTreeMap::new();
                        for (&vid, staged_sub) in &guard.staged_epoch_pop_submissions {
                            if staged_sub.epoch != session_epoch {
                                continue;
                            }
                            for &d in &staged_sub.commitment.page_digests {
                                verified_page_owners.entry(d).or_default().insert(vid);
                            }
                            for &d in &staged_sub.commitment.beaver_triple_digests {
                                verified_beaver_owners.entry(d).or_default().insert(vid);
                            }
                            for (slot_idx, _) in &staged_sub.proof.audited_pad_samples {
                                if let Some(&d) = staged_sub.commitment.page_digests.get(*slot_idx)
                                {
                                    opened_page_owners.entry(d).or_default().insert(vid);
                                }
                            }
                            if let Some(&d) = staged_sub
                                .commitment
                                .beaver_triple_digests
                                .get(staged_sub.proof.audited_triple_index)
                            {
                                opened_beaver_owners.entry(d).or_default().insert(vid);
                            }
                        }

                        let mut intra_hijack_faults: BTreeMap<u64, u64> = BTreeMap::new();
                        let mut intra_disputes: BTreeSet<u64> = BTreeSet::new();
                        for (colliders, opened_opt) in verified_page_owners
                            .iter()
                            .map(|(d, c)| (c, opened_page_owners.get(d)))
                            .chain(
                                verified_beaver_owners
                                    .iter()
                                    .map(|(d, c)| (c, opened_beaver_owners.get(d))),
                            )
                        {
                            if colliders.len() < 2 {
                                continue;
                            }
                            let mut directed_edges: Vec<(u64, u64)> = Vec::new();
                            let mut directed_receivers: BTreeSet<u64> = BTreeSet::new();
                            for &a in colliders {
                                if let Some(b) = schedule.expected_counterparty(a)
                                    && colliders.contains(&b)
                                    && schedule.expected_counterparty(b) != Some(a)
                                {
                                    directed_edges.push((a, b));
                                    directed_receivers.insert(b);
                                }
                            }
                            let mut directed_guilty: BTreeSet<u64> = BTreeSet::new();
                            if !directed_edges.is_empty()
                                && directed_receivers.len() < colliders.len()
                            {
                                for (a, b) in directed_edges {
                                    intra_hijack_faults.entry(b).or_insert(a);
                                    directed_guilty.insert(b);
                                }
                            }
                            let remaining: Vec<u64> = colliders
                                .iter()
                                .copied()
                                .filter(|v| !directed_guilty.contains(v))
                                .collect();
                            if remaining.len() >= 2 {
                                let opened_rem: Vec<u64> = opened_opt
                                    .map(|s| {
                                        remaining
                                            .iter()
                                            .copied()
                                            .filter(|v| s.contains(v))
                                            .collect()
                                    })
                                    .unwrap_or_default();
                                if opened_rem.len() >= 2 {
                                    for (idx, &v) in opened_rem.iter().enumerate() {
                                        let other = opened_rem[(idx + 1) % opened_rem.len()];
                                        intra_hijack_faults.entry(v).or_insert(other);
                                    }
                                    for &v in &remaining {
                                        if !opened_rem.contains(&v) {
                                            intra_disputes.insert(v);
                                        }
                                    }
                                } else {
                                    for &v in &remaining {
                                        intra_disputes.insert(v);
                                    }
                                }
                            }
                        }

                        // Slash attributed hijackers 50% and strip hijackers & disputed entries.
                        let mut triggering_slashed: Option<(u64, u64)> = None;
                        for (&hijacker, &victim) in &intra_hijack_faults {
                            guard.staged_epoch_pop_submissions.remove(&hijacker);
                            guard.epoch_pop_verified_validators.remove(&hijacker);
                            guard.epoch_pop_payout_targets.remove(&hijacker);
                            if let Ok(sr) = guard
                                .tokenomics
                                .slash_validator(hijacker, SlashingOffense::InconsistentMpcShare)
                            {
                                guard.push_event(format!(
                                    "POP HIJACK SLASH: V{hijacker} stole V{victim}'s pads in epoch #{session_epoch} | slashed={} vern",
                                    sr.slashed_amount
                                ));
                                if hijacker == validator_id {
                                    triggering_slashed =
                                        Some((sr.slashed_amount, sr.remaining_bond));
                                }
                            }
                        }
                        for &disp_vid in &intra_disputes {
                            guard.staged_epoch_pop_submissions.remove(&disp_vid);
                            guard.epoch_pop_verified_validators.remove(&disp_vid);
                            guard.epoch_pop_payout_targets.remove(&disp_vid);
                        }

                        // Recompute eligible honest quorum AFTER removing slashed hijackers!
                        let remaining_eligible_set: BTreeSet<u64> = active_validators
                            .iter()
                            .copied()
                            .filter(|&vid| {
                                guard
                                    .tokenomics
                                    .vault(vid)
                                    .is_some_and(|vlt| vlt.is_eligible_for_consensus())
                            })
                            .collect();
                        let remaining_required_quorum = if remaining_eligible_set.len() >= 4 {
                            (2 * remaining_eligible_set.len()) / 3 + 1
                        } else {
                            remaining_eligible_set.len().max(1)
                        };
                        let remaining_verified_count = guard
                            .epoch_pop_verified_validators
                            .iter()
                            .filter(|vid| remaining_eligible_set.contains(vid))
                            .count();

                        if remaining_verified_count < remaining_required_quorum {
                            if let Err(e) = guard.try_persist_snapshot() {
                                if let Some(cp) = rollback_cp {
                                    guard.restore_rollback_checkpoint(cp);
                                }
                                return HttpResponse::err_json(500, "Internal Server Error", &e);
                            }
                            if let Some((slashed_amt, rem_bond)) = triggering_slashed {
                                return HttpResponse::json(
                                    400,
                                    "Bad Request",
                                    format!(
                                        "{{\"error\":\"H-22: intra-epoch pad hijacking detected via directed Sattolo attribution\",\"slashed\":true,\"slashed_amount_vern\":{slashed_amt},\"remaining_bond_vern\":{rem_bond},\"payout_vern\":0}}"
                                    ),
                                );
                            }
                            let tracked_pads = guard.pop_replay_registry.tracked_pad_fingerprints();
                            return HttpResponse::ok_json(format!(
                                "{{\"status\":\"pop_recorded_awaiting_quorum\",\"quorum_reached\":false,\"verified_validators\":{},\"required_quorum\":{},\"validator_id\":{},\"counterparty_id\":{},\"epoch\":{},\"pss_epoch\":{},\"beacon_gamma\":\"0x{:032x}\",\"usable_pad_pages\":{},\"usable_beaver_triples\":{},\"monobit_z\":{:.4},\"runs_z\":{:.4},\"qber\":{:.6},\"anti_replay_tracked_pads\":{},\"subsidy_minted_vern\":0,\"payout_address\":null,\"payout_vern\":0,\"network_difficulty\":{},\"total_burned_vern\":{},\"circulating_supply_vern\":{}}}",
                                remaining_verified_count,
                                remaining_required_quorum,
                                receipt.validator_id,
                                counterparty_id,
                                session_epoch,
                                guard.shielded_ledger.epoch(),
                                beacon_gamma,
                                receipt.usable_pad_pages,
                                receipt.usable_beaver_triples,
                                receipt.entropy_stats.monobit_z_score,
                                receipt.entropy_stats.runs_z_score,
                                receipt.qkd_telemetry.qber,
                                tracked_pads,
                                guard.difficulty_controller.current_difficulty(),
                                guard.tokenomics.total_burned(),
                                guard.tokenomics.circulating_supply(),
                            ));
                        }

                        // Batch-commit ALL honest staged submissions into `pop_replay_registry`
                        // and `tokenomics` strictly BEFORE settling the epoch!
                        let staged_batch =
                            std::mem::take(&mut guard.staged_epoch_pop_submissions);
                        for (_, staged_sub) in staged_batch {
                            if staged_sub.epoch != session_epoch {
                                continue;
                            }
                            if let Err(rep_err) = guard.pop_replay_registry.check_and_record(
                                session_epoch,
                                &staged_sub.commitment,
                                &staged_sub.proof,
                                &staged_sub.peer_receipt,
                            ) {
                                if let Some(cp) = rollback_cp {
                                    guard.restore_rollback_checkpoint(cp);
                                }
                                return HttpResponse::err_json(
                                    400,
                                    "Bad Request",
                                    &format!("H-22: batch replay commit rejected: {rep_err}"),
                                );
                            }
                            if let Err(tok_err) = guard.tokenomics.record_contribution(
                                staged_sub.validator_id,
                                staged_sub.verified_receipt.contribution,
                            ) {
                                if let Some(cp) = rollback_cp {
                                    guard.restore_rollback_checkpoint(cp);
                                }
                                return HttpResponse::err_json(
                                    400,
                                    "Bad Request",
                                    &format!("tokenomics contribution error: {tok_err}"),
                                );
                            }
                        }

                        // Quorum reached: capture pre-settlement reward balances for all deferred
                        // Bech32m payout targets so each validator withdraws ONLY this epoch's share!
                        let payout_targets = std::mem::take(&mut guard.epoch_pop_payout_targets);
                        let mut rewards_before: BTreeMap<u64, u64> = BTreeMap::new();
                        for &vid in payout_targets.keys() {
                            let rb = guard
                                .tokenomics
                                .vault(vid)
                                .map_or(0, |v| v.reward_balance);
                            rewards_before.insert(vid, rb);
                        }

                        let settlement = guard.tokenomics.settle_epoch();
                        let _ = guard.shielded_ledger.proactive_refresh_epoch();
                        guard.current_epoch_beacon = None;
                        guard.epoch_pop_verified_validators.clear();
                        guard.staged_epoch_pop_submissions.clear();
                        guard
                            .pending_pop_commits
                            .retain(|_, (ep, _, _, _, _, _, _)| *ep > settlement.epoch);
                        guard
                            .cosigned_pop_sessions
                            .retain(|&(_, ep)| ep > settlement.epoch);

                        // Update LWMA-1 network difficulty on every settled PoP epoch (H-28).
                        let now_ts = now_unix_secs();
                        let next_difficulty = guard
                            .difficulty_controller
                            .record_solve_validated(now_ts, now_ts)
                            .unwrap_or_else(|_| guard.difficulty_controller.current_difficulty());

                        // C-12, L-21 & H-16: Credit ONLY this settled epoch's earned reward to
                        // every verified validator that provided a Bech32m payout address!
                        let mut triggering_payout_addr_json = "null".to_string();
                        let mut triggering_payout_vern = 0u64;
                        for (vid, (payout_str, payout_addr)) in payout_targets {
                            let rb = rewards_before.get(&vid).copied().unwrap_or(0);
                            let ra = guard
                                .tokenomics
                                .vault(vid)
                                .map_or(0, |v| v.reward_balance);
                            let earned = ra.saturating_sub(rb);
                            let cur_bal = guard
                                .address_balances
                                .get(&payout_addr)
                                .copied()
                                .unwrap_or(0);
                            let withdrawn = if earned > 0 && cur_bal.checked_add(earned).is_some() {
                                guard
                                    .tokenomics
                                    .withdraw_validator_reward_amount(vid, earned)
                                    .unwrap_or(0)
                            } else {
                                0
                            };
                            if withdrawn > 0 {
                                guard
                                    .address_balances
                                    .insert(payout_addr, cur_bal + withdrawn);
                            }
                            if vid == receipt.validator_id {
                                triggering_payout_addr_json =
                                    format!("\"{}\"", json_escape(&payout_str));
                                triggering_payout_vern = withdrawn;
                            }
                        }

                        let tracked_pads = guard.pop_replay_registry.tracked_pad_fingerprints();
                        guard.push_event(format!(
                            "POP SUBMIT VERIFIED: V{} (counterparty V{}) epoch #{} ({}/{}) | subsidy={} vern | payout={} vern | diff={} | QBER={:.4}%",
                            receipt.validator_id,
                            counterparty_id,
                            settlement.epoch,
                            remaining_verified_count,
                            remaining_required_quorum,
                            settlement.subsidy_minted,
                            triggering_payout_vern,
                            next_difficulty,
                            receipt.qkd_telemetry.qber * 100.0,
                        ));
                        // H-15: Fail closed and atomically roll back on persistence failure!
                        if let Err(e) = guard.try_persist_snapshot() {
                            if let Some(cp) = rollback_cp {
                                guard.restore_rollback_checkpoint(cp);
                            }
                            return HttpResponse::err_json(500, "Internal Server Error", &e);
                        }

                        HttpResponse::ok_json(format!(
                            "{{\"status\":\"verified\",\"quorum_reached\":true,\"verified_validators\":{},\"required_quorum\":{},\"validator_id\":{},\"counterparty_id\":{},\"epoch\":{},\"pss_epoch\":{},\"beacon_gamma\":\"0x{:032x}\",\"usable_pad_pages\":{},\"usable_beaver_triples\":{},\"monobit_z\":{:.4},\"runs_z\":{:.4},\"qber\":{:.6},\"anti_replay_tracked_pads\":{},\"subsidy_minted_vern\":{},\"payout_address\":{},\"payout_vern\":{},\"network_difficulty\":{},\"total_burned_vern\":{},\"circulating_supply_vern\":{}}}",
                            remaining_verified_count,
                            remaining_required_quorum,
                            receipt.validator_id,
                            counterparty_id,
                            settlement.epoch,
                            guard.shielded_ledger.epoch(),
                            beacon_gamma,
                            receipt.usable_pad_pages,
                            receipt.usable_beaver_triples,
                            receipt.entropy_stats.monobit_z_score,
                            receipt.entropy_stats.runs_z_score,
                            receipt.qkd_telemetry.qber,
                            tracked_pads,
                            settlement.subsidy_minted,
                            triggering_payout_addr_json,
                            triggering_payout_vern,
                            next_difficulty,
                            settlement.total_burned,
                            settlement.circulating_supply,
                        ))
                    }
                    Err(pop_err) => {
                        let blamed_id = pop_err.slashed_validator_id(validator_id);
                        let slash_rcpt = pop_err.slashing_offense().and_then(|offense| {
                            guard.tokenomics.slash_validator(blamed_id, offense).ok()
                        });
                        let (slashed, slashed_amount, remaining_bond) = match slash_rcpt {
                            Some(ref s) => (true, s.slashed_amount, s.remaining_bond),
                            None => (
                                false,
                                0,
                                guard
                                    .tokenomics
                                    .vault(blamed_id)
                                    .map_or(0, |v| v.bond),
                            ),
                        };
                        guard.push_event(format!(
                            "POP SLASH: V{} rejected in epoch #{session_epoch} ({pop_err}) | slashed={slashed_amount} vern",
                            blamed_id
                        ));
                        if let Err(e) = guard.try_persist_snapshot() {
                            if let Some(cp) = rollback_cp {
                                guard.restore_rollback_checkpoint(cp);
                            }
                            return HttpResponse::err_json(500, "Internal Server Error", &e);
                        }

                        HttpResponse::json(
                            400,
                            "Bad Request",
                            format!(
                                "{{\"error\":\"{}\",\"slashed\":{},\"slashed_amount_vern\":{},\"remaining_bond_vern\":{},\"payout_vern\":0}}",
                                json_escape(&pop_err.to_string()),
                                slashed,
                                slashed_amount,
                                remaining_bond,
                            ),
                        )
                    }
                }
            }

            ("GET", "/status") => {
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                HttpResponse::ok_json(guard.status_json())
            }

            ("POST", "/faucet") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                if !state
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .allow_dev_faucet
                {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "devnet /faucet is disabled in hardened mode",
                    );
                }
                let Some(account_id_u64) = parse_json_u64(&req.body, "account_id") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'account_id'",
                    );
                };
                let Ok(account_id) = u32::try_from(account_id_u64) else {
                    return HttpResponse::err_json(400, "Bad Request", "account_id exceeds u32");
                };
                let express = parse_json_u64(&req.body, "express")
                    .or_else(|| parse_json_u64(&req.body, "express_amount"))
                    .unwrap_or(0);
                let shielded = parse_json_u64(&req.body, "shielded")
                    .or_else(|| parse_json_u64(&req.body, "shielded_amount"))
                    .unwrap_or(0);

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "EMERGENCY SAFETY FREEZE active: refusing POST /faucet",
                    );
                }
                match guard.faucet(account_id, express, shielded) {
                    Ok(rcpt) => {
                        let bh = match rcpt.block_height {
                            Some(h) => h.to_string(),
                            None => "null".to_string(),
                        };
                        // M-15: Redact plaintext shielded_balance in unauthenticated POST /faucet!
                        HttpResponse::ok_json(format!(
                            "{{\"status\":\"credited\",\"account_id\":{},\"express_credited\":{},\"shielded_credited\":{},\"express_balance\":{},\"shielded_balance\":\"REDACTED\",\"block_height\":{},\"pss_epoch\":{},\"faucet_treasury_remaining_vern\":{}}}",
                            rcpt.account_id,
                            rcpt.express_credited,
                            rcpt.shielded_credited,
                            rcpt.express_balance,
                            bh,
                            rcpt.pss_epoch,
                            guard.faucet_treasury_remaining_vern,
                        ))
                    }
                    Err(e) => HttpResponse::err_json(400, "Bad Request", &e),
                }
            }

            ("POST", "/tx/express") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(sender_u64) = parse_json_u64(&req.body, "sender") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'sender'",
                    );
                };
                let Some(recipient_u64) = parse_json_u64(&req.body, "recipient") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'recipient'",
                    );
                };
                let Some(amount) = parse_json_u64(&req.body, "amount") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'amount'",
                    );
                };
                let (Ok(sender), Ok(recipient)) =
                    (u32::try_from(sender_u64), u32::try_from(recipient_u64))
                else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "sender or recipient exceeds u32",
                    );
                };
                let Some(auth_pad_id) = parse_json_u64(&req.body, "auth_pad_id") else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing integer field 'auth_pad_id'",
                    );
                };
                let Some(auth_tag) =
                    parse_json_str(&req.body, "auth_tag").and_then(|s| parse_hex_16(&s))
                else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing or invalid 32-char hex field 'auth_tag'",
                    );
                };

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "EMERGENCY SAFETY FREEZE active: refusing POST /tx/express",
                    );
                }
                if guard.hardened_mode {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "legacy CW-MAC POST /tx/express is disabled in hardened mode; submit cryptographic SignedTx via POST /tx/signed",
                    );
                }
                match guard.express_transfer_authenticated(
                    sender,
                    recipient,
                    amount,
                    auth_pad_id,
                    &auth_tag,
                ) {
                    Ok(rcpt) => HttpResponse::ok_json(format!(
                        "{{\"status\":\"finalized\",\"sender\":{},\"recipient\":{},\"amount\":{},\"block_height\":{},\"leader_id\":{},\"block_tag\":\"{}\",\"fee_vern\":{},\"burned_vern\":{},\"sender_balance\":{},\"recipient_balance\":{}}}",
                        rcpt.sender,
                        rcpt.recipient,
                        rcpt.amount,
                        rcpt.block_height,
                        rcpt.leader_id,
                        rcpt.block_tag_hex,
                        rcpt.fee_vern,
                        rcpt.burned_vern,
                        rcpt.sender_balance,
                        rcpt.recipient_balance,
                    )),
                    Err(AuthenticatedOpError::Unauthorized(e)) => {
                        HttpResponse::err_json(401, "Unauthorized", &e)
                    }
                    Err(AuthenticatedOpError::BadRequest(e)) => {
                        HttpResponse::err_json(400, "Bad Request", &e)
                    }
                }
            }

            ("POST", "/tx/shielded") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(sender) = parse_json_u64(&req.body, "sender") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'sender'",
                    );
                };
                let Some(recipient_bucket) = parse_json_u64(&req.body, "recipient_bucket") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'recipient_bucket'",
                    );
                };
                let Some(recipient_slot) = parse_json_u64(&req.body, "recipient_slot") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'recipient_slot'",
                    );
                };
                let Some(amount) = parse_json_u64(&req.body, "amount") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'amount'",
                    );
                };
                let Some(auth_pad_id) = parse_json_u64(&req.body, "auth_pad_id") else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing integer field 'auth_pad_id'",
                    );
                };
                let Some(auth_tag) =
                    parse_json_str(&req.body, "auth_tag").and_then(|s| parse_hex_16(&s))
                else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing or invalid 32-char hex field 'auth_tag'",
                    );
                };

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "EMERGENCY SAFETY FREEZE active: refusing POST /tx/shielded",
                    );
                }
                if guard.hardened_mode {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "legacy CW-MAC POST /tx/shielded is disabled in hardened mode; submit cryptographic SignedTx via POST /tx/signed",
                    );
                }
                match guard.shielded_transfer_authenticated(
                    sender as usize,
                    recipient_bucket as usize,
                    recipient_slot as usize,
                    amount,
                    auth_pad_id,
                    &auth_tag,
                ) {
                    Ok(rcpt) => HttpResponse::ok_json(format!(
                        "{{\"status\":\"settled\",\"sender\":{},\"recipient_bucket\":{},\"amount_hidden\":true,\"fee_vern\":{},\"burned_vern\":{},\"triples_consumed\":{},\"beaver_pool_remaining\":{},\"pss_epoch\":{}}}",
                        rcpt.sender,
                        rcpt.recipient_bucket,
                        rcpt.fee_vern,
                        rcpt.burned_vern,
                        rcpt.triples_consumed,
                        rcpt.beaver_pool_remaining,
                        rcpt.pss_epoch,
                    )),
                    Err(AuthenticatedOpError::Unauthorized(e)) => {
                        HttpResponse::err_json(401, "Unauthorized", &e)
                    }
                    Err(AuthenticatedOpError::BadRequest(e)) => {
                        HttpResponse::err_json(400, "Bad Request", &e)
                    }
                }
            }

            ("POST", "/epoch/refresh") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                {
                    let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    if guard.is_safety_or_kernel_frozen() {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "chain halted under Emergency Safety Freeze; /epoch/refresh suspended",
                        );
                    }
                    if !guard.allow_dev_epoch_refresh {
                        return HttpResponse::err_json(
                            403,
                            "Forbidden",
                            "manual /epoch/refresh is disabled in hardened mode; epochs advance autonomously via verified consensus/PoP",
                        );
                    }
                }
                // Run the live BB84 + Decoy-State QKD link check OUTSIDE the state mutex so
                // concurrent /health and /status probes never stall.
                let mut ephemeral_qkd = Bb84Channel::default_channel();
                let mut qkd_res = match ephemeral_qkd.exchange_key(32) {
                    Ok(res) => res,
                    Err(e) => {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!("live BB84 QKD check failed: {e}"),
                        );
                    }
                };
                let qber = qkd_res.qber;
                let qkd_sifted_bits = qkd_res.sifted_bits;
                let decoy_yield_ratio = qkd_res.decoy_yield_ratio;
                zeroize_slice(&mut qkd_res.alice_key);
                zeroize_slice(&mut qkd_res.bob_key);

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                // L-11 & HIGH-09: Re-check safety/kernel freeze and allow_dev_epoch_refresh!
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "chain halted under Emergency Safety Freeze; /epoch/refresh suspended",
                    );
                }
                if !guard.allow_dev_epoch_refresh {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "manual /epoch/refresh is disabled in hardened mode; epochs advance autonomously via verified consensus/PoP",
                    );
                }
                match guard.apply_epoch_refresh_with_qkd(qber, qkd_sifted_bits, decoy_yield_ratio)
                {
                    Ok(rcpt) => HttpResponse::ok_json(format!(
                        "{{\"status\":\"refreshed\",\"pss_epoch\":{},\"settled_tokenomics_epoch\":{},\"subsidy_minted_vern\":{},\"fee_rewards_distributed_vern\":{},\"fees_burned_in_epoch_vern\":{},\"total_burned_vern\":{},\"qber\":{:.6},\"qkd_sifted_bits\":{},\"decoy_yield_ratio\":{:.6}}}",
                        rcpt.pss_epoch,
                        rcpt.settled_tokenomics_epoch,
                        rcpt.subsidy_minted_vern,
                        rcpt.fee_rewards_distributed_vern,
                        rcpt.fees_burned_in_epoch_vern,
                        rcpt.total_burned_vern,
                        rcpt.qber,
                        rcpt.qkd_sifted_bits,
                        rcpt.decoy_yield_ratio,
                    )),
                    Err(e) => HttpResponse::err_json(400, "Bad Request", &e),
                }
            }

            ("POST", "/balance/private") => {
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(account_id_u64) = parse_json_u64(&req.body, "account_id") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing or invalid integer field 'account_id'",
                    );
                };
                let Ok(account_id) = u32::try_from(account_id_u64) else {
                    return HttpResponse::err_json(400, "Bad Request", "account_id exceeds u32");
                };
                let Some(auth_pad_id) = parse_json_u64(&req.body, "auth_pad_id") else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing integer field 'auth_pad_id'",
                    );
                };
                let Some(auth_tag) =
                    parse_json_str(&req.body, "auth_tag").and_then(|s| parse_hex_16(&s))
                else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing or invalid 32-char hex field 'auth_tag'",
                    );
                };

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.hardened_mode {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "legacy CW-MAC POST /balance/private is disabled in hardened mode",
                    );
                }
                match guard.private_account_balance(account_id, auth_pad_id, &auth_tag) {
                    Ok(snap) => HttpResponse::ok_json(format!(
                        "{{\"account_id\":{},\"express_balance\":{},\"shielded_balance\":{},\"bucket_id\":{},\"slot_in_bucket\":{},\"epoch\":{},\"shares_redacted\":true}}",
                        snap.account_id,
                        snap.express_balance,
                        snap.shielded_balance,
                        snap.bucket_id,
                        snap.slot_in_bucket,
                        snap.epoch,
                    )),
                    Err(AuthenticatedOpError::Unauthorized(e)) => {
                        HttpResponse::err_json(401, "Unauthorized", &e)
                    }
                    Err(AuthenticatedOpError::BadRequest(e)) => {
                        HttpResponse::err_json(400, "Bad Request", &e)
                    }
                }
            }

            ("GET", path) if path.starts_with("/balance/") => {
                let id_str = &path["/balance/".len()..];
                let Ok(account_id) = id_str.parse::<u32>() else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "invalid account_id in /balance/<id>",
                    );
                };
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if let Err(e) = guard.validate_account_id(account_id) {
                    return HttpResponse::err_json(400, "Bad Request", &e);
                }
                let express_balance = guard.bft.validators[0].ledger.balance_of(account_id);
                let epoch = guard.shielded_ledger.epoch();
                HttpResponse::ok_json(format!(
                    "{{\"account_id\":{},\"express_balance\":{},\"shielded_balance\":\"REDACTED\",\"shares_redacted\":true,\"epoch\":{}}}",
                    account_id, express_balance, epoch,
                ))
            }

            ("GET", "/finality/status") => {
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                HttpResponse::ok_json(format!(
                    "{{\"blocks_finalized\":{},\"max_reorg_depth\":{},\"safety_frozen\":{},\"checkpoint_count\":{},\"equivocation_count\":{},\"hardened_mode\":{}}}",
                    guard.blocks_finalized,
                    guard.finality_guard.max_reorg_depth(),
                    guard.is_safety_or_kernel_frozen(),
                    guard.finality_guard.checkpoints().len(),
                    guard.persisted_equivocations.len(),
                    guard.hardened_mode,
                ))
            }

            ("GET", path) if path.starts_with("/account/") => {
                let id_str = &path["/account/".len()..];
                if let Ok((net, addr)) = VernamAddress::from_bech32m(id_str)
                    .or_else(|_| VernamAddress::from_hex(id_str).map(|a| (Network::Testnet, a)))
                {
                    let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    let balance = guard.address_balances.get(&addr).copied().unwrap_or(0);
                    let min_unused_leaf = guard.spent_leaf_registry.min_unused_leaf(&addr);
                    let uss_slots = guard.uss_verifier_store.remaining_slots(*addr.as_bytes());
                    return HttpResponse::ok_json(format!(
                        "{{\"address\":\"{}\",\"balance\":{},\"min_unused_leaf\":{},\"next_nonce\":{},\"spent_leaves\":{},\"uss_slots_installed\":{},\"height\":{},\"chain_id\":{},\"custodial_keys_held\":false}}",
                        addr.to_bech32m(net),
                        balance,
                        min_unused_leaf,
                        min_unused_leaf,
                        min_unused_leaf,
                        uss_slots,
                        guard.blocks_finalized,
                        guard.chain_id,
                    ));
                }
                let Ok(account_id) = id_str.parse::<u32>() else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "invalid account_id or Bech32m address in /account/<id>",
                    );
                };
                let guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if let Err(e) = guard.validate_account_id(account_id) {
                    return HttpResponse::err_json(400, "Bad Request", &e);
                }
                let express_balance = guard.bft.validators[0].ledger.balance_of(account_id);
                let ots_root_json = guard
                    .auth_commitments
                    .get(&account_id)
                    .map(|c| {
                        let mut h = String::with_capacity(64);
                        for b in &c.ots_root {
                            h.push_str(&format!("{b:02x}"));
                        }
                        format!("\"{h}\"")
                    })
                    .unwrap_or_else(|| "null".to_string());
                HttpResponse::ok_json(format!(
                    "{{\"account_id\":{},\"express_balance\":{},\"ots_root\":{},\"height\":{},\"custodial_keys_held\":false}}",
                    account_id, express_balance, ots_root_json, guard.blocks_finalized,
                ))
            }

            ("POST", "/tx/signed") => {
                // Path A: Real cryptographic `SignedTx` envelope (AuthTier::ItUss / OtsHash / HybridDual)
                // verified with zero server-held spending keys + `SpentLeafRegistry` leaf burn!
                if let Some(signed_hex) = parse_json_str(&req.body, "signed_tx_hex") {
                    let Some(raw) = decode_hex_bytes(&signed_hex) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid hex field 'signed_tx_hex'",
                        );
                    };
                    let signed = match SignedTx::from_bytes(&raw) {
                        Ok(s) => s,
                        Err(e) => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                &format!("malformed SignedTx: {e}"),
                            );
                        }
                    };
                    // Enforce strict transaction domain separation & non-zero amount (H-26).
                    let fee_lane = match signed.tx.domain {
                        TxDomain::Express | TxDomain::P2pTx => {
                            if signed.tx.amount == 0 {
                                return HttpResponse::err_json(
                                    400,
                                    "Bad Request",
                                    "Express/P2pTx SignedTx must carry amount > 0",
                                );
                            }
                            FeeLane::Express
                        }
                        TxDomain::Shielded => {
                            // HIGH-06: Never silently burn user fees on TxDomain::Shielded SignedTx
                            // without settling shielded notes! Fail closed BEFORE burning any OTS/USS
                            // leaves or deducting fees and direct callers to the SPDZ shielded endpoint.
                            return HttpResponse::err_json(
                                501,
                                "Not Implemented",
                                "TxDomain::Shielded SignedTx settlement is not supported on POST /tx/signed (refusing to burn user fees without settling shielded notes); submit shielded transfers via the SPDZ shielded endpoint POST /tx/shielded",
                            );
                        }
                        other => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                &format!(
                                    "invalid TxDomain {:?} for POST /tx/signed balance transfer",
                                    other
                                ),
                            );
                        }
                    };
                    let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    // H-28 & CRIT-01: Refuse balance transfers while Emergency Safety Freeze or
                    // Ring 2 DurableKernel freeze is active!
                    if guard.is_safety_or_kernel_frozen() {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "EMERGENCY SAFETY FREEZE active: refusing POST /tx/signed",
                        );
                    }
                    // HIGH-08: Forbid unilateral single-node BFT-bypass settlement in hardened mode!
                    // Hardened `POST /tx/signed` requires a cryptographically verified `2f+1`
                    // validator-signed `QuorumCertificate` in `bft_qc_hex` bound to `(raw, height, view)`,
                    // while unilateral unsigned settlement remains strictly rejected with 403.
                    if guard.hardened_mode {
                        let Some(qc_hex) = parse_json_str(&req.body, "bft_qc_hex") else {
                            return HttpResponse::err_json(
                                403,
                                "Forbidden",
                                "HIGH-08: unilateral single-node POST /tx/signed settlement is forbidden in hardened mode without BFT quorum certification (provide 2f+1 validator-signed 'bft_qc_hex')",
                            );
                        };
                        let Some(qc_bytes) = decode_hex_bytes(&qc_hex) else {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "invalid hex field 'bft_qc_hex'",
                            );
                        };
                        let Some(qc) = crate::safety_finality::QuorumCertificate::from_bytes(&qc_bytes) else {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "malformed bft_qc_hex QuorumCertificate",
                            );
                        };
                        if qc.phase != crate::safety_finality::VotePhase::Commit {
                            return HttpResponse::err_json(
                                403,
                                "Forbidden",
                                "bft_qc_hex must carry VotePhase::Commit",
                            );
                        }
                        let expected_height = guard.blocks_finalized.saturating_add(1);
                        if qc.height != expected_height {
                            return HttpResponse::err_json(
                                403,
                                "Forbidden",
                                &format!(
                                    "bft_qc_hex height mismatch: got {}, expected {}",
                                    qc.height, expected_height
                                ),
                            );
                        }
                        let expected_tx_hash = domain_digest_256(
                            b"VRNM_HARDENED_SIGNED_TX_QC_V1",
                            &[&raw, &qc.height.to_le_bytes(), &qc.view.to_le_bytes()],
                        );
                        if !crate::safety_finality::ct_eq_32(&qc.header_hash, &expected_tx_hash) {
                            return HttpResponse::err_json(
                                403,
                                "Forbidden",
                                "bft_qc_hex header_hash does not match canonical signed_tx_hex binding",
                            );
                        }
                        let n_reg = guard.validator_auth_registry.ots_keys.len();
                        if n_reg == 0 {
                            return HttpResponse::err_json(
                                503,
                                "Service Unavailable",
                                "hardened validator registry is empty; refusing bft_qc_hex",
                            );
                        }
                        let quorum = if n_reg >= 4 {
                            (2 * n_reg) / 3 + 1
                        } else {
                            n_reg
                        };
                        if qc.signatures.len() > n_reg {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "bft_qc_hex exceeds registered validator count",
                            );
                        }
                        let vote_msg = domain_digest_256(
                            b"VRNM_HARDENED_SIGNED_TX_VOTE_V1",
                            &[&qc.height.to_le_bytes(), &qc.view.to_le_bytes(), &qc.header_hash],
                        );
                        let mut seen_signers = std::collections::BTreeSet::new();
                        let slashed = guard.finality_guard.slashed_equivocators();
                        for sig in &qc.signatures {
                            if !seen_signers.insert(sig.validator_id) {
                                return HttpResponse::err_json(
                                    403,
                                    "Forbidden",
                                    "duplicate validator_id in bft_qc_hex",
                                );
                            }
                            if slashed.contains(&sig.validator_id) {
                                return HttpResponse::err_json(
                                    403,
                                    "Forbidden",
                                    "slashed validator signature rejected in bft_qc_hex",
                                );
                            }
                            // M-13 & M-18: Fail closed if validator has no vault OR is jailed/ejected/ineligible!
                            if !guard
                                .tokenomics
                                .vault(sig.validator_id)
                                .is_some_and(|v| v.is_eligible_for_consensus())
                            {
                                return HttpResponse::err_json(
                                    403,
                                    "Forbidden",
                                    &format!(
                                        "M-13/M-18: missing vault or consensus-ineligible validator {} signature rejected in bft_qc_hex",
                                        sig.validator_id
                                    ),
                                );
                            }
                            if !crate::safety_finality::ConsensusAuthVerifier::verify_validator_vote_non_repudiable(
                                &guard.validator_auth_registry,
                                sig.validator_id,
                                &vote_msg,
                                sig,
                            ) {
                                return HttpResponse::err_json(
                                    403,
                                    "Forbidden",
                                    &format!(
                                        "invalid non-repudiable validator signature for validator {} in bft_qc_hex",
                                        sig.validator_id
                                    ),
                                );
                            }
                        }
                        if seen_signers.len() < quorum {
                            return HttpResponse::err_json(
                                403,
                                "Forbidden",
                                &format!(
                                    "bft_qc_hex insufficient validator quorum: got {} < required {}",
                                    seen_signers.len(),
                                    quorum
                                ),
                            );
                        }
                    } else if guard.bft.online_ids().len() < 3 {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "HIGH-08: insufficient online BFT validator quorum (< 3) to finalize POST /tx/signed",
                        );
                    }
                    // H-26 & L-14: Enforce exact lane fee from TokenomicsEngine FeeSchedule so
                    // fee overpayments are NEVER silently destroyed outside supply accounting!
                    let fee_preview = guard
                        .tokenomics
                        .config()
                        .fee_schedule
                        .breakdown(fee_lane);
                    if signed.tx.fee != fee_preview.total_fee {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!(
                                "invalid fee: got {} vern, exact {:?} lane fee is {} vern",
                                signed.tx.fee, fee_lane, fee_preview.total_fee
                            ),
                        );
                    }
                    if guard.tokenomics.liquid_supply() < fee_preview.total_fee {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "tokenomics liquid supply insufficient for lane fee collection",
                        );
                    }
                    let chain_id = guard.chain_id;
                    let height = guard.blocks_finalized;
                    let slot_idx = signed_tx_slot_index(&signed);
                    let nullifier = compute_tx_nullifier(signed.tx.sender.as_bytes(), slot_idx);
                    if guard.spent_nullifiers.contains_key(&nullifier) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "replay detected: OTS/USS nullifier already spent",
                        );
                    }
                    let total_debit = match signed.tx.amount.checked_add(signed.tx.fee) {
                        Some(v) => v,
                        None => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "amount + fee overflow",
                            );
                        }
                    };
                    let sender_bal = guard
                        .address_balances
                        .get(&signed.tx.sender)
                        .copied()
                        .unwrap_or(0);
                    if sender_bal < total_debit {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!(
                                "insufficient address balance: have {sender_bal}, need {total_debit}"
                            ),
                        );
                    }
                    // L-21: Verify recipient balance will not overflow BEFORE burning OTS/USS auth!
                    let planned_recip_bal = if signed.tx.domain == TxDomain::Shielded {
                        guard
                            .address_balances
                            .get(&signed.tx.recipient)
                            .copied()
                            .unwrap_or(0)
                    } else if signed.tx.recipient == signed.tx.sender {
                        match (sender_bal - total_debit).checked_add(signed.tx.amount) {
                            Some(v) => v,
                            None => {
                                return HttpResponse::err_json(
                                    400,
                                    "Bad Request",
                                    "recipient balance overflow",
                                );
                            }
                        }
                    } else {
                        let recip_cur = guard
                            .address_balances
                            .get(&signed.tx.recipient)
                            .copied()
                            .unwrap_or(0);
                        match recip_cur.checked_add(signed.tx.amount) {
                            Some(v) => v,
                            None => {
                                return HttpResponse::err_json(
                                    400,
                                    "Bad Request",
                                    "recipient balance overflow",
                                );
                            }
                        }
                    };
                    // HIGH-09: Stage OTS/USS credential burns on clones so a DurableKernel or
                    // storage persistence error never burns credentials without settlement!
                    let mut staged_uss = match UssVerifierKeyStore::from_bytes(
                        &guard.uss_verifier_store.to_bytes(),
                    ) {
                        Ok(s) => s,
                        Err(e) => {
                            return HttpResponse::err_json(
                                500,
                                "Internal Server Error",
                                &format!("internal uss_verifier_store clone failed: {e}"),
                            );
                        }
                    };
                    let mut staged_leaves = match SpentLeafRegistry::from_bytes(
                        &guard.spent_leaf_registry.to_bytes(),
                    ) {
                        Ok(r) => r,
                        Err(e) => {
                            return HttpResponse::err_json(
                                500,
                                "Internal Server Error",
                                &format!("internal spent_leaf_registry clone failed: {e}"),
                            );
                        }
                    };
                    // H-02: Always pass `Some(&mut staged_uss)` unconditionally so enrolled
                    // HybridDual/ItUss accounts can NEVER silently downgrade to OtsHash!
                    if let Err(e) = signed.verify_full(
                        chain_id,
                        height,
                        Some(&mut staged_uss),
                        Some(&mut staged_leaves),
                    ) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            &format!("cryptographic SignedTx verification failed: {e}"),
                        );
                    }

                    let rollback_cp = guard.capture_rollback_checkpoint();
                    let prev_uss = std::mem::replace(&mut guard.uss_verifier_store, staged_uss);
                    let prev_leaves =
                        std::mem::replace(&mut guard.spent_leaf_registry, staged_leaves);

                    // H-26: Route fee through TokenomicsEngine::collect_fee (20% permanent burn + 80% validator rewards).
                    let fee_bd = match guard.tokenomics.collect_fee(fee_lane) {
                        Ok(bd) => bd,
                        Err(e) => {
                            guard.uss_verifier_store = prev_uss;
                            guard.spent_leaf_registry = prev_leaves;
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                &format!("tokenomics fee collection failed: {e}"),
                            );
                        }
                    };

                    // H-21 & H-26: Journal spent OTS leaves & burned USS slots and PRUNE burned
                    // USS shares from `persisted_uss_shares` so disk/RAM stay bounded!
                    match &signed.auth {
                        crate::ots_sig::TxAuthProof::ItUss { sig } => {
                            let key = (*signed.tx.sender.as_bytes(), sig.slot_id);
                            guard.persisted_burned_uss.insert(key);
                            guard.persisted_uss_shares.remove(&key);
                        }
                        crate::ots_sig::TxAuthProof::OtsHash { sig, .. } => {
                            guard.persisted_spent_leaves.push((
                                signed.tx.sender,
                                sig.leaf_index,
                                signed.tx_hash(),
                            ));
                        }
                        crate::ots_sig::TxAuthProof::HybridDual {
                            uss_sig, ots_sig, ..
                        } => {
                            let key = (*signed.tx.sender.as_bytes(), uss_sig.slot_id);
                            guard.persisted_burned_uss.insert(key);
                            guard.persisted_uss_shares.remove(&key);
                            guard.persisted_spent_leaves.push((
                                signed.tx.sender,
                                ots_sig.leaf_index,
                                signed.tx_hash(),
                            ));
                        }
                    }

                    let new_sender_bal = if signed.tx.recipient == signed.tx.sender
                        && signed.tx.domain != TxDomain::Shielded
                    {
                        planned_recip_bal
                    } else {
                        sender_bal - total_debit
                    };
                    guard.address_balances.insert(signed.tx.sender, new_sender_bal);
                    let new_recip_bal = if signed.tx.domain == TxDomain::Shielded {
                        planned_recip_bal
                    } else {
                        guard
                            .address_balances
                            .insert(signed.tx.recipient, planned_recip_bal);
                        planned_recip_bal
                    };
                    guard.blocks_finalized = guard.blocks_finalized.saturating_add(1);
                    guard.express_txs = guard.express_txs.saturating_add(1);
                    let bh = guard.blocks_finalized;
                    guard.spent_nullifiers.insert(nullifier, bh);
                    let min_unused_leaf =
                        guard.spent_leaf_registry.min_unused_leaf(&signed.tx.sender);
                    let net = if chain_id == Network::Mainnet.chain_id() {
                        Network::Mainnet
                    } else {
                        Network::Testnet
                    };
                    let tx_hash_hex = hex_encode(&signed.tx_hash());
                    guard.push_event(format!(
                        "SIGNED TX ({:?}) Block #{bh}: {} -> {} ({} vern, burned {} vern)",
                        signed.auth_tier(),
                        signed.tx.sender.to_bech32m(net),
                        signed.tx.recipient.to_bech32m(net),
                        signed.tx.amount,
                        fee_bd.burn_share,
                    ));
                    // HIGH-09 & H-15: Fail closed and atomically roll back RAM if DurableKernel or
                    // snapshot persistence fails!
                    if let Err(e) = guard.try_persist_snapshot() {
                        if let Some(cp) = rollback_cp {
                            guard.restore_rollback_checkpoint(cp);
                        }
                        return HttpResponse::err_json(500, "Internal Server Error", &e);
                    }
                    return HttpResponse::ok_json(format!(
                        "{{\"status\":\"finalized\",\"mode\":\"cryptographic_signed_tx\",\"auth_tier\":{},\"tx_hash\":\"{}\",\"block_height\":{},\"sender\":\"{}\",\"recipient\":\"{}\",\"amount\":{},\"fee\":{},\"burned_vern\":{},\"validator_reward_vern\":{},\"sender_balance\":{},\"recipient_balance\":{},\"min_unused_leaf\":{}}}",
                        signed.auth_tier().to_u8(),
                        tx_hash_hex,
                        bh,
                        signed.tx.sender.to_bech32m(net),
                        signed.tx.recipient.to_bech32m(net),
                        signed.tx.amount,
                        signed.tx.fee,
                        fee_bd.burn_share,
                        fee_bd.validator_reward_share,
                        new_sender_bal,
                        new_recip_bal,
                        min_unused_leaf,
                    ));
                }

                // Path B: Legacy u32 self-verifying envelope with persisted nullifier replay check.
                // M-27: Enforce Bearer API auth on legacy CW-MAC Path B (matching /tx/express & /tx/shielded).
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(sender_u64) = parse_json_u64(&req.body, "sender") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing 'signed_tx_hex' or integer 'sender'");
                };
                let Some(recip_u64) = parse_json_u64(&req.body, "recipient") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing integer 'recipient'");
                };
                let Some(amount) = parse_json_u64(&req.body, "amount") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing integer 'amount'");
                };
                let Some(nullifier_bytes) = parse_json_str(&req.body, "nullifier")
                    .and_then(|s| decode_hex_bytes(&s))
                    .filter(|b| b.len() == 32)
                else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing or invalid 64-hex 'nullifier'",
                    );
                };
                let mut nullifier = [0u8; 32];
                nullifier.copy_from_slice(&nullifier_bytes);

                let Ok(sender) = u32::try_from(sender_u64) else {
                    return HttpResponse::err_json(400, "Bad Request", "sender exceeds u32");
                };
                let Ok(recipient) = u32::try_from(recip_u64) else {
                    return HttpResponse::err_json(400, "Bad Request", "recipient exceeds u32");
                };

                let Some(auth_pad_id) = parse_json_u64(&req.body, "auth_pad_id") else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing integer 'auth_pad_id'",
                    );
                };
                let Some(auth_tag) =
                    parse_json_str(&req.body, "auth_tag").and_then(|s| parse_hex_16(&s))
                else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "missing or invalid 32-hex 'auth_tag'",
                    );
                };

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "EMERGENCY SAFETY FREEZE active: refusing POST /tx/signed",
                    );
                }
                if guard.hardened_mode {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "legacy CW-MAC POST /tx/signed Path B is disabled in hardened mode; submit cryptographic 'signed_tx_hex'",
                    );
                }
                // H-4: Namespace legacy Path B nullifiers separately from Path A Bech32m account
                // `spent_nullifiers` under a disjoint domain separator so untrusted Path B inputs
                // can NEVER poison or permanently freeze any victim Bech32m account!
                let path_b_nullifier = domain_digest_256(
                    b"VRNM_LEGACY_PATH_B_NULLIFIER_V1",
                    &[&sender.to_le_bytes(), &nullifier],
                );
                if guard
                    .spent_legacy_path_b_nullifiers
                    .contains_key(&path_b_nullifier)
                {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "replay detected: transaction nullifier already spent",
                    );
                }
                // H-12: Record `path_b_nullifier` and persist in ONE atomic `try_persist_snapshot`
                // inside `express_transfer_authenticated_with_path_b_nullifier` so a second persist
                // failure can never leave a committed transfer on disk without its replay nullifier!
                match guard.express_transfer_authenticated_with_path_b_nullifier(
                    sender,
                    recipient,
                    amount,
                    auth_pad_id,
                    &auth_tag,
                    Some(path_b_nullifier),
                ) {
                    Ok(rcpt) => HttpResponse::ok_json(format!(
                        "{{\"status\":\"finalized\",\"mode\":\"signed_self_verifying\",\"block_height\":{},\"sender\":{},\"recipient\":{},\"amount\":{},\"sender_balance\":{},\"recipient_balance\":{}}}",
                        rcpt.block_height,
                        rcpt.sender,
                        rcpt.recipient,
                        rcpt.amount,
                        rcpt.sender_balance,
                        rcpt.recipient_balance,
                    )),
                    Err(AuthenticatedOpError::Unauthorized(e)) => {
                        HttpResponse::err_json(401, "Unauthorized", &e)
                    }
                    Err(AuthenticatedOpError::BadRequest(e)) => {
                        HttpResponse::err_json(400, "Bad Request", &e)
                    }
                }
            }

            ("POST", "/uss/share") => {
                // Path A: Real Pure-IT `UssVerifierShare` installation into `uss_verifier_store`.
                if let (Some(acct_hex), Some(share_hex)) = (
                    parse_json_str(&req.body, "account_hex"),
                    parse_json_str(&req.body, "share_hex"),
                ) {
                    let Ok(acct) = VernamAddress::from_hex(&acct_hex) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid 64-hex 'account_hex'",
                        );
                    };
                    let Some(share_raw) = decode_hex_bytes(&share_hex) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid hex 'share_hex'",
                        );
                    };
                    let share = match UssVerifierShare::from_bytes(&share_raw) {
                        Ok(s) => s,
                        Err(e) => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                &format!("invalid UssVerifierShare: {e}"),
                            );
                        }
                    };
                    // Mandatory cryptographic owner authorization: prevents any unauthenticated
                    // attacker from installing malicious USS shares under a victim's vrnm1... address!
                    let (Some(pk_hex), Some(sig_hex)) = (
                        parse_json_str(&req.body, "owner_pubkey_hex"),
                        parse_json_str(&req.body, "owner_sig_hex"),
                    ) else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "POST /uss/share requires owner authorization ('owner_pubkey_hex' and 'owner_sig_hex')",
                        );
                    };
                    let Some(pk_raw) = decode_hex_bytes(&pk_hex) else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "invalid hex 'owner_pubkey_hex'",
                        );
                    };
                    let Some(sig_raw) = decode_hex_bytes(&sig_hex) else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "invalid hex 'owner_sig_hex'",
                        );
                    };
                    let Ok(owner_pk) = OtsPublicKey::from_bytes(&pk_raw) else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "malformed 'owner_pubkey_hex'",
                        );
                    };
                    let Ok(owner_sig) = OtsSignature::from_bytes(&sig_raw) else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "malformed 'owner_sig_hex'",
                        );
                    };
                    if owner_pk.address() != acct {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "owner_pubkey address does not match account_hex",
                        );
                    }
                    let verifier_x = share.verifier_x;
                    let slot_id = share.slot_id;
                    let enroll_msg = uss_share_enrollment_message(verifier_x, &share_raw);
                    let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    // H-26 & HIGH-09: Refuse USS share enrollment while FinalityGuard OR DurableKernel is frozen!
                    if guard.is_safety_or_kernel_frozen() {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "EMERGENCY SAFETY FREEZE active: refusing POST /uss/share",
                        );
                    }
                    if verifier_x != guard.uss_verifier_store.verifier_x() {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!(
                                "share verifier_x {verifier_x} != node verifier_x {}",
                                guard.uss_verifier_store.verifier_x()
                            ),
                        );
                    }
                    // HIGH-10: Defeat unauthenticated zero-cost 4,096-account permanent global DoS
                    // & fsync amplification: enrolling a brand-new account requires on-chain balance
                    // >= MIN_USS_ENROLL_BALANCE_VERN!
                    let acct_bytes = *acct.as_bytes();
                    if !guard.uss_verifier_store.has_enrolled_account(acct_bytes) {
                        let acct_bal = guard.address_balances.get(&acct).copied().unwrap_or(0);
                        if acct_bal < MIN_USS_ENROLL_BALANCE_VERN {
                            return HttpResponse::err_json(
                                402,
                                "Payment Required",
                                &format!(
                                    "HIGH-10: enrolling a new account via POST /uss/share requires on-chain balance >= {MIN_USS_ENROLL_BALANCE_VERN} vern (have {acct_bal})"
                                ),
                            );
                        }
                    }
                    // H-26: Enforce global slot/account cardinality caps BEFORE burning OTS leaf!
                    if guard.uss_verifier_store.remaining_slots(acct_bytes)
                        >= MAX_USS_SLOTS_PER_ACCOUNT
                    {
                        return HttpResponse::err_json(
                            429,
                            "Too Many Requests",
                            "per-account Pure-IT USS slot capacity reached",
                        );
                    }
                    if guard.persisted_uss_shares.len() >= MAX_USS_TOTAL_SLOTS {
                        return HttpResponse::err_json(
                            429,
                            "Too Many Requests",
                            "global Pure-IT USS slot capacity reached",
                        );
                    }
                    if !guard.uss_verifier_store.has_enrolled_account(acct_bytes) {
                        let distinct_accounts: BTreeSet<[u8; 32]> = guard
                            .persisted_uss_shares
                            .keys()
                            .map(|(a, _)| *a)
                            .collect();
                        if distinct_accounts.len() >= MAX_USS_ENROLLED_ACCOUNTS {
                            return HttpResponse::err_json(
                                429,
                                "Too Many Requests",
                                "global Pure-IT USS enrolled account capacity reached",
                            );
                        }
                    }
                    if let Err(e) = verify_ots_signature(
                        &owner_pk,
                        TxDomain::KeyRotate,
                        guard.chain_id,
                        &enroll_msg,
                        &owner_sig,
                    ) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            &format!("invalid USS enrollment owner signature: {e}"),
                        );
                    }
                    let enroll_hash = crate::keccak::sha3_256(&enroll_msg);
                    // Stage both `spent_leaf_registry` and `uss_verifier_store` on clones so
                    // `install_share` errors or persistence failures never burn the OTS leaf!
                    let mut staged_leaves = match SpentLeafRegistry::from_bytes(
                        &guard.spent_leaf_registry.to_bytes(),
                    ) {
                        Ok(r) => r,
                        Err(e) => {
                            return HttpResponse::err_json(
                                500,
                                "Internal Server Error",
                                &format!("internal spent_leaf_registry clone failed: {e}"),
                            );
                        }
                    };
                    let mut staged_uss = match UssVerifierKeyStore::from_bytes(
                        &guard.uss_verifier_store.to_bytes(),
                    ) {
                        Ok(s) => s,
                        Err(e) => {
                            return HttpResponse::err_json(
                                500,
                                "Internal Server Error",
                                &format!("internal uss_verifier_store clone failed: {e}"),
                            );
                        }
                    };
                    if let Err(e) =
                        staged_leaves.mark_spent(acct, owner_sig.leaf_index, enroll_hash)
                    {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            &format!("USS enrollment OTS leaf replay rejected: {e}"),
                        );
                    }
                    if let Err(e) = staged_uss.install_share(*acct.as_bytes(), share) {
                        return HttpResponse::err_json(400, "Bad Request", &e.to_string());
                    }
                    let prev_leaves =
                        std::mem::replace(&mut guard.spent_leaf_registry, staged_leaves);
                    let prev_uss = std::mem::replace(&mut guard.uss_verifier_store, staged_uss);
                    // H-21: Persist USS verifier share & enrollment OTS leaf across restarts.
                    guard
                        .persisted_spent_leaves
                        .push((acct, owner_sig.leaf_index, enroll_hash));
                    let prev_share = guard
                        .persisted_uss_shares
                        .insert((*acct.as_bytes(), slot_id), share_raw);
                    if let Err(e) = guard.try_persist_snapshot() {
                        guard.spent_leaf_registry = prev_leaves;
                        guard.uss_verifier_store = prev_uss;
                        guard.persisted_spent_leaves.pop();
                        match prev_share {
                            Some(old) => {
                                guard
                                    .persisted_uss_shares
                                    .insert((*acct.as_bytes(), slot_id), old);
                            }
                            None => {
                                guard
                                    .persisted_uss_shares
                                    .remove(&(*acct.as_bytes(), slot_id));
                            }
                        }
                        return HttpResponse::err_json(500, "Internal Server Error", &e);
                    }
                    let remaining = guard.uss_verifier_store.remaining_slots(*acct.as_bytes());
                    return HttpResponse::ok_json(format!(
                        "{{\"status\":\"installed\",\"verifier_x\":{},\"slot_id\":{},\"remaining_slots\":{}}}",
                        verifier_x, slot_id, remaining
                    ));
                }

                // Path B: Legacy `tx_id` share envelope collection (disabled in hardened mode;
                // strictly length-bounded BEFORE any hex decoding or heap storage, H-34).
                if let Err(resp) = check_api_auth(req) {
                    return resp;
                }
                let Some(tx_id) = parse_json_str(&req.body, "tx_id") else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "missing string 'tx_id' or 'account_hex'",
                    );
                };
                if tx_id.is_empty() || tx_id.len() > 128 {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "tx_id length must be in 1..=128 bytes",
                    );
                }
                let Some(share_hex) = parse_json_str(&req.body, "share_hex") else {
                    return HttpResponse::err_json(400, "Bad Request", "missing string 'share_hex'");
                };
                if share_hex.is_empty()
                    || share_hex.len() > 512
                    || share_hex.len() % 2 != 0
                    || !share_hex.bytes().all(|b| b.is_ascii_hexdigit())
                {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "share_hex must be valid ASCII hex in 2..=512 characters",
                    );
                }
                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "EMERGENCY SAFETY FREEZE active: refusing POST /uss/share",
                    );
                }
                if guard.hardened_mode {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "legacy Path B POST /uss/share is disabled in hardened mode",
                    );
                }
                if guard.uss_shares.len() >= 4_096 && !guard.uss_shares.contains_key(&tx_id) {
                    if let Some(oldest) = guard.uss_shares.keys().next().cloned() {
                        guard.uss_shares.remove(&oldest);
                    }
                }
                let shares = guard.uss_shares.entry(tx_id.clone()).or_default();
                if shares.len() < 64 && !shares.iter().any(|s| s == &share_hex) {
                    shares.push(share_hex);
                }
                let count = shares.len();
                HttpResponse::ok_json(format!(
                    "{{\"status\":\"accepted\",\"tx_id\":\"{}\",\"shares_received\":{}}}",
                    json_escape(&tx_id),
                    count,
                ))
            }

            ("POST", "/fraud/submit") => {
                // C-29: 1-of-N Equivocation / Fraud Proof submission MUST verify a genuine
                // same-height, same-view, same-phase `EquivocationProof` over canonical
                // `vote_sign_bytes(phase)` with `proof_id()` deduplication!
                // NEVER slash on two arbitrary normal blocks at different heights/views.
                let proof = if let Some(proof_hex) = parse_json_str(&req.body, "proof_hex") {
                    let Some(raw) = decode_hex_bytes(&proof_hex) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid hex field 'proof_hex'",
                        );
                    };
                    match EquivocationProof::from_compact_bytes(&raw) {
                        Some(p) => p,
                        None => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "invalid compact EquivocationProof in 'proof_hex'",
                            );
                        }
                    }
                } else {
                    let Some(validator_id) = parse_json_u64(&req.body, "validator_id") else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "missing 'proof_hex' or integer 'validator_id'",
                        );
                    };
                    let Some(ha_raw) = parse_json_str(&req.body, "header_a_hex")
                        .and_then(|s| decode_hex_bytes(&s))
                    else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "missing canonical serialized 'header_a_hex' (raw hash-only equivocation rejected)",
                        );
                    };
                    let Some(hb_raw) = parse_json_str(&req.body, "header_b_hex")
                        .and_then(|s| decode_hex_bytes(&s))
                    else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "missing canonical serialized 'header_b_hex'",
                        );
                    };
                    let Some(header_a) = BlockHeader::from_slice(&ha_raw) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "header_a_hex must decode to canonical 226-byte (or legacy 224-byte) BlockHeader",
                        );
                    };
                    let Some(header_b) = BlockHeader::from_slice(&hb_raw) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "header_b_hex must decode to canonical 226-byte (or legacy 224-byte) BlockHeader",
                        );
                    };
                    let phase = match parse_json_u64(&req.body, "phase").unwrap_or(2) {
                        1 => VotePhase::Prepare,
                        2 => VotePhase::Commit,
                        _ => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "invalid vote phase (expected 1=Prepare or 2=Commit)",
                            );
                        }
                    };
                    let Some(sig_a_bytes) = parse_json_str(&req.body, "sig_a_hex")
                        .and_then(|s| decode_hex_bytes(&s))
                    else {
                        return HttpResponse::err_json(400, "Bad Request", "missing hex 'sig_a_hex'");
                    };
                    let Some(sig_b_bytes) = parse_json_str(&req.body, "sig_b_hex")
                        .and_then(|s| decode_hex_bytes(&s))
                    else {
                        return HttpResponse::err_json(400, "Bad Request", "missing hex 'sig_b_hex'");
                    };
                    EquivocationProof {
                        validator_id,
                        height: header_a.height,
                        view_a: header_a.view,
                        view_b: header_b.view,
                        phase,
                        phase_b: None,
                        header_a,
                        sig_a: ValidatorVoteSig {
                            validator_id,
                            ots_sig_bytes: sig_a_bytes,
                            uss_tag: None,
                        },
                        header_b,
                        sig_b: ValidatorVoteSig {
                            validator_id,
                            ots_sig_bytes: sig_b_bytes,
                            uss_tag: None,
                        },
                    }
                };

                let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                let pid = proof.proof_id();
                if guard.seen_fraud_proof_ids.contains(&pid) {
                    return HttpResponse::ok_json(format!(
                        "{{\"status\":\"duplicate\",\"validator_id\":{},\"height\":{},\"equivocation_count\":{}}}",
                        proof.validator_id,
                        proof.header_a.height,
                        guard.persisted_equivocations.len(),
                    ));
                }
                if let Err(e) = proof.verify(&guard.validator_auth_registry) {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        &format!("cryptographic EquivocationProof verification failed (rejected without slashing): {e}"),
                    );
                }

                let validator_id = proof.validator_id;
                let height = proof.header_a.height;
                let view_a = proof.header_a.view;
                let view_b = proof.header_b.view;
                let header_a_hash = proof.header_a.header_hash();
                let header_b_hash = proof.header_b.header_hash();

                let rollback_cp = guard.capture_rollback_checkpoint();
                // HIGH-09: NEVER discard FinalityGuard::submit_fraud_proof errors! Gate tokenomics
                // slashing strictly on FinalityGuard accepting the fraud proof (prevents cross-shard
                // or policy-rejected fraud proofs from falsely slashing validators).
                let fg_action = {
                    let TestnetState {
                        finality_guard,
                        validator_auth_registry,
                        ..
                    } = &mut *guard;
                    finality_guard.submit_fraud_proof(
                        FraudProof::Equivocation(proof),
                        validator_auth_registry,
                    )
                };
                let triggered_freeze = match fg_action {
                    Err(e) => {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!("HIGH-09: FinalityGuard rejected fraud proof (no slashing applied): {e}"),
                        );
                    }
                    Ok(crate::safety_finality::FraudAction::AlreadyProcessed) => {
                        return HttpResponse::ok_json(format!(
                            "{{\"status\":\"duplicate\",\"validator_id\":{},\"height\":{},\"equivocation_count\":{}}}",
                            validator_id,
                            height,
                            guard.persisted_equivocations.len(),
                        ));
                    }
                    Ok(crate::safety_finality::FraudAction::SlashAndSafetyFreeze { .. }) => true,
                    Ok(_) => guard.finality_guard.is_safety_frozen(),
                };

                if guard.seen_fraud_proof_ids.len() >= 16_384 {
                    if let Some(&first) = guard.seen_fraud_proof_ids.iter().next() {
                        guard.seen_fraud_proof_ids.remove(&first);
                    }
                }
                guard.seen_fraud_proof_ids.insert(pid);

                let slash_amt = guard
                    .tokenomics
                    .slash_validator(validator_id, SlashingOffense::Equivocation)
                    .map(|r| r.slashed_amount)
                    .unwrap_or(0);
                if guard.persisted_equivocations.len() < 16_384 {
                    guard.persisted_equivocations.push(PersistedEquivocationRecord {
                        validator_id,
                        height,
                        view_a,
                        view_b,
                        header_a_hash,
                        header_b_hash,
                    });
                }
                guard.push_event(format!(
                    "EQUIVOCATION PROVEN: V{validator_id} at height {height} | slashed={slash_amt} vern"
                ));
                // M-15: When `SlashAndSafetyFreeze` triggers, propagate Emergency Safety Freeze
                // to Ring 2 `DurableKernel` via `latch_safety_freeze` and persist snapshot/aux
                // WITHOUT committing a new `Active` Ring 2 wave!
                let persist_res = if triggered_freeze {
                    let reason = guard
                        .finality_guard
                        .freeze_status()
                        .reason
                        .unwrap_or_else(|| {
                            format!(
                                "M-15: TestnetServer Emergency Safety Freeze on V{validator_id} equivocation at height {height}"
                            )
                        });
                    guard.try_persist_snapshot_with_freeze_latch(&reason)
                } else {
                    guard.try_persist_snapshot()
                };
                if let Err(e) = persist_res {
                    if let Some(cp) = rollback_cp {
                        guard.restore_rollback_checkpoint(cp);
                    }
                    return HttpResponse::err_json(500, "Internal Server Error", &e);
                }

                HttpResponse::ok_json(format!(
                    "{{\"status\":\"equivocation_slashed\",\"validator_id\":{},\"height\":{},\"slashed_amount_vern\":{},\"equivocation_count\":{}}}",
                    validator_id,
                    height,
                    slash_amt,
                    guard.persisted_equivocations.len(),
                ))
            }

            ("POST", "/session/register") | ("POST", "/p2p/session") => {
                let is_p2p = req.path == "/p2p/session";
                let raw_bytes: Vec<u8> = if !req.raw_body.is_empty() {
                    req.raw_body.clone()
                } else {
                    // Optional JSON convenience form: {"session_id":u32,"cw_mac_key_seed_hex":"...","cert_hex":"..."}
                    let Some(session_id_u64) = parse_json_u64(&req.body, "session_id") else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "missing binary VRSR payload or JSON field 'session_id'",
                        );
                    };
                    let Ok(session_id) = u32::try_from(session_id_u64) else {
                        return HttpResponse::err_json(400, "Bad Request", "session_id out of u32 range");
                    };
                    let Some(seed_hex) = parse_json_str(&req.body, "cw_mac_key_seed_hex") else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "missing string field 'cw_mac_key_seed_hex'",
                        );
                    };
                    let Some(cw_mac_key_seed) = parse_hex_32(&seed_hex) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid 32-byte hex 'cw_mac_key_seed_hex'",
                        );
                    };
                    let Some(cert_hex) = parse_json_str(&req.body, "cert_hex") else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "missing string field 'cert_hex'",
                        );
                    };
                    let Some(cert_bytes) = decode_hex_bytes(&cert_hex) else {
                        return HttpResponse::err_json(400, "Bad Request", "invalid hex 'cert_hex'");
                    };
                    let cert = match crate::ots_session::SessionDelegationCert::from_bytes(&cert_bytes) {
                        Ok(c) => c,
                        Err(e) => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                &format!("invalid SessionDelegationCert: {e}"),
                            );
                        }
                    };
                    SessionRegisterPayload {
                        session_id,
                        cw_mac_key_seed,
                        cert,
                        p2p_auth: None,
                    }
                    .encode_core()
                };

                let payload = match SessionRegisterPayload::decode(&raw_bytes) {
                    Ok(p) => p,
                    Err(e) => {
                        let (code, text) = e.http_status();
                        return HttpResponse::err_json(code, text, &e.to_string());
                    }
                };

                let (newly_registered, account_id, max_spend_cap, expiry_epoch, replicate_plan) = {
                    let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    if guard.is_safety_or_kernel_frozen() {
                        let (code, text) = WaveError::SafetyFrozen.http_status();
                        return HttpResponse::err_json(code, text, &WaveError::SafetyFrozen.to_string());
                    }
                    if is_p2p {
                        let TestnetState {
                            hardened_mode,
                            ref mut wave_engine,
                            ref validator_auth_registry,
                            ..
                        } = *guard;
                        if let Err(e) = wave_engine.verify_inbound_p2p_auth(
                            hardened_mode,
                            &raw_bytes,
                            payload.p2p_auth,
                            true,
                            validator_auth_registry,
                        ) {
                            let (code, text) = e.http_status();
                            return HttpResponse::err_json(code, text, &e.to_string());
                        }
                    }
                    let cid = guard.chain_id;
                    let cur_epoch = guard.tokenomics.current_epoch();
                    let TestnetState {
                        ref mut wave_engine,
                        ref mut spent_leaf_registry,
                        ref uss_verifier_store,
                        ..
                    } = *guard;
                    let newly = match wave_engine.register_session(
                        &payload,
                        cid,
                        cur_epoch,
                        spent_leaf_registry,
                        uss_verifier_store,
                    ) {
                        Ok(v) => v,
                        Err(e) => {
                            let (code, text) = e.http_status();
                            return HttpResponse::err_json(code, text, &e.to_string());
                        }
                    };
                    let acct = payload.cert.header.owner_account_idx.unwrap_or(0);
                    let cap = payload.cert.header.max_spend_cap;
                    let exp = payload.cert.header.epoch_end;
                    let plan = if newly && !is_p2p {
                        guard.wave_engine.replicator().map(|rep| {
                            let wire_bytes = if let Some(key) = guard.wave_engine.p2p_key() {
                                let seq = guard.wave_engine.next_p2p_seq();
                                payload.encode_with_p2p_auth(
                                    guard.wave_engine.local_validator_id,
                                    seq,
                                    key,
                                )
                            } else {
                                payload.encode_core()
                            };
                            (rep, Arc::new(wire_bytes))
                        })
                    } else {
                        None
                    };
                    (newly, acct, cap, exp, plan)
                };

                if let Some((rep, bytes)) = replicate_plan {
                    rep.broadcast("/p2p/session", bytes);
                }

                HttpResponse::ok_json(format!(
                    "{{\"registered\":true,\"duplicate\":{},\"session_id\":{},\"account_id\":{},\"max_spend_cap\":{},\"expiry_epoch\":{}}}",
                    !newly_registered, payload.session_id, account_id, max_spend_cap, expiry_epoch,
                ))
            }

            ("POST", "/tx/wave") | ("POST", "/p2p/wave") => {
                let is_p2p = req.path == "/p2p/wave";
                let raw_bytes: &[u8] = if !req.raw_body.is_empty() {
                    &req.raw_body
                } else {
                    req.body.as_bytes()
                };

                // 1. Strict bounded binary decode BEFORE acquiring any state lock.
                let (wave, wave_hash) = match BinaryWave::decode(raw_bytes) {
                    Ok(pair) => pair,
                    Err(e) => {
                        let (code, text) = e.http_status();
                        return HttpResponse::err_json(code, text, &e.to_string());
                    }
                };

                // 2. Brief read/auth phase under state lock: check freeze, chain_id, P2P validator
                //    auth (mandatory in hardened mode), deduplication, and snapshot session keys.
                let (sessions_snap, cur_epoch) = {
                    let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    if guard.is_safety_or_kernel_frozen() {
                        let (code, text) = WaveError::SafetyFrozen.http_status();
                        return HttpResponse::err_json(code, text, &WaveError::SafetyFrozen.to_string());
                    }
                    if wave.chain_id != guard.chain_id {
                        let err = WaveError::ChainIdMismatch {
                            expected: guard.chain_id,
                            got: wave.chain_id,
                        };
                        let (code, text) = err.http_status();
                        return HttpResponse::err_json(code, text, &err.to_string());
                    }
                    if is_p2p {
                        let TestnetState {
                            hardened_mode,
                            ref mut wave_engine,
                            ref validator_auth_registry,
                            ..
                        } = *guard;
                        if let Err(e) = wave_engine.verify_inbound_p2p_auth(
                            hardened_mode,
                            raw_bytes,
                            wave.p2p_auth,
                            false,
                            validator_auth_registry,
                        ) {
                            let (code, text) = e.http_status();
                            return HttpResponse::err_json(code, text, &e.to_string());
                        }
                    }
                    if guard.wave_engine.is_duplicate_wave(wave.wave_id, &wave_hash) {
                        return HttpResponse::ok_json(format!(
                            "{{\"accepted\":true,\"duplicate\":true,\"wave_id\":{},\"wave_hash\":\"{}\",\"tx_count\":{},\"wave_height\":{},\"express_txs\":{},\"state_digest\":\"{}\"}}",
                            wave.wave_id,
                            hex_encode_32(&wave_hash),
                            wave.txs.len(),
                            guard.wave_engine.wave_height,
                            guard.express_txs,
                            hex_encode_32(&guard.wave_engine.canonical_state_digest()),
                        ));
                    }
                    let cur_epoch = guard.tokenomics.current_epoch();
                    let snap = match guard.wave_engine.snapshot_sessions_for_wave(&wave) {
                        Ok(s) => s,
                        Err(e) => {
                            let (code, text) = e.http_status();
                            return HttpResponse::err_json(code, text, &e.to_string());
                        }
                    };
                    (snap, cur_epoch)
                };

                // 3. OFF-LOCK multi-core AVX-512IFMA parallel verification of ALL per-tx CW-MACs!
                if let Err(e) = verify_wave_macs_parallel(&wave, &sessions_snap, cur_epoch) {
                    let (code, text) = e.http_status();
                    return HttpResponse::err_json(code, text, &e.to_string());
                }

                // 4. Atomic staged state validation + 1 group-commit WAL fsync + RAM apply.
                let (outcome, express_txs_now, replicate_plan) = {
                    let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    if guard.is_safety_or_kernel_frozen() {
                        let (code, text) = WaveError::SafetyFrozen.http_status();
                        return HttpResponse::err_json(code, text, &WaveError::SafetyFrozen.to_string());
                    }
                    let outcome = match guard.wave_engine.apply_verified_wave(
                        &wave,
                        wave_hash,
                        cur_epoch,
                    ) {
                        Ok(o) => o,
                        Err(e) => {
                            let (code, text) = e.http_status();
                            return HttpResponse::err_json(code, text, &e.to_string());
                        }
                    };
                    if !outcome.duplicate {
                        guard.express_txs = guard
                            .express_txs
                            .saturating_add(outcome.tx_count as u64);
                        guard.blocks_finalized = guard.blocks_finalized.saturating_add(1);
                    }
                    let express_now = guard.express_txs;
                    let plan = if !outcome.duplicate && !is_p2p {
                        guard.wave_engine.replicator().map(|rep| {
                            let wire_bytes = if let Some(key) = guard.wave_engine.p2p_key() {
                                let seq = guard.wave_engine.next_p2p_seq();
                                wave.encode_with_p2p_auth(
                                    guard.wave_engine.local_validator_id,
                                    seq,
                                    key,
                                )
                            } else {
                                wave.encode_core()
                            };
                            (rep, Arc::new(wire_bytes))
                        })
                    } else {
                        None
                    };
                    (outcome, express_now, plan)
                };

                // 5. Async pipelined broadcast over persistent keep-alive TCP peer pool (OFF lock).
                if let Some((rep, bytes)) = replicate_plan {
                    rep.broadcast("/p2p/wave", bytes);
                }

                HttpResponse::ok_json(format!(
                    "{{\"accepted\":true,\"duplicate\":{},\"wave_id\":{},\"wave_hash\":\"{}\",\"tx_count\":{},\"wave_height\":{},\"express_txs\":{},\"total_supply_vern\":{},\"total_burned_vern\":{},\"state_digest\":\"{}\"}}",
                    outcome.duplicate,
                    outcome.wave_id,
                    hex_encode_32(&outcome.wave_hash),
                    outcome.tx_count,
                    outcome.wave_height,
                    express_txs_now,
                    outcome.total_supply_vern,
                    outcome.total_burned_vern,
                    hex_encode_32(&outcome.state_digest),
                ))
            }

            _ => HttpResponse::err_json(
                404,
                "Not Found",
                &format!("unknown endpoint: {} {}", req.method, req.path),
            ),
        }
    }
}

/// Strict ASCII hex decoder without UTF-8 byte-index slicing (C-13, L-21).
/// Rejects odd lengths, empty strings, and any non-ASCII-hex byte cleanly without panicking.
fn decode_hex_bytes(s: &str) -> Option<Vec<u8>> {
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

// ============================================================================
// 6. Comprehensive End-to-End TCP/HTTP Unit Tests
// ============================================================================

#[cfg(all(test, not(feature = "mainnet")))]
mod tests {
    use super::*;
    use crate::pop_mining::{PopMiner, compute_pages_sha3_root};
    use crate::tokenomics::{DEFAULT_REQUIRED_BOND, MAX_SUPPLY};

    /// Send a raw HTTP/1.1 request over TCP and return `(status_code, raw_headers, body)`.
    fn send_raw_http(addr: SocketAddr, method: &str, path: &str, body: &str) -> (u16, String, String) {
        let mut stream = TcpStream::connect(addr).expect("failed to connect to TestnetServer");
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .expect("set read timeout");

        let req = if body.is_empty() {
            format!(
                "{method} {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
            )
        } else {
            format!(
                "{method} {path} HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            )
        };
        stream.write_all(req.as_bytes()).expect("write HTTP request");
        stream.flush().expect("flush HTTP request");

        let mut resp = Vec::new();
        stream.read_to_end(&mut resp).expect("read HTTP response");
        let resp_str = String::from_utf8(resp).expect("UTF-8 HTTP response");

        let (headers, resp_body) = resp_str
            .split_once("\r\n\r\n")
            .expect("HTTP response missing CRLFCRLF delimiter");
        let status_line = headers.lines().next().expect("missing status line");
        let status_code = status_line
            .split_whitespace()
            .nth(1)
            .expect("missing status code")
            .parse::<u16>()
            .expect("invalid status code");

        (status_code, headers.to_string(), resp_body.to_string())
    }

    /// Parse all `(pad_id, r, s)` key tuples returned by `POST /account/register` JSON response.
    fn parse_registered_keys(body: &str) -> Vec<(u64, u128, u128)> {
        let Some(start) = body.find("\"keys\":[") else {
            return Vec::new();
        };
        let rest = &body[start + "\"keys\":[".len()..];
        let Some(end) = rest.find(']') else {
            return Vec::new();
        };
        let inner = &rest[..end];
        let mut keys = Vec::new();
        let mut cursor = 0usize;
        while let Some(obj_start) = inner[cursor..].find('{') {
            let abs_start = cursor + obj_start;
            let Some(obj_end) = inner[abs_start..].find('}') else {
                break;
            };
            let obj = &inner[abs_start..=abs_start + obj_end];
            let pad_id = parse_json_u64(obj, "pad_id").expect("pad_id");
            let r = parse_hex_u128(&parse_json_str(obj, "r").expect("r")).expect("hex r");
            let s = parse_hex_u128(&parse_json_str(obj, "s").expect("s")).expect("hex s");
            keys.push((pad_id, r, s));
            cursor = abs_start + obj_end + 1;
        }
        keys
    }

    fn format_pop_commit_body(commit: &PopCommitment) -> String {
        let mut digests_json = String::from("[");
        for (i, d) in commit.page_digests.iter().enumerate() {
            if i > 0 {
                digests_json.push(',');
            }
            digests_json.push('"');
            digests_json.push_str(&hex_encode(d));
            digests_json.push('"');
        }
        digests_json.push(']');
        let mut beaver_digests_json = String::from("[");
        for (i, d) in commit.beaver_triple_digests.iter().enumerate() {
            if i > 0 {
                beaver_digests_json.push(',');
            }
            beaver_digests_json.push('"');
            beaver_digests_json.push_str(&hex_encode(d));
            beaver_digests_json.push('"');
        }
        beaver_digests_json.push(']');
        format!(
            "{{\"validator_id\":{},\"epoch\":{},\"pad_pages_mined\":{},\"beaver_triples_mined\":{},\"page_digests\":{},\"batch_commitment\":\"{}\",\"beaver_triple_digests\":{},\"beaver_commitment\":\"{}\"}}",
            commit.validator_id,
            commit.epoch,
            commit.pad_pages_mined,
            commit.beaver_triples_mined,
            digests_json,
            hex_encode(&commit.batch_commitment),
            beaver_digests_json,
            hex_encode(&commit.beaver_commitment),
        )
    }

    fn parse_challenge_only(
        validator_id: u64,
        commit_resp: &str,
    ) -> (u64, u128, u64, PopChallenge, u64) {
        // C-12 invariant: /pop/commit MUST NEVER leak peer_key_r or peer_key_s even in dev mode!
        assert!(
            !commit_resp.contains("\"peer_key_r\"") && !commit_resp.contains("\"peer_key_s\""),
            "/pop/commit leaked counterparty peer_key: {commit_resp}"
        );
        assert!(
            commit_resp.contains("\"peer_key_redacted\":true"),
            "/pop/commit missing peer_key_redacted flag: {commit_resp}"
        );
        let epoch = parse_json_u64(commit_resp, "epoch").expect("epoch");
        let beacon_gamma =
            parse_hex_u128(&parse_json_str(commit_resp, "beacon_gamma").expect("beacon_gamma"))
                .expect("gamma hex");
        let expected_counterparty =
            parse_json_u64(commit_resp, "expected_counterparty").expect("expected_counterparty");
        let challenge_r =
            parse_hex_u128(&parse_json_str(commit_resp, "challenge_r").expect("challenge_r"))
                .expect("challenge_r hex");
        let sample_mask_s =
            parse_hex_u128(&parse_json_str(commit_resp, "sample_mask_s").expect("sample_mask_s"))
                .expect("sample_mask_s hex");
        let batch_mask_s =
            parse_hex_u128(&parse_json_str(commit_resp, "batch_mask_s").expect("batch_mask_s"))
                .expect("batch_mask_s hex");
        let slots_mask_s =
            parse_hex_u128(&parse_json_str(commit_resp, "slots_mask_s").expect("slots_mask_s"))
                .expect("slots_mask_s hex");
        let pad_slot_indices: Vec<usize> = parse_json_u64_array(commit_resp, "pad_slot_indices", 64)
            .expect("pad_slot_indices")
            .into_iter()
            .map(|v| v as usize)
            .collect();
        let beaver_slot_index =
            parse_json_u64(commit_resp, "beaver_slot_index").expect("beaver_slot_index") as usize;
        let net_diff = parse_json_u64(commit_resp, "network_difficulty").expect("network_difficulty");
        let challenge = PopChallenge {
            validator_id,
            epoch,
            challenge_r,
            sample_mask_s,
            batch_mask_s,
            slots_mask_s,
            pad_slot_indices,
            beaver_slot_index,
        };
        (epoch, beacon_gamma, expected_counterparty, challenge, net_diff)
    }

    fn request_devnet_cosign(
        state: &Arc<Mutex<TestnetState>>,
        validator_id: u64,
        epoch: u64,
        batch: &crate::pop_mining::MinedPadBatch,
    ) -> BilateralDeliveryReceipt {
        let mut pages_json = String::from("[");
        for (i, page) in batch.pad_pages.iter().enumerate() {
            if i > 0 {
                pages_json.push(',');
            }
            pages_json.push('"');
            pages_json.push_str(&hex_encode(page));
            pages_json.push('"');
        }
        pages_json.push(']');
        let mut triples_json = String::from("[");
        for (i, t) in batch.beaver_triples.iter().enumerate() {
            if i > 0 {
                triples_json.push(',');
            }
            let mut raw = [0u8; 48];
            raw[0..16].copy_from_slice(&t.a.to_le_bytes());
            raw[16..32].copy_from_slice(&t.b.to_le_bytes());
            raw[32..48].copy_from_slice(&t.c.to_le_bytes());
            triples_json.push('"');
            triples_json.push_str(&hex_encode(&raw));
            triples_json.push('"');
        }
        triples_json.push(']');
        let body = format!(
            "{{\"validator_id\":{},\"epoch\":{},\"pad_pages_hex\":{},\"beaver_triples_hex\":{},\"qber_bits\":{},\"sifted_bits\":{},\"signal_yield_bits\":{},\"decoy_yield_bits\":{},\"vacuum_yield_bits\":{},\"decoy_ratio_bits\":{},\"y1_bits\":{}}}",
            validator_id,
            epoch,
            pages_json,
            triples_json,
            batch.qkd_telemetry.qber.to_bits(),
            batch.qkd_telemetry.sifted_bits,
            batch.qkd_telemetry.signal_yield.to_bits(),
            batch.qkd_telemetry.decoy_yield.to_bits(),
            batch.qkd_telemetry.vacuum_yield.to_bits(),
            batch.qkd_telemetry.decoy_yield_ratio.to_bits(),
            batch.qkd_telemetry.single_photon_yield_lower_bound.to_bits(),
        );
        let resp = TestnetServer::route_request(state, &HttpRequest::post_json("/pop/cosign", body));
        assert_eq!(resp.status_code, 200, "devnet /pop/cosign failed: {}", resp.body);
        let counterparty_id = parse_json_u64(&resp.body, "counterparty_id").expect("counterparty_id");
        let pages_commitment_root = parse_hex_32(
            &parse_json_str(&resp.body, "pages_commitment_root").expect("pages_commitment_root"),
        )
        .expect("pages_commitment_root hex");
        let beaver_commitment_root = parse_hex_32(
            &parse_json_str(&resp.body, "beaver_commitment_root").expect("beaver_commitment_root"),
        )
        .expect("beaver_commitment_root hex");
        let counterparty_mac = parse_hex_16(
            &parse_json_str(&resp.body, "counterparty_mac").expect("counterparty_mac"),
        )
        .expect("mac hex");
        BilateralDeliveryReceipt {
            provider_id: validator_id,
            counterparty_id,
            epoch,
            pad_pages_delivered: batch.pad_pages.len(),
            beaver_triples_delivered: batch.beaver_triples.len(),
            pages_commitment_root,
            beaver_commitment_root,
            observed_qkd: batch.qkd_telemetry,
            counterparty_mac,
        }
    }

    fn format_pop_submit_body_opt_nonce(
        proof: &PopProof,
        receipt: &BilateralDeliveryReceipt,
        difficulty_nonce: Option<u64>,
    ) -> String {
        let mut samples_json = String::from("[");
        for (i, (_, sample)) in proof.audited_pad_samples.iter().enumerate() {
            if i > 0 {
                samples_json.push(',');
            }
            samples_json.push('"');
            samples_json.push_str(&hex_encode(sample));
            samples_json.push('"');
        }
        samples_json.push(']');

        let mut digests_json = String::from("[");
        for (i, &d) in proof.page_digests.iter().enumerate() {
            if i > 0 {
                digests_json.push(',');
            }
            digests_json.push_str(&format!("\"0x{:032x}\"", d));
        }
        digests_json.push(']');

        let nonce_part = match difficulty_nonce {
            Some(n) => format!(",\"difficulty_nonce\":{n}"),
            None => String::new(),
        };

        format!(
            concat!(
                "{{",
                "\"validator_id\":{},",
                "\"epoch\":{},",
                "\"audited_pad_index\":{},",
                "\"audited_triple_index\":{},",
                "\"audited_pad_samples\":{},",
                "\"sacrificed_a\":\"0x{:032x}\",",
                "\"sacrificed_b\":\"0x{:032x}\",",
                "\"sacrificed_c\":\"0x{:032x}\",",
                "\"page_digests\":{},",
                "\"batch_commitment\":\"{}\",",
                "\"sample_commitment_tag\":\"{}\",",
                "\"challenged_slots_tag\":\"{}\",",
                "\"qber_bits\":{},",
                "\"sifted_bits\":{},",
                "\"signal_yield_bits\":{},",
                "\"decoy_yield_bits\":{},",
                "\"vacuum_yield_bits\":{},",
                "\"decoy_ratio_bits\":{},",
                "\"y1_bits\":{},",
                "\"counterparty_id\":{},",
                "\"pages_commitment_root\":\"{}\",",
                "\"beaver_commitment_root\":\"{}\",",
                "\"counterparty_mac\":\"{}\"{}",
                "}}"
            ),
            proof.validator_id,
            proof.epoch,
            proof.audited_pad_index,
            proof.audited_triple_index,
            samples_json,
            proof.sacrificed_triple.a,
            proof.sacrificed_triple.b,
            proof.sacrificed_triple.c,
            digests_json,
            hex_encode(&proof.batch_commitment),
            hex_encode(&proof.sample_commitment_tag),
            hex_encode(&proof.challenged_slots_tag),
            proof.qkd_telemetry.qber.to_bits(),
            proof.qkd_telemetry.sifted_bits,
            proof.qkd_telemetry.signal_yield.to_bits(),
            proof.qkd_telemetry.decoy_yield.to_bits(),
            proof.qkd_telemetry.vacuum_yield.to_bits(),
            proof.qkd_telemetry.decoy_yield_ratio.to_bits(),
            proof.qkd_telemetry.single_photon_yield_lower_bound.to_bits(),
            receipt.counterparty_id,
            hex_encode(&receipt.pages_commitment_root),
            hex_encode(&receipt.beaver_commitment_root),
            hex_encode(&receipt.counterparty_mac),
            nonce_part,
        )
    }

    fn format_pop_submit_body(proof: &PopProof, receipt: &BilateralDeliveryReceipt) -> String {
        format_pop_submit_body_opt_nonce(proof, receipt, None)
    }

    fn sign_pop_commit_body(commit: &PopCommitment, key: &HashOtsValidatorKey) -> String {
        let base = format_pop_commit_body(commit);
        let msg = pop_http_commit_sign_bytes(
            commit.validator_id,
            commit.epoch,
            commit.pad_pages_mined,
            commit.beaver_triples_mined,
            &commit.page_digests,
            &commit.batch_commitment,
            &commit.beaver_triple_digests,
            &commit.beaver_commitment,
        );
        let sig_hex = hex_encode(&key.sign_message(&msg).ots_sig_bytes);
        format!("{},\"validator_sig_hex\":\"{}\"}}", &base[..base.len() - 1], sig_hex)
    }

    fn sign_pop_submit_body(
        proof: &PopProof,
        receipt: &BilateralDeliveryReceipt,
        payout_str: &str,
        difficulty_nonce: Option<u64>,
        key: &HashOtsValidatorKey,
    ) -> String {
        sign_pop_submit_body_with_provenance(proof, receipt, payout_str, difficulty_nonce, None, key)
    }

    fn sign_pop_submit_body_with_provenance(
        proof: &PopProof,
        receipt: &BilateralDeliveryReceipt,
        payout_str: &str,
        difficulty_nonce: Option<u64>,
        provenance: Option<(&str, PopTransportProvenance)>,
        key: &HashOtsValidatorKey,
    ) -> String {
        let mut body = format_pop_submit_body_opt_nonce(proof, receipt, difficulty_nonce);
        body.pop(); // strip trailing '}'
        if !payout_str.is_empty() {
            body.push_str(&format!(",\"payout_address\":\"{payout_str}\""));
        }
        if let Some((prov_str, _)) = provenance {
            body.push_str(&format!(",\"provenance\":\"{prov_str}\""));
        }
        let raw_samples: Vec<Vec<u8>> = proof
            .audited_pad_samples
            .iter()
            .map(|(_, s)| s.clone())
            .collect();
        let msg = pop_http_submit_sign_bytes(
            proof.validator_id,
            proof.epoch,
            proof.pad_pages_mined,
            proof.beaver_triples_mined,
            proof.audited_pad_index as u64,
            proof.audited_triple_index as u64,
            &raw_samples,
            proof.sacrificed_triple.a,
            proof.sacrificed_triple.b,
            proof.sacrificed_triple.c,
            &proof.page_digests,
            &proof.batch_commitment,
            &proof.sample_commitment_tag,
            &proof.challenged_slots_tag,
            proof.qkd_telemetry.qber.to_bits(),
            proof.qkd_telemetry.sifted_bits as u64,
            proof.qkd_telemetry.signal_yield.to_bits(),
            proof.qkd_telemetry.decoy_yield.to_bits(),
            proof.qkd_telemetry.vacuum_yield.to_bits(),
            proof.qkd_telemetry.decoy_yield_ratio.to_bits(),
            proof.qkd_telemetry.single_photon_yield_lower_bound.to_bits(),
            receipt.counterparty_id,
            &receipt.pages_commitment_root,
            &receipt.beaver_commitment_root,
            &receipt.counterparty_mac,
            proof.blocks_finalized,
            proof.pss_refreshes_completed,
            payout_str,
            difficulty_nonce,
            provenance.map(|(_, p)| pop_provenance_wire_tag(p)),
        );
        let sig_hex = hex_encode(&key.sign_message(&msg).ots_sig_bytes);
        body.push_str(&format!(",\"validator_sig_hex\":\"{sig_hex}\"}}"));
        body
    }

    #[test]
    fn test_flat_json_helpers() {
        let j = r#"{"account_id": 2, "id": 99, "label": "vernam\"node", "express": 1000}"#;
        assert_eq!(parse_json_u64(j, "account_id"), Some(2));
        assert_eq!(parse_json_u64(j, "id"), Some(99));
        assert_eq!(parse_json_u64(j, "express"), Some(1000));
        assert_eq!(parse_json_u64(j, "missing"), None);
        assert_eq!(parse_json_str(j, "label").as_deref(), Some("vernam\"node"));
        assert_eq!(parse_json_str(j, "account_id"), None);
    }

    #[test]
    fn test_live_testnet_server_full_http_lifecycle() {
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let server = TestnetServer::bind(config).expect("bind TestnetServer on ephemeral port");
        let addr = server.local_addr().expect("local_addr");
        let state_handle = server.state();

        // Total HTTP requests sent in this end-to-end test: 20.
        let handle = thread::spawn(move || {
            server.serve_n_requests(20);
        });

        // 1. GET /health
        let (code, headers, body) = send_raw_http(addr, "GET", "/health", "");
        assert_eq!(code, 200);
        assert!(headers.contains("X-Content-Type-Options: nosniff"));
        assert!(!headers.contains("Access-Control-Allow-Origin: *"));
        assert_eq!(
            body,
            concat!(
                r#"{"status":"ok","network":"vernam-vrnm-testnet","version":""#,
                env!("CARGO_PKG_VERSION"),
                r#""}"#
            )
        );

        // 2. GET / (Dark-mode interactive explorer HTML)
        let (code, headers, body) = send_raw_http(addr, "GET", "/", "");
        assert_eq!(code, 200);
        assert!(headers.contains("text/html"));
        assert!(body.contains("Vernam (VRNM) Live Testnet Explorer"));
        assert!(body.contains("/tx/shielded"));

        // 3. POST /account/register for account 1 (4 one-time CW-MAC keys) and account 2 (4 keys)
        let (code, _, body) = send_raw_http(
            addr,
            "POST",
            "/account/register",
            r#"{"account_id":1,"count":4}"#,
        );
        assert_eq!(code, 200, "register acct 1 failed: {body}");
        let acct1_keys = parse_registered_keys(&body);
        assert_eq!(acct1_keys.len(), 4);

        // 4. Duplicate unauthenticated registration on account 1 MUST return 409 Conflict
        let (code, _, _) = send_raw_http(
            addr,
            "POST",
            "/account/register",
            r#"{"account_id":1,"count":2}"#,
        );
        assert_eq!(code, 409);

        // 5. Register account 2
        let (code, _, body) = send_raw_http(
            addr,
            "POST",
            "/account/register",
            r#"{"account_id":2,"count":4}"#,
        );
        assert_eq!(code, 200, "register acct 2 failed: {body}");
        let acct2_keys = parse_registered_keys(&body);
        assert_eq!(acct2_keys.len(), 4);

        // 6. POST /faucet for account 1 (300,000 express across 3 faucet calls + 500 shielded)
        //    to cover real Express (10,000 vern) + Shielded (250,000 vern) sender fees (H-34).
        let (code, _, body) = send_raw_http(
            addr,
            "POST",
            "/faucet",
            r#"{"account_id":1,"express":100000,"shielded":500}"#,
        );
        assert_eq!(code, 200, "faucet failed: {body}");
        assert_eq!(parse_json_u64(&body, "account_id"), Some(1));
        assert_eq!(parse_json_u64(&body, "express_balance"), Some(100_000));
        // M-15: POST /faucet MUST redact shielded_balance!
        assert_eq!(
            parse_json_str(&body, "shielded_balance").as_deref(),
            Some("REDACTED")
        );
        assert_eq!(parse_json_u64(&body, "block_height"), Some(1));
        assert_eq!(
            parse_json_u64(&body, "faucet_treasury_remaining_vern"),
            Some(GENESIS_FAUCET_TREASURY_VERN - 100_500)
        );
        let (code, _, body) = send_raw_http(
            addr,
            "POST",
            "/faucet",
            r#"{"account_id":1,"express":100000,"shielded":0}"#,
        );
        assert_eq!(code, 200, "faucet #2 failed: {body}");
        let (code, _, body) = send_raw_http(
            addr,
            "POST",
            "/faucet",
            r#"{"account_id":1,"express":100000,"shielded":0}"#,
        );
        assert_eq!(code, 200, "faucet #3 failed: {body}");

        // 7. Unauthenticated POST /tx/express MUST return 401 Unauthorized (zero coins moved)
        let (code, _, _) = send_raw_http(
            addr,
            "POST",
            "/tx/express",
            r#"{"sender":1,"recipient":2,"amount":50}"#,
        );
        assert_eq!(code, 401);

        // 8. Authenticated POST /tx/express (1 -> 2, amount 50 + 10,000 vern fee debited from sender)
        let (pid1, r1, s1) = acct1_keys[0];
        let tag_exp = compute_account_auth_tag(AUTH_DOMAIN_EXPRESS, 1, 2, 50, 0, pid1, r1, s1);
        let express_body = format!(
            "{{\"sender\":1,\"recipient\":2,\"amount\":50,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
            pid1,
            hex_encode(&tag_exp)
        );
        let (code, _, body) = send_raw_http(addr, "POST", "/tx/express", &express_body);
        assert_eq!(code, 200, "express tx failed: {body}");
        assert_eq!(parse_json_str(&body, "status").as_deref(), Some("finalized"));
        assert_eq!(parse_json_u64(&body, "block_height"), Some(4));
        assert_eq!(parse_json_u64(&body, "sender_balance"), Some(300_000 - 50 - 10_000));
        assert_eq!(parse_json_u64(&body, "recipient_balance"), Some(50));
        assert_eq!(parse_json_u64(&body, "burned_vern"), Some(2_000));

        // 9. Replaying the exact same POST /tx/express body MUST return 401 Unauthorized (key burned!)
        let (code, _, _) = send_raw_http(addr, "POST", "/tx/express", &express_body);
        assert_eq!(code, 401);

        // 10. Authenticated POST /tx/shielded (sender 1 -> bucket 0, slot 2 [= account 2], amount 25)
        let (pid2, r2, s2) = acct1_keys[1];
        let tag_sh = compute_account_auth_tag(AUTH_DOMAIN_SHIELDED, 1, 0, 2, 25, pid2, r2, s2);
        let shielded_body = format!(
            "{{\"sender\":1,\"recipient_bucket\":0,\"recipient_slot\":2,\"amount\":25,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
            pid2,
            hex_encode(&tag_sh)
        );
        let (code, _, body) = send_raw_http(addr, "POST", "/tx/shielded", &shielded_body);
        assert_eq!(code, 200, "shielded tx failed: {body}");
        assert_eq!(parse_json_str(&body, "status").as_deref(), Some("settled"));
        assert_eq!(parse_json_u64(&body, "triples_consumed"), Some(132));
        assert_eq!(parse_json_u64(&body, "burned_vern"), Some(50_000));

        // 11. Public GET /balance/2 MUST redact shielded_balance & NEVER leak Shamir shares!
        let (code, _, body) = send_raw_http(addr, "GET", "/balance/2", "");
        assert_eq!(code, 200, "balance/2 failed: {body}");
        assert_eq!(parse_json_u64(&body, "account_id"), Some(2));
        assert_eq!(parse_json_u64(&body, "express_balance"), Some(50));
        assert_eq!(
            parse_json_str(&body, "shielded_balance").as_deref(),
            Some("REDACTED")
        );
        assert!(body.contains("\"shares_redacted\":true"));
        assert!(!body.contains("v0_shamir_share"));
        assert!(!body.contains("v1_shamir_share"));
        assert!(!body.contains("v2_shamir_share"));
        assert!(!body.contains("v3_shamir_share"));
        assert_eq!(parse_json_u64(&body, "epoch"), Some(1));

        // 12. Owner-authenticated POST /balance/private returns shielded_balance (25) without shares
        let (v0_before, v1_before) = {
            let g = state_handle.lock().unwrap();
            let snap = g.account_balance(2).unwrap();
            (snap.v0_shamir_share, snap.v1_shamir_share)
        };
        let (bpid1, br1, bs1) = acct2_keys[0];
        let tag_bal1 = compute_account_auth_tag(AUTH_DOMAIN_BALANCE, 2, 0, 0, 0, bpid1, br1, bs1);
        let (code, _, body) = send_raw_http(
            addr,
            "POST",
            "/balance/private",
            &format!(
                "{{\"account_id\":2,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
                bpid1,
                hex_encode(&tag_bal1)
            ),
        );
        assert_eq!(code, 200, "private balance failed: {body}");
        assert_eq!(parse_json_u64(&body, "express_balance"), Some(50));
        assert_eq!(parse_json_u64(&body, "shielded_balance"), Some(25));
        assert_eq!(parse_json_u64(&body, "epoch"), Some(1));
        assert!(body.contains("\"shares_redacted\":true"));
        assert!(!body.contains("v0_shamir_share"));

        // 13. POST /epoch/refresh (PSS refresh + PoP epoch settlement + live BB84 check)
        let (code, _, body) = send_raw_http(addr, "POST", "/epoch/refresh", "{}");
        assert_eq!(code, 200, "epoch refresh failed: {body}");
        assert_eq!(parse_json_str(&body, "status").as_deref(), Some("refreshed"));
        assert_eq!(parse_json_u64(&body, "pss_epoch"), Some(2));
        assert_eq!(parse_json_u64(&body, "settled_tokenomics_epoch"), Some(0));
        assert!(parse_json_u64(&body, "subsidy_minted_vern").unwrap() > 0);
        assert_eq!(parse_json_u64(&body, "total_burned_vern"), Some(52_000));

        // 14. POST /balance/private after PSS refresh - balances invariant, internal Shamir shares rotated!
        let (bpid2, br2, bs2) = acct2_keys[1];
        let tag_bal2 = compute_account_auth_tag(AUTH_DOMAIN_BALANCE, 2, 0, 0, 0, bpid2, br2, bs2);
        let (code, _, body) = send_raw_http(
            addr,
            "POST",
            "/balance/private",
            &format!(
                "{{\"account_id\":2,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
                bpid2,
                hex_encode(&tag_bal2)
            ),
        );
        assert_eq!(code, 200);
        assert_eq!(parse_json_u64(&body, "express_balance"), Some(50));
        assert_eq!(parse_json_u64(&body, "shielded_balance"), Some(25));
        assert_eq!(parse_json_u64(&body, "epoch"), Some(2));
        let (v0_after, v1_after) = {
            let g = state_handle.lock().unwrap();
            let snap = g.account_balance(2).unwrap();
            (snap.v0_shamir_share, snap.v1_shamir_share)
        };
        assert_ne!(v0_before, v0_after, "PSS must rotate V0's Shamir share");
        assert_ne!(v1_before, v1_after, "PSS must rotate V1's Shamir share");

        // 15. GET /status: verify aggregated telemetry across all engines
        // (HIGH-08: 3 faucets + 1 express + 1 shielded BFT fee block = 5 finalized BFT blocks)
        let (code, _, body) = send_raw_http(addr, "GET", "/status", "");
        assert_eq!(code, 200, "status failed: {body}");
        assert_eq!(parse_json_u64(&body, "blocks_finalized"), Some(5));
        assert_eq!(parse_json_u64(&body, "express_txs"), Some(1));
        assert_eq!(parse_json_u64(&body, "shielded_txs"), Some(1));
        assert_eq!(parse_json_u64(&body, "pss_epoch"), Some(2));
        assert_eq!(parse_json_u64(&body, "total_burned_vern"), Some(52_000));
        assert_eq!(parse_json_u64(&body, "active_validators"), Some(4));
        assert_eq!(parse_json_u64(&body, "verified_humans"), Some(4));
        assert_eq!(
            parse_json_u64(&body, "faucet_treasury_remaining_vern"),
            Some(GENESIS_FAUCET_TREASURY_VERN - 300_500)
        );
        assert!(body.contains("recent_events"));

        // 16. Authenticated overdraft returns clean 400 Bad Request
        let (bpid3, br3, bs3) = acct2_keys[2];
        let tag_overdraft =
            compute_account_auth_tag(AUTH_DOMAIN_EXPRESS, 2, 1, 999999, 0, bpid3, br3, bs3);
        let (code, _, body) = send_raw_http(
            addr,
            "POST",
            "/tx/express",
            &format!(
                "{{\"sender\":2,\"recipient\":1,\"amount\":999999,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
                bpid3,
                hex_encode(&tag_overdraft)
            ),
        );
        assert_eq!(code, 400);
        assert!(body.contains("insufficient express balance"));

        // 17. POST /pop/mine disabled theater returns 400 Bad Request
        let (code, _, body) = send_raw_http(addr, "POST", "/pop/mine", "{}");
        assert_eq!(code, 400);
        assert!(body.contains("server-side self-mining disabled"));

        // 18. Clean 404 error on unknown route
        let (code, _, body) = send_raw_http(addr, "GET", "/does-not-exist", "");
        assert_eq!(code, 404);
        assert!(body.contains("unknown endpoint"));

        handle.join().expect("server thread exited cleanly");
    }

    #[test]
    fn test_faucet_account_zero_beaver_auto_refill_and_event_ring_cap() {
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let mut state = TestnetState::new(config).expect("init TestnetState");

        // Account 0 must work via Treasury u32::MAX -> 0 BFT transfer without self-transfer error.
        let f0 = state.faucet(0, 100_000, 1000).expect("faucet account 0");
        assert_eq!(f0.express_balance, 100_000);
        assert_eq!(f0.shielded_balance, 1000);
        assert_eq!(f0.block_height, Some(1));
        assert_eq!(
            state.faucet_treasury_remaining_vern,
            GENESIS_FAUCET_TREASURY_VERN - 101_000
        );
        // Fund enough Express balance for 10 shielded transfer fees (10 * 250,000 = 2,500,000 vern).
        for _ in 0..24 {
            state.faucet(0, 100_000, 0).expect("fund shielded gas");
        }

        // Run 10 shielded transfers (10 * 132 = 1320 triples > INITIAL_BEAVER_POOL_SIZE 512,
        // with C-09 / HIGH-10 Beaver sacrifice doubling) to prove automatic BeaverPool
        // replenishment and exact balance conservation.
        let expected_triples = state.shielded_ledger.triples_per_transfer();
        assert_eq!(expected_triples, 132);
        for _ in 0..10 {
            let rcpt = state
                .shielded_transfer(0, 1, 3, 10)
                .expect("shielded transfer with auto-refill");
            assert_eq!(rcpt.triples_consumed, expected_triples);
        }
        assert_eq!(state.shielded_txs, 10);
        assert_eq!(state.account_balance(0).unwrap().express_balance, 0);
        assert_eq!(state.account_balance(0).unwrap().shielded_balance, 900);
        // Bucket 1, slot 3 == account 1 * 16 + 3 = 19.
        assert_eq!(state.account_balance(19).unwrap().shielded_balance, 100);

        // Push extra events to ensure recent_events ring buffer stays strictly capped at 20.
        for i in 0..25 {
            state.push_event(format!("EVENT #{i}"));
        }
        assert_eq!(state.recent_events.len(), MAX_RECENT_EVENTS);
        assert_eq!(state.recent_events.last().unwrap(), "EVENT #24");

        // Tokenomics accounting invariants must hold to the exact vern.
        state
            .tokenomics
            .check_invariants()
            .expect("tokenomics invariants hold");
    }

    #[test]
    fn test_cors_options_preflight() {
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let server = TestnetServer::bind(config).expect("bind server");
        let addr = server.local_addr().expect("local_addr");
        let handle = thread::spawn(move || server.serve_n_requests(1));

        let (code, headers, body) = send_raw_http(addr, "OPTIONS", "/tx/express", "");
        assert_eq!(code, 204);
        assert!(headers.contains("X-Content-Type-Options: nosniff"));
        assert!(!headers.contains("Access-Control-Allow-Origin: *"));
        assert!(body.is_empty());

        handle.join().expect("server thread exited cleanly");
    }

    #[test]
    fn test_testnet_server_faucet_caps_peer_caps_and_pop_mine_disabled() {
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let state = Arc::new(Mutex::new(TestnetState::new(config).expect("init state")));

        // Faucet caps enforce MAX_FAUCET_EXPRESS and MAX_FAUCET_SHIELDED.
        {
            let mut g = state.lock().unwrap();
            assert!(g.faucet(1, MAX_FAUCET_EXPRESS + 1, 0).is_err());
            assert!(g.faucet(1, 0, MAX_FAUCET_SHIELDED + 1).is_err());
            assert!(g.faucet(1, MAX_FAUCET_EXPRESS, MAX_FAUCET_SHIELDED).is_ok());
        }

        // /p2p/announce rejects oversized peer addr (> 128 chars) and caps external_peers at 64.
        let long_addr = format!("{}:8080", "a".repeat(130));
        let resp_long = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/p2p/announce", format!("{{\"addr\":\"{long_addr}\",\"node_id\":1}}")),
        );
        assert_eq!(resp_long.status_code, 400);

        for i in 0..MAX_EXTERNAL_PEERS {
            let subnet = i / MAX_PEERS_PER_SUBNET;
            let host_octet = (i % MAX_PEERS_PER_SUBNET) + 1;
            let resp = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/p2p/announce",
                    format!(
                        "{{\"addr\":\"10.0.{subnet}.{host_octet}:{}\",\"node_id\":{i}}}",
                        9000 + i
                    ),
                ),
            );
            assert_eq!(resp.status_code, 200, "peer {i} rejected: {}", resp.body);
        }
        let resp_overflow = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/p2p/announce", "{\"addr\":\"10.0.99.1:9999\",\"node_id\":999}"),
        );
        assert_eq!(resp_overflow.status_code, 400);

        // /pop/mine server-side self-mining theater is strictly disabled -> 400 Bad Request.
        let resp_pop = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/mine", "{}"),
        );
        assert_eq!(resp_pop.status_code, 400);
        assert!(resp_pop.body.contains("server-side self-mining disabled"));
        assert!(resp_pop.body.contains("POST /pop/commit"));
        assert!(resp_pop.body.contains("POST /pop/submit"));
    }

    #[test]
    fn test_dealbreaker1_mandatory_cw_mac_auth_refill_and_anti_theft() {
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let state = Arc::new(Mutex::new(TestnetState::new(config).expect("init state")));

        // 1. Unregistered account: express, shielded, and private balance MUST return 401.
        for (path, body) in [
            (
                "/tx/express",
                r#"{"sender":5,"recipient":6,"amount":100,"auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#,
            ),
            (
                "/tx/shielded",
                r#"{"sender":5,"recipient_bucket":0,"recipient_slot":6,"amount":100,"auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#,
            ),
            (
                "/balance/private",
                r#"{"account_id":5,"auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#,
            ),
        ] {
            let resp = TestnetServer::route_request(&state, &HttpRequest::post_json(path, body));
            assert_eq!(resp.status_code, 401, "{path} must reject unregistered account");
        }

        // 2. Client-supplied key registration succeeds for fresh unregistered account 5 (before funding).
        let r_client = random_nonzero_field_elem();
        let s_client = random_field_elem();
        let reg_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/account/register",
                format!(
                    "{{\"account_id\":5,\"pad_id\":100,\"r\":\"0x{:032x}\",\"s\":\"0x{:032x}\"}}",
                    r_client, s_client
                ),
            ),
        );
        assert_eq!(reg_resp.status_code, 200, "explicit register failed: {}", reg_resp.body);

        // Fund account 5 with Express (300,000 for fees) + Shielded (2,000) after registration.
        {
            let mut g = state.lock().unwrap();
            g.faucet(5, 100_000, 2_000).unwrap();
            g.faucet(5, 100_000, 0).unwrap();
            g.faucet(5, 100_000, 0).unwrap();
        }
        assert_eq!(state.lock().unwrap().account_balance(5).unwrap().express_balance, 300_000);
        assert_eq!(state.lock().unwrap().account_balance(5).unwrap().shielded_balance, 2_000);

        // 3. Re-registering account 5 without auth -> 409 Conflict.
        let conflict = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/account/register", r#"{"account_id":5,"count":2}"#),
        );
        assert_eq!(conflict.status_code, 409);

        // 4. Forged tag & parameter tampering -> 401 Unauthorized (zero coins moved, key NOT burned by thief).
        let valid_tag_for_100 =
            compute_account_auth_tag(AUTH_DOMAIN_EXPRESS, 5, 6, 100, 0, 100, r_client, s_client);
        let mut forged = valid_tag_for_100;
        forged[0] ^= 0x01;
        let forged_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/tx/express",
                format!(
                    "{{\"sender\":5,\"recipient\":6,\"amount\":100,\"auth_pad_id\":100,\"auth_tag\":\"{}\"}}",
                    hex_encode(&forged)
                ),
            ),
        );
        assert_eq!(forged_resp.status_code, 401);

        // Tampering amount 100 -> 5000 with tag signed for 100 -> 401 Unauthorized.
        let tampered_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/tx/express",
                format!(
                    "{{\"sender\":5,\"recipient\":6,\"amount\":5000,\"auth_pad_id\":100,\"auth_tag\":\"{}\"}}",
                    hex_encode(&valid_tag_for_100)
                ),
            ),
        );
        assert_eq!(tampered_resp.status_code, 401);

        // Cross-domain replay: trying to use an EXPRESS tag on /balance/private -> 401.
        let cross_dom = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/balance/private",
                format!(
                    "{{\"account_id\":5,\"auth_pad_id\":100,\"auth_tag\":\"{}\"}}",
                    hex_encode(&valid_tag_for_100)
                ),
            ),
        );
        assert_eq!(cross_dom.status_code, 401);
        assert_eq!(state.lock().unwrap().account_balance(5).unwrap().express_balance, 300_000);

        // 5. Authenticated key refill using pad_id 100 (AUTH_DOMAIN_REGISTER, arg1 = count = 4).
        let refill_tag =
            compute_account_auth_tag(AUTH_DOMAIN_REGISTER, 5, 4, 0, 0, 100, r_client, s_client);
        let refill_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/account/register",
                format!(
                    "{{\"account_id\":5,\"count\":4,\"auth_pad_id\":100,\"auth_tag\":\"{}\"}}",
                    hex_encode(&refill_tag)
                ),
            ),
        );
        assert_eq!(refill_resp.status_code, 200, "refill failed: {}", refill_resp.body);
        assert!(state.lock().unwrap().auth_keys.is_pad_burned(5, 100));
        let refilled = parse_registered_keys(&refill_resp.body);
        assert_eq!(refilled.len(), 4);

        // 6. Reusing burned pad_id 100 MUST fail with 401 Unauthorized.
        let replay_100 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/tx/express",
                format!(
                    "{{\"sender\":5,\"recipient\":6,\"amount\":100,\"auth_pad_id\":100,\"auth_tag\":\"{}\"}}",
                    hex_encode(&valid_tag_for_100)
                ),
            ),
        );
        assert_eq!(replay_100.status_code, 401);

        // 7. Use one of the refilled keys for a valid shielded transfer (5 -> bucket 0 slot 6, amount 400).
        let (spid, sr, ss) = refilled[0];
        let sh_tag = compute_account_auth_tag(AUTH_DOMAIN_SHIELDED, 5, 0, 6, 400, spid, sr, ss);
        let sh_ok = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/tx/shielded",
                format!(
                    "{{\"sender\":5,\"recipient_bucket\":0,\"recipient_slot\":6,\"amount\":400,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
                    spid,
                    hex_encode(&sh_tag)
                ),
            ),
        );
        assert_eq!(sh_ok.status_code, 200, "shielded auth failed: {}", sh_ok.body);
        assert_eq!(state.lock().unwrap().account_balance(5).unwrap().shielded_balance, 1_600);
        assert_eq!(state.lock().unwrap().account_balance(6).unwrap().shielded_balance, 400);
        assert_eq!(state.lock().unwrap().account_balance(5).unwrap().express_balance, 50_000);

        // Replaying the same shielded auth key -> 401 Unauthorized (zero extra coins moved).
        let sh_replay = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/tx/shielded",
                format!(
                    "{{\"sender\":5,\"recipient_bucket\":0,\"recipient_slot\":6,\"amount\":400,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
                    spid,
                    hex_encode(&sh_tag)
                ),
            ),
        );
        assert_eq!(sh_replay.status_code, 401);
        assert_eq!(state.lock().unwrap().account_balance(5).unwrap().shielded_balance, 1_600);
    }

    #[test]
    fn test_dealbreaker2_public_balance_redaction_and_private_auth() {
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let state = Arc::new(Mutex::new(TestnetState::new(config).expect("init state")));

        // Register keys for account 7 and account 8 BEFORE funding (C-24).
        let reg7 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/account/register", r#"{"account_id":7,"count":2}"#),
        );
        assert_eq!(reg7.status_code, 200);
        let keys7 = parse_registered_keys(&reg7.body);

        let reg8 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/account/register", r#"{"account_id":8,"count":2}"#),
        );
        assert_eq!(reg8.status_code, 200);
        let keys8 = parse_registered_keys(&reg8.body);

        state.lock().unwrap().faucet(7, 1_234, 9_876).unwrap();

        // Public GET /balance/7 MUST redact shielded balance and all 4 Shamir shares.
        let pub_resp = TestnetServer::route_request(&state, &HttpRequest::get("/balance/7"));
        assert_eq!(pub_resp.status_code, 200);
        assert_eq!(parse_json_u64(&pub_resp.body, "express_balance"), Some(1_234));
        assert_eq!(
            parse_json_str(&pub_resp.body, "shielded_balance").as_deref(),
            Some("REDACTED")
        );
        assert!(pub_resp.body.contains("\"shares_redacted\":true"));
        assert!(!pub_resp.body.contains("9876"));
        assert!(!pub_resp.body.contains("shamir_share"));

        // Thief (account 8) trying to read account 7's private balance with account 8's key -> 401.
        let (p8, r8, s8) = keys8[0];
        let thief_tag = compute_account_auth_tag(AUTH_DOMAIN_BALANCE, 7, 0, 0, 0, p8, r8, s8);
        let thief_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/balance/private",
                format!(
                    "{{\"account_id\":7,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
                    p8,
                    hex_encode(&thief_tag)
                ),
            ),
        );
        assert_eq!(thief_resp.status_code, 401);

        // Missing auth -> 401.
        let no_auth = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/balance/private", r#"{"account_id":7}"#),
        );
        assert_eq!(no_auth.status_code, 401);

        // Legitimate owner account 7 authenticates -> receives exact shielded balance, ZERO raw Shamir shares.
        let (p7, r7, s7) = keys7[0];
        let owner_tag = compute_account_auth_tag(AUTH_DOMAIN_BALANCE, 7, 0, 0, 0, p7, r7, s7);
        let owner_body = format!(
            "{{\"account_id\":7,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
            p7,
            hex_encode(&owner_tag)
        );
        let owner_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/balance/private", owner_body.clone()),
        );
        assert_eq!(owner_resp.status_code, 200, "private balance failed: {}", owner_resp.body);
        assert_eq!(parse_json_u64(&owner_resp.body, "express_balance"), Some(1_234));
        assert_eq!(parse_json_u64(&owner_resp.body, "shielded_balance"), Some(9_876));
        assert!(owner_resp.body.contains("\"shares_redacted\":true"));
        assert!(!owner_resp.body.contains("shamir_share"));

        // Replaying the consumed balance auth key -> 401.
        let replay_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/balance/private", owner_body),
        );
        assert_eq!(replay_resp.status_code, 401);
    }

    #[test]
    fn test_dealbreaker4_remote_pop_commit_submit_honest_forged_and_replay() {
        use crate::pop_mining::grind_pop_difficulty_nonce;

        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let state = Arc::new(Mutex::new(TestnetState::new(config).expect("init state")));
        let k0 = devnet_genesis_validator_key(0);
        let k1 = devnet_genesis_validator_key(1);
        let k2 = devnet_genesis_validator_key(2);

        // --- Case 1: Honest external miner completes POST /pop/commit -> /pop/cosign -> POST /pop/submit ---
        let mut honest_batch = PopMiner::mine_pad_batch(0, 8, 8).expect("mine honest batch");
        // Keep a copy of the mined raw pages so we can also simulate a cross-epoch replay attack later!
        let cloned_pages_for_replay = honest_batch.pad_pages.clone();
        let cloned_qkd_for_replay = honest_batch.qkd_telemetry;
        let commit = PopMiner::commit_batch(&honest_batch);

        // C-13: Even in non-hardened devnet mode, unauthenticated /pop/commit MUST return 401!
        let unauth_commit = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", format_pop_commit_body(&commit)),
        );
        assert_eq!(unauth_commit.status_code, 401);

        let commit_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&commit, &k0)),
        );
        assert_eq!(commit_resp.status_code, 200, "pop commit failed: {}", commit_resp.body);
        let (epoch0, _gamma0, counterparty0, challenge0, diff0) =
            parse_challenge_only(0, &commit_resp.body);
        assert_eq!(epoch0, 0);
        assert_ne!(counterparty0, 0);

        let peer_receipt0 = request_devnet_cosign(&state, 0, epoch0, &honest_batch);
        let proof0 = PopMiner::answer_challenge(&mut honest_batch, &challenge0).with_liveness(1, 1);

        // C-12: Even without payout_address, omitting difficulty_nonce MUST be rejected (400)!
        let missing_diff_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/pop/submit",
                sign_pop_submit_body(&proof0, &peer_receipt0, "", None, &k0),
            ),
        );
        assert_eq!(missing_diff_resp.status_code, 400);

        let (nonce0, _) = grind_pop_difficulty_nonce(
            challenge0.challenge_r,
            &commit.batch_commitment,
            "",
            diff0,
            0,
            100_000,
        )
        .expect("grind diff0");
        let submit_resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/pop/submit",
                sign_pop_submit_body(&proof0, &peer_receipt0, "", Some(nonce0), &k0),
            ),
        );
        assert_eq!(submit_resp.status_code, 200, "honest pop submit failed: {}", submit_resp.body);
        // H-16: A single validator (1/3 quorum) records contribution without settling the epoch!
        assert_eq!(
            parse_json_str(&submit_resp.body, "status").as_deref(),
            Some("pop_recorded_awaiting_quorum")
        );
        assert_eq!(state.lock().unwrap().tokenomics.current_epoch(), 0);

        // Complete 3-of-4 validator quorum (V1 and V2) to settle epoch 0 -> epoch 1!
        for (vid, key) in [(1u64, &k1), (2u64, &k2)] {
            let mut b_q = PopMiner::mine_pad_batch(vid, 8, 8).expect("mine quorum batch");
            let c_q = PopMiner::commit_batch_for_epoch(&b_q, 0);
            let cr = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&c_q, key)),
            );
            assert_eq!(cr.status_code, 200, "quorum commit v{vid} failed: {}", cr.body);
            let (ep_q, _, _, ch_q, diff_q) = parse_challenge_only(vid, &cr.body);
            let rcpt_q = request_devnet_cosign(&state, vid, ep_q, &b_q);
            let pf_q = PopMiner::answer_challenge(&mut b_q, &ch_q).with_liveness(1, 1);
            let (n_q, _) = grind_pop_difficulty_nonce(
                ch_q.challenge_r,
                &c_q.batch_commitment,
                "",
                diff_q,
                0,
                100_000,
            )
            .expect("grind quorum diff");
            let sr = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/pop/submit",
                    sign_pop_submit_body(&pf_q, &rcpt_q, "", Some(n_q), key),
                ),
            );
            assert_eq!(sr.status_code, 200, "quorum submit v{vid} failed: {}", sr.body);
            if vid == 2 {
                assert_eq!(parse_json_str(&sr.body, "status").as_deref(), Some("verified"));
                assert!(parse_json_u64(&sr.body, "subsidy_minted_vern").unwrap() > 0);
            }
        }
        assert_eq!(state.lock().unwrap().tokenomics.current_epoch(), 1);
        state.lock().unwrap().tokenomics.check_invariants().unwrap();

        // Re-submitting without a new /pop/commit fails with 400.
        let dup_submit = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/pop/submit",
                sign_pop_submit_body(&proof0, &peer_receipt0, "", Some(nonce0), &k0),
            ),
        );
        assert_eq!(dup_submit.status_code, 400);

        // --- Case 2: Forged proof (corrupted Beaver triple) slashes V1 50% and returns 400 ---
        let mut cheater_batch = PopMiner::mine_pad_batch(1, 8, 8).expect("mine v1 batch");
        let c1 = PopMiner::commit_batch_for_epoch(&cheater_batch, 1);
        let commit_resp1 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&c1, &k1)),
        );
        assert_eq!(commit_resp1.status_code, 200, "commit1 failed: {}", commit_resp1.body);
        let (epoch1, _gamma1, _counterparty1, challenge1, diff1) =
            parse_challenge_only(1, &commit_resp1.body);
        assert_eq!(epoch1, 1);
        let peer_receipt1 = request_devnet_cosign(&state, 1, epoch1, &cheater_batch);
        let mut forged_proof1 =
            PopMiner::answer_challenge(&mut cheater_batch, &challenge1).with_liveness(1, 1);
        // Corrupt the sacrificed Beaver triple: c != a * b mod P!
        forged_proof1.sacrificed_triple.c = add_mod(forged_proof1.sacrificed_triple.c, 1);
        let (nonce1, _) = grind_pop_difficulty_nonce(
            challenge1.challenge_r,
            &c1.batch_commitment,
            "",
            diff1,
            0,
            100_000,
        )
        .expect("grind diff1");

        let bond_before_v1 = state.lock().unwrap().tokenomics.vault(1).unwrap().bond;
        assert_eq!(bond_before_v1, DEFAULT_REQUIRED_BOND);
        let slash_resp1 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/pop/submit",
                sign_pop_submit_body(&forged_proof1, &peer_receipt1, "", Some(nonce1), &k1),
            ),
        );
        assert_eq!(slash_resp1.status_code, 400);
        assert!(slash_resp1.body.contains("\"slashed\":true"));
        assert_eq!(
            parse_json_u64(&slash_resp1.body, "slashed_amount_vern"),
            Some(DEFAULT_REQUIRED_BOND / 2)
        );
        let vault1 = state.lock().unwrap().tokenomics.vault(1).unwrap().clone();
        assert_eq!(vault1.bond, DEFAULT_REQUIRED_BOND / 2);
        assert_eq!(vault1.status, ValidatorStatus::Jailed);

        // --- Case 3: Cross-epoch pad replay by V2 reusing V0's epoch-0 pad pages -> 400 + 50% slash ---
        let replay_triples: Vec<BeaverTriple> = (0..8).map(|_| BeaverTriple::generate()).collect();
        let mut replay_batch = crate::pop_mining::MinedPadBatch::from_raw_parts(
            2,
            cloned_pages_for_replay,
            replay_triples,
            cloned_qkd_for_replay,
        );
        let c2 = PopMiner::commit_batch_for_epoch(&replay_batch, 1);
        let commit_resp2 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&c2, &k2)),
        );
        assert_eq!(commit_resp2.status_code, 200, "commit2 failed: {}", commit_resp2.body);
        let (epoch2, _gamma2, _counterparty2, challenge2, diff2) =
            parse_challenge_only(2, &commit_resp2.body);
        let peer_receipt2 = request_devnet_cosign(&state, 2, epoch2, &replay_batch);
        let mut proof2 = PopMiner::answer_challenge(&mut replay_batch, &challenge2).with_liveness(1, 1);
        let (nonce2, _) = grind_pop_difficulty_nonce(
            challenge2.challenge_r,
            &c2.batch_commitment,
            "",
            diff2,
            0,
            100_000,
        )
        .expect("grind diff2");
        // CRIT-2: Cross-epoch pad replay is caught 100% deterministically against all committed
        // prior-epoch digests even when random challenged slots do not overlap!
        let _ = &proof0;
        let slash_resp2 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/pop/submit",
                sign_pop_submit_body(&proof2, &peer_receipt2, "", Some(nonce2), &k2),
            ),
        );
        assert_eq!(slash_resp2.status_code, 400, "replay body: {}", slash_resp2.body);
        assert!(slash_resp2.body.contains("\"slashed\":true"), "body: {}", slash_resp2.body);
        assert!(slash_resp2.body.contains("replay"), "body: {}", slash_resp2.body);
        let _ = compute_pages_sha3_root(2, 1, &c2.page_digests);
        let _ = &mut proof2;
        assert_eq!(
            state.lock().unwrap().tokenomics.vault(2).unwrap().bond,
            DEFAULT_REQUIRED_BOND / 2
        );
        state.lock().unwrap().tokenomics.check_invariants().unwrap();
    }

    #[test]
    fn test_dealbreaker5_hard_21m_supply_cap_across_express_and_shielded_faucet() {
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let mut state = TestnetState::new(config).expect("init state");

        // Genesis faucet treasury is strictly initialized from TokenomicsEngine liquid supply <= MAX_SUPPLY.
        assert_eq!(state.faucet_treasury_remaining_vern, GENESIS_FAUCET_TREASURY_VERN);
        assert_eq!(
            state.faucet_treasury_remaining_vern,
            state.tokenomics.liquid_supply()
        );
        assert!(state.tokenomics.total_minted() <= MAX_SUPPLY);
        state.tokenomics.check_invariants().unwrap();

        // Both express AND shielded disbursements deduct from faucet_treasury_remaining_vern.
        state.faucet(1, 2_500, 1_500).expect("faucet 1");
        assert_eq!(
            state.faucet_treasury_remaining_vern,
            GENESIS_FAUCET_TREASURY_VERN - 4_000
        );
        assert_eq!(
            parse_json_u64(&state.status_json(), "faucet_treasury_remaining_vern"),
            Some(GENESIS_FAUCET_TREASURY_VERN - 4_000)
        );

        // Simulate near-exhausted treasury: only 1,000 vern left within the hard cap!
        state.faucet_treasury_remaining_vern = 1_000;

        // Express + Shielded exceeding 1,000 MUST fail atomically (zero express & zero shielded minted!).
        let err_both = state.faucet(2, 600, 500);
        assert!(err_both.is_err());
        assert!(err_both.unwrap_err().contains("faucet treasury cap exceeded"));
        assert_eq!(state.account_balance(2).unwrap().express_balance, 0);
        assert_eq!(state.account_balance(2).unwrap().shielded_balance, 0);
        assert_eq!(state.faucet_treasury_remaining_vern, 1_000);

        // Shielded-only mint exceeding remaining treasury MUST fail (zero coins outside 21M cap!).
        let err_shielded = state.faucet(2, 0, 1_001);
        assert!(err_shielded.is_err());
        assert_eq!(state.account_balance(2).unwrap().shielded_balance, 0);
        assert_eq!(state.faucet_treasury_remaining_vern, 1_000);

        // Exact exhaustion succeeds across both express (400) + shielded (600) = 1,000.
        state.faucet(2, 400, 600).expect("exact exhaustion");
        assert_eq!(state.faucet_treasury_remaining_vern, 0);
        assert_eq!(state.account_balance(2).unwrap().express_balance, 400);
        assert_eq!(state.account_balance(2).unwrap().shielded_balance, 600);

        // Any further faucet mint (even 1 shielded vern) MUST be rejected!
        assert!(state.faucet(3, 0, 1).is_err());
        assert!(state.faucet(3, 1, 0).is_err());
        assert_eq!(state.account_balance(3).unwrap().shielded_balance, 0);
        assert_eq!(state.account_balance(3).unwrap().express_balance, 0);

        assert!(state.tokenomics.total_minted() <= MAX_SUPPLY);
        state.tokenomics.check_invariants().unwrap();
    }

    fn send_raw_bytes(addr: SocketAddr, payload: &[u8]) -> (u16, String) {
        let mut stream = TcpStream::connect(addr).expect("connect TestnetServer");
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .expect("set read timeout");
        stream.write_all(payload).expect("write raw payload");
        stream.flush().expect("flush");
        let mut resp = Vec::new();
        stream.read_to_end(&mut resp).expect("read response");
        let resp_str = String::from_utf8_lossy(&resp).into_owned();
        let status_line = resp_str.lines().next().unwrap_or("");
        let code = status_line
            .split_whitespace()
            .nth(1)
            .and_then(|s| s.parse::<u16>().ok())
            .unwrap_or(0);
        (code, resp_str)
    }

    #[test]
    fn test_adversarial_http_smuggling_and_parser_hardening() {
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 2,
            max_accounts: 32,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let server = TestnetServer::bind(config).expect("bind server");
        let addr = server.local_addr().expect("local_addr");

        // Build 65 headers (> MAX_HTTP_HEADERS = 64).
        let mut many_headers = String::from("GET /health HTTP/1.1\r\nHost: localhost\r\n");
        for i in 0..65 {
            many_headers.push_str(&format!("X-H-{i}: v\r\n"));
        }
        many_headers.push_str("\r\n");

        let hostile_requests: Vec<Vec<u8>> = vec![
            // 1. Duplicate Content-Length (smuggling)
            b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\n{}".to_vec(),
            // 2. Conflicting Transfer-Encoding + Content-Length (CL.TE smuggling)
            b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\nContent-Length: 2\r\n\r\n{}".to_vec(),
            // 3. NUL byte in path
            b"GET /health\x00evil HTTP/1.1\r\nHost: localhost\r\n\r\n".to_vec(),
            // 4. Non-printable ASCII control byte in header value
            b"GET /health HTTP/1.1\r\nHost: localhost\r\nX-Test: bad\x07val\r\n\r\n".to_vec(),
            // 5. > 64 headers
            many_headers.into_bytes(),
            // 6. Malformed request line (extra tokens)
            b"GET /health HTTP/1.1 EXTRA\r\nHost: localhost\r\n\r\n".to_vec(),
            // 7. Whitespace before colon in header name (RFC 7230 smuggling)
            b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nContent-Length : 2\r\n\r\n{}".to_vec(),
            // 8. Bare LF inside header line
            b"GET /health HTTP/1.1\r\nHost: localhost\nX-Smuggled: 1\r\n\r\n".to_vec(),
        ];

        let count = hostile_requests.len();
        let handle = thread::spawn(move || server.serve_n_requests(count));
        for (idx, req) in hostile_requests.iter().enumerate() {
            let (code, resp) = send_raw_bytes(addr, req);
            assert_eq!(
                code, 400,
                "hostile request #{idx} must return 400 Bad Request, got {code}: {resp}"
            );
        }
        handle.join().expect("server thread exited cleanly");
    }

    #[test]
    fn test_adversarial_json_spoofing_escapes_nesting_and_overflow() {
        // Key-substring spoofing must NEVER match.
        assert_eq!(parse_json_u64(r#"{"not_account_id": 1}"#, "account_id"), None);
        assert_eq!(
            parse_json_u64(r#"{"fake_account_id": 9, "account_id": 2}"#, "account_id"),
            Some(2)
        );
        // Key embedded inside another string value must NEVER match.
        assert_eq!(
            parse_json_u64(r#"{"memo": "\"account_id\": 99"}"#, "account_id"),
            None
        );
        assert_eq!(
            parse_json_u64(
                r#"{"memo": "{\"account_id\": 99}", "account_id": 7}"#,
                "account_id"
            ),
            Some(7)
        );
        // Nested object key must NEVER spoof top-level key.
        assert_eq!(
            parse_json_u64(r#"{"nested": {"account_id": 99}}"#, "account_id"),
            None
        );
        assert_eq!(
            parse_json_u64(
                r#"{"nested": {"account_id": 99}, "account_id": 3}"#,
                "account_id"
            ),
            Some(3)
        );
        // Escaped backslash-quote (`\\"`) and escaped quote (`\"`) edge cases.
        let escaped_json = r#"{"a": "foo\\", "b": "bar\\\"baz", "account_id": 42}"#;
        assert_eq!(parse_json_str(escaped_json, "a").as_deref(), Some(r"foo\"));
        assert_eq!(
            parse_json_str(escaped_json, "b").as_deref(),
            Some("bar\\\"baz")
        );
        assert_eq!(parse_json_u64(escaped_json, "account_id"), Some(42));
        // u64 overflow returns None cleanly without panic.
        assert_eq!(
            parse_json_u64(r#"{"account_id": 99999999999999999999999}"#, "account_id"),
            None
        );
        // Deeply nested JSON (> MAX_JSON_DEPTH) returns None without stack overflow.
        let deep = format!(
            "{{\"nested\": {}{}, \"account_id\": 5}}",
            "{".repeat(128),
            "}".repeat(128)
        );
        assert_eq!(parse_json_u64(&deep, "account_id"), None);
        // Malformed / unclosed escapes / negative / floats never panic.
        assert_eq!(parse_json_str("{\"a\": \"unterminated\\", "a"), None);
        assert_eq!(parse_json_u64(r#"{"account_id": -5}"#, "account_id"), None);
        assert_eq!(parse_json_u64(r#"{"account_id": 12.5}"#, "account_id"), None);
        assert_eq!(parse_json_u64("garbage \"account_id\": 1", "account_id"), None);
    }

    #[test]
    fn test_ip_rate_limiter_throttling_and_bounded_memory_10k_ips() {
        let mut limiter = IpRateLimiter::new(3);
        let t0 = Instant::now();
        let ip: IpAddr = "203.0.113.10".parse().unwrap();
        assert!(limiter.allow_at(ip, t0));
        assert!(limiter.allow_at(ip, t0));
        assert!(limiter.allow_at(ip, t0));
        assert!(!limiter.allow_at(ip, t0), "4th request in 1s window must throttle");
        // After 1 second window elapses, requests are allowed again.
        assert!(limiter.allow_at(ip, t0 + Duration::from_secs(1)));

        // Flood with 10,000 unique spoofed IPs -> memory strictly capped at MAX_TRACKED_IPS (4096).
        let mut flood_limiter = IpRateLimiter::new(10);
        for i in 0..10_000u32 {
            let spoofed = IpAddr::V4(Ipv4Addr::new(
                10,
                ((i >> 16) & 0xff) as u8,
                ((i >> 8) & 0xff) as u8,
                (i & 0xff) as u8,
            ));
            assert!(flood_limiter.allow_at(spoofed, t0));
        }
        assert!(
            flood_limiter.tracked_ips() <= MAX_TRACKED_IPS,
            "tracked_ips {} exceeded MAX_TRACKED_IPS {MAX_TRACKED_IPS}",
            flood_limiter.tracked_ips()
        );
        assert!(flood_limiter.order.len() <= MAX_TRACKED_IPS * 2 + 1);

        // Live TCP HTTP 429 Too Many Requests enforcement on TestnetServer.
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 2,
            max_accounts: 32,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let server = TestnetServer::bind(config).expect("bind server");
        server.set_rate_limit(2);
        let addr = server.local_addr().expect("local_addr");
        let handle = thread::spawn(move || server.serve_n_requests(3));

        let (c1, _, _) = send_raw_http(addr, "GET", "/health", "");
        let (c2, _, _) = send_raw_http(addr, "GET", "/health", "");
        let (c3, _, body3) = send_raw_http(addr, "GET", "/health", "");
        assert_eq!(c1, 200);
        assert_eq!(c2, 200);
        assert_eq!(c3, 429, "3rd request must return 429 Too Many Requests: {body3}");
        handle.join().expect("server exited cleanly");
    }

    #[test]
    fn test_p2p_announce_subnet_eclipse_and_ssrf_defense() {
        let config = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 2,
            max_accounts: 32,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        };
        let state = Arc::new(Mutex::new(TestnetState::new(config).expect("init state")));

        // 4 peers in the same /24 subnet succeed.
        for i in 1..=MAX_PEERS_PER_SUBNET {
            let resp = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/p2p/announce",
                    format!("{{\"addr\":\"198.51.100.{i}:8080\",\"node_id\":{i}}}"),
                ),
            );
            assert_eq!(resp.status_code, 200);
        }
        // 5th peer in same /24 subnet MUST be rejected (eclipse defense).
        let resp_eclipse = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/announce",
                "{\"addr\":\"198.51.100.5:8080\",\"node_id\":5}",
            ),
        );
        assert_eq!(resp_eclipse.status_code, 400);
        assert!(resp_eclipse.body.contains("eclipse"));

        // IPv4-mapped IPv6 in the same /24 must also be rejected (cannot bypass /24 cap).
        let resp_mapped = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/announce",
                "{\"addr\":\"[::ffff:198.51.100.6]:8080\",\"node_id\":6}",
            ),
        );
        assert_eq!(resp_mapped.status_code, 400);

        // Different /24 subnet succeeds.
        let resp_other = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/announce",
                "{\"addr\":\"198.51.101.1:8080\",\"node_id\":10}",
            ),
        );
        assert_eq!(resp_other.status_code, 200);

        // Loopback remains exempt for local multi-node tests.
        for port in 19001..=19006 {
            let resp = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/p2p/announce",
                    format!("{{\"addr\":\"127.0.0.1:{port}\",\"node_id\":{port}}}"),
                ),
            );
            assert_eq!(resp.status_code, 200);
        }

        // SSRF metadata IP rejected.
        let resp_ssrf = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/announce",
                "{\"addr\":\"169.254.169.254:80\",\"node_id\":99}",
            ),
        );
        assert_eq!(resp_ssrf.status_code, 400);
    }

    #[test]
    fn test_testnet_state_crash_safe_persistence_across_restart() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_testnet_persist_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let cfg = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: Some(dir.clone()),
            enforce_mining_anti_cartel: false,
        };

        let (v0_share_before, v1_share_before) = {
            let mut st = TestnetState::new(cfg.clone()).expect("init persistent testnet");
            assert!(st.status_json().contains("\"persistence_enabled\":true"));
            st.faucet(1, 100_000, 500).expect("faucet acct 1 #1");
            st.faucet(1, 100_000, 0).expect("faucet acct 1 #2");
            st.faucet(1, 100_000, 0).expect("faucet acct 1 #3");
            st.express_transfer(1, 2, 20_000).expect("express 1->2");
            st.shielded_transfer(1, 0, 2, 120).expect("shielded 1->2");
            st.refresh_epoch().expect("refresh epoch");
            let snap2 = st.account_balance(2).unwrap();
            assert_eq!(snap2.express_balance, 20_000);
            assert_eq!(snap2.shielded_balance, 120);
            assert_eq!(snap2.epoch, 2);
            (snap2.v0_shamir_share, snap2.v1_shamir_share)
        }; // Simulated full server crash / process exit!

        // Reopen from disk: balances, Shamir shares, heights, and PSS epoch MUST survive!
        // (HIGH-08: 3 faucets + 1 express + 1 shielded BFT fee block = 5 finalized blocks)
        let mut recovered = TestnetState::new(cfg).expect("recover persistent testnet");
        assert_eq!(recovered.blocks_finalized, 5);
        assert_eq!(recovered.express_txs, 1);
        assert_eq!(recovered.shielded_txs, 1);
        let acct1 = recovered.account_balance(1).unwrap();
        let acct2 = recovered.account_balance(2).unwrap();
        // 300,000 - (20,000 + 10,000 express fee) - 250,000 shielded fee = 20,000
        assert_eq!(acct1.express_balance, 20_000);
        assert_eq!(acct1.shielded_balance, 380);
        assert_eq!(acct2.express_balance, 20_000);
        assert_eq!(acct2.shielded_balance, 120);
        assert_eq!(acct2.epoch, 2);
        assert_eq!(acct2.v0_shamir_share, v0_share_before);
        assert_eq!(acct2.v1_shamir_share, v1_share_before);

        // Post-recovery BFT transfer must continue cleanly with monotonic height!
        let tx = recovered
            .express_transfer(2, 3, 50)
            .expect("post-recovery express tx");
        assert_eq!(tx.block_height, 6);
        assert_eq!(recovered.account_balance(3).unwrap().express_balance, 50);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_hardened_testnet_blocks_anonymous_pop_slashing_peer_key_leak_custodial_keygen_and_persists_v2() {
        use crate::safety_finality::HashOtsValidatorKey;

        let dir = std::env::temp_dir().join(format!(
            "vernam_testnet_hardened_v2_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let cfg = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: Some(dir.clone()),
            enforce_mining_anti_cartel: false,
        };

        let mut st = TestnetState::new(cfg.clone()).expect("init hardened testnet");
        let k0 = HashOtsValidatorKey::from_seed_with_height(0, [0xA0; 32], 5);
        let k1 = HashOtsValidatorKey::from_seed_with_height(1, [0xA1; 32], 4);
        let k2 = HashOtsValidatorKey::from_seed_with_height(2, [0xA2; 32], 4);
        let k3 = HashOtsValidatorKey::from_seed_with_height(3, [0xA3; 32], 4);
        st.set_validator_pubkeys(vec![
            k0.public_key(),
            k1.public_key(),
            k2.public_key(),
            k3.public_key(),
        ])
        .expect("set explicit 4-validator operator committee");
        st.enable_hardened_mode().expect("enable hardened mode");
        st.finality_guard
            .pin_checkpoint(SubjectiveCheckpoint {
                height: 10,
                header_hash: [0x55; 32],
                state_root: [0x66; 32],
                validator_set_root: [0x77; 32],
            })
            .unwrap();
        let state = Arc::new(Mutex::new(st));

        // 1. Hardened mode MUST block devnet /faucet, manual /epoch/refresh, and custodial keygen!
        let r_faucet = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/faucet", r#"{"account_id":1,"express":1000}"#),
        );
        assert_eq!(r_faucet.status_code, 403, "hardened /faucet must return 403");

        let r_epoch = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/epoch/refresh", "{}"),
        );
        assert_eq!(r_epoch.status_code, 403, "hardened /epoch/refresh must return 403");

        let r_custodial = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/account/register", r#"{"account_id":1,"count":4}"#),
        );
        assert_eq!(
            r_custodial.status_code, 403,
            "hardened custodial keygen must return 403"
        );

        // 2. M-12: POST /account/register ots_root is DISABLED in hardened mode (403 Forbidden)!
        let ots_root_hex = "ab".repeat(32);
        let r_ots = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/account/register",
                format!("{{\"account_id\":1,\"ots_root\":\"{ots_root_hex}\"}}"),
            ),
        );
        assert_eq!(
            r_ots.status_code, 403,
            "M-12: hardened POST /account/register ots_root must return 403: {}",
            r_ots.body
        );

        // L-05: Pre-provision pairwise PeerReceiptKeys for V0 -> all peers in hardened mode.
        {
            let mut g = state.lock().unwrap();
            for cp in 1..4u64 {
                g.register_pop_peer_receipt_key(0, cp, PeerReceiptKey::generate());
            }
        }

        // 3. Anonymous /pop/commit is rejected (401); authenticated /pop/commit succeeds AND
        //    NEVER leaks peer_key_r or peer_key_s!
        let mut batch0 = PopMiner::mine_pad_batch(0, 8, 8).expect("mine v0 batch");
        let commit0 = PopMiner::commit_batch(&batch0);
        let base_commit_body = format_pop_commit_body(&commit0);

        let r_anon_commit = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", base_commit_body.clone()),
        );
        assert_eq!(r_anon_commit.status_code, 401, "unauthenticated /pop/commit must return 401");

        let commit_msg = pop_http_commit_sign_bytes(
            0,
            0,
            commit0.pad_pages_mined,
            commit0.beaver_triples_mined,
            &commit0.page_digests,
            &commit0.batch_commitment,
            &commit0.beaver_triple_digests,
            &commit0.beaver_commitment,
        );
        let sig_commit = k0.sign_message(&commit_msg);
        let sig_commit_hex: String = sig_commit
            .ots_sig_bytes
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let signed_commit_body = format!(
            "{},\"validator_sig_hex\":\"{}\"}}",
            &base_commit_body[..base_commit_body.len() - 1],
            sig_commit_hex
        );
        let r_ok_commit = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", signed_commit_body),
        );
        assert_eq!(r_ok_commit.status_code, 200, "signed /pop/commit failed: {}", r_ok_commit.body);
        assert!(
            !r_ok_commit.body.contains("\"peer_key_r\"")
                && !r_ok_commit.body.contains("\"peer_key_s\""),
            "hardened /pop/commit MUST NOT leak counterparty peer_key_r/peer_key_s: {}",
            r_ok_commit.body
        );
        assert!(r_ok_commit.body.contains("\"peer_key_redacted\":true"));

        // 4. Anonymous attacker attempting to slash honest V0 via forged /pop/submit gets 401
        //    with ZERO vern slashed from V0's bond!
        let bond_before = state.lock().unwrap().tokenomics.vault(0).unwrap().bond;
        let fake_challenge =
            PopAuditor::issue_beacon_challenge(0, 0, 12345u128, DEFAULT_CHALLENGE_SLOT_COUNT)
                .unwrap();
        let fake_proof = PopMiner::answer_challenge(&mut batch0, &fake_challenge);
        let fake_rcpt = BilateralDeliveryReceipt::issue_from_peer_pages(
            0,
            1,
            0,
            &batch0.pad_pages,
            8,
            commit0.beaver_commitment,
            batch0.qkd_telemetry,
            &PeerReceiptKey::generate(),
        )
        .unwrap();
        let r_anon_slash = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/submit", format_pop_submit_body(&fake_proof, &fake_rcpt)),
        );
        assert_eq!(r_anon_slash.status_code, 401, "anonymous /pop/submit must return 401");
        assert_eq!(
            state.lock().unwrap().tokenomics.vault(0).unwrap().bond,
            bond_before,
            "honest validator V0 MUST NOT lose a single vern to an unauthenticated /pop/submit!"
        );

        // 5. C-29: Two normal blocks at DIFFERENT heights MUST be rejected without slashing!
        let mut h_norm_1 = BlockHeader {
            shard_id: 0,
            height: 10,
            view: 0,
            epoch: 0,
            proposer_id: 0,
            timestamp_secs: 1_700_000_000,
            prev_header_hash: [0x01; 32],
            state_root: [0x11; 32],
            tx_root: [0x21; 32],
            nullifier_root: [0x31; 32],
            validator_set_root: [0x41; 32],
            total_minted: 1_000,
            total_burned: 0,
            circulating_supply: 1_000,
        };
        let mut h_norm_2 = h_norm_1.clone();
        h_norm_2.height = 11;
        h_norm_2.state_root = [0x99; 32];
        let to_hex = |b: &[u8]| -> String { b.iter().map(|x| format!("{x:02x}")).collect() };
        let fake_eq = EquivocationProof {
            validator_id: 0,
            height: 10,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: k0.sign_message(&h_norm_1.vote_sign_bytes(VotePhase::Commit)),
            header_a: h_norm_1.clone(),
            sig_b: k0.sign_message(&h_norm_2.vote_sign_bytes(VotePhase::Commit)),
            header_b: h_norm_2,
        };
        let r_bad_fraud = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/fraud/submit",
                format!(
                    "{{\"proof_hex\":\"{}\"}}",
                    to_hex(&fake_eq.to_compact_bytes().unwrap())
                ),
            ),
        );
        assert_eq!(
            r_bad_fraud.status_code, 401,
            "different-height blocks must NEVER slash an honest validator: {}",
            r_bad_fraud.body
        );
        assert_eq!(state.lock().unwrap().tokenomics.vault(0).unwrap().bond, bond_before);

        // 5b. Verified 1-of-N Equivocation Proof (same height & view, conflicting state_root)
        //     via POST /fraud/submit slashes V0 100% AND persists across restart!
        h_norm_1.height = 10;
        let mut h_conflict = h_norm_1.clone();
        h_conflict.state_root = [0x22; 32];
        let real_eq = EquivocationProof {
            validator_id: 0,
            height: 10,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: k0.sign_message(&h_norm_1.vote_sign_bytes(VotePhase::Commit)),
            header_a: h_norm_1,
            sig_b: k0.sign_message(&h_conflict.vote_sign_bytes(VotePhase::Commit)),
            header_b: h_conflict,
        };
        let real_eq_hex = to_hex(&real_eq.to_compact_bytes().unwrap());
        let r_fraud = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/fraud/submit", format!("{{\"proof_hex\":\"{real_eq_hex}\"}}")),
        );
        assert_eq!(r_fraud.status_code, 200, "fraud/submit failed: {}", r_fraud.body);
        assert_eq!(state.lock().unwrap().tokenomics.vault(0).unwrap().bond, 0);

        // 5c. Duplicate replay of same EquivocationProof is deduplicated cleanly!
        let r_fraud_dup = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/fraud/submit", format!("{{\"proof_hex\":\"{real_eq_hex}\"}}")),
        );
        assert_eq!(r_fraud_dup.status_code, 200);
        assert!(r_fraud_dup.body.contains("\"status\":\"duplicate\""));

        // 5d. M-12: POST /account/register ots_root remains 403 Forbidden in hardened mode!
        let r_hijack = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/account/register",
                format!("{{\"account_id\":1,\"ots_root\":\"{}\"}}", "bb".repeat(32)),
            ),
        );
        assert_eq!(r_hijack.status_code, 403, "M-12: hardened ots_root must return 403 Forbidden");

        let r_fin = TestnetServer::route_request(&state, &HttpRequest::get("/finality/status"));
        assert_eq!(r_fin.status_code, 200);
        assert!(r_fin.body.contains("\"equivocation_count\":1"));
        assert!(r_fin.body.contains("\"hardened_mode\":true"));

        drop(state);

        // Reopen from disk and verify finality_checkpoints & equivocations survived!
        let recovered = TestnetState::new(cfg).expect("recover hardened v2 state");
        assert!(recovered.finality_guard.checkpoints().contains_key(&10));
        assert_eq!(recovered.persisted_equivocations.len(), 1);
        assert_eq!(recovered.persisted_equivocations[0].validator_id, 0);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_pop_bech32m_payout_lwma1_difficulty_persistence_and_invalid_rejected() {
        use crate::pop_mining::{PopMiner, grind_pop_difficulty_nonce};

        let dir = std::env::temp_dir().join(format!(
            "vernam_pop_payout_test_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = TestnetConfig {
            data_dir: Some(dir.clone()),
            ..TestnetConfig::default()
        };
        let state = Arc::new(Mutex::new(TestnetState::new(cfg.clone()).expect("init")));
        let k0 = devnet_genesis_validator_key(0);

        // Derive a valid Bech32m payout address (`vrnm1...`).
        let payout_addr = VernamAddress::from_bytes([0x7Au8; 32]);
        let payout_bech32 = payout_addr.to_bech32m(Network::Mainnet);

        // 1. Mine real pad batch & commit via authenticated POST /pop/commit.
        let mut batch = PopMiner::mine_pad_batch(0, 6, 4).expect("mine batch");
        let commitment = PopMiner::commit_batch(&batch);
        let r_commit = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&commitment, &k0)),
        );
        assert_eq!(r_commit.status_code, 200, "commit failed: {}", r_commit.body);
        let net_diff = parse_json_u64(&r_commit.body, "network_difficulty")
            .expect("commit must return network_difficulty");
        assert!(net_diff >= 1);

        let (epoch0, _gamma0, _counterparty_id, challenge, _net_diff2) =
            parse_challenge_only(0, &r_commit.body);
        let receipt = request_devnet_cosign(&state, 0, epoch0, &batch);
        let proof = PopMiner::answer_challenge(&mut batch, &challenge).with_liveness(1, 1);

        // 2. Submitting with payout_address WITHOUT valid difficulty_nonce is rejected with 0 payout!
        let missing_nonce_body =
            sign_pop_submit_body(&proof, &receipt, &payout_bech32, None, &k0);
        let r_no_nonce = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/submit", missing_nonce_body),
        );
        assert_eq!(r_no_nonce.status_code, 400);
        assert!(r_no_nonce.body.contains("\"payout_vern\":0"));

        // Balance before valid submit MUST be 0!
        let r_acct0 = TestnetServer::route_request(
            &state,
            &HttpRequest::get(format!("/account/{payout_bech32}")),
        );
        assert_eq!(r_acct0.status_code, 200);
        assert_eq!(parse_json_u64(&r_acct0.body, "balance"), Some(0));

        // 3. Grind valid LWMA-1 difficulty_nonce & submit -> credits Bech32m account!
        let (nonce, _) = grind_pop_difficulty_nonce(
            challenge.challenge_r,
            &commitment.batch_commitment,
            &payout_bech32,
            net_diff,
            0,
            100_000,
        )
        .expect("solve testnet difficulty");
        let valid_body =
            sign_pop_submit_body(&proof, &receipt, &payout_bech32, Some(nonce), &k0);
        let r_ok = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/submit", valid_body),
        );
        assert_eq!(r_ok.status_code, 200, "valid PoP payout failed: {}", r_ok.body);
        // H-16: Single validator submission records contribution & payout destination awaiting quorum!
        assert_eq!(
            parse_json_str(&r_ok.body, "status").as_deref(),
            Some("pop_recorded_awaiting_quorum")
        );

        // Complete 3-of-4 validator quorum (V1 and V2) so epoch 0 settles and credits V0's Bech32m payout!
        let k1 = devnet_genesis_validator_key(1);
        let k2 = devnet_genesis_validator_key(2);
        for (vid, key) in [(1u64, &k1), (2u64, &k2)] {
            let mut bq = PopMiner::mine_pad_batch(vid, 6, 4).expect("mine quorum batch");
            let cq = PopMiner::commit_batch_for_epoch(&bq, 0);
            let rc = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&cq, key)),
            );
            assert_eq!(rc.status_code, 200, "quorum commit v{vid} failed: {}", rc.body);
            let (epq, _, _, chq, dq) = parse_challenge_only(vid, &rc.body);
            let rcptq = request_devnet_cosign(&state, vid, epq, &bq);
            let pfq = PopMiner::answer_challenge(&mut bq, &chq).with_liveness(1, 1);
            let (nq, _) = grind_pop_difficulty_nonce(
                chq.challenge_r,
                &cq.batch_commitment,
                "",
                dq,
                0,
                100_000,
            )
            .expect("solve quorum difficulty");
            let rs = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/pop/submit",
                    sign_pop_submit_body(&pfq, &rcptq, "", Some(nq), key),
                ),
            );
            assert_eq!(rs.status_code, 200, "quorum submit v{vid} failed: {}", rs.body);
        }

        // Verify GET /account/<vrnm1...> immediately reflects V0's settled epoch payout!
        let r_acct1 = TestnetServer::route_request(
            &state,
            &HttpRequest::get(format!("/account/{payout_bech32}")),
        );
        assert_eq!(r_acct1.status_code, 200);
        let payout_vern = parse_json_u64(&r_acct1.body, "balance").unwrap();
        assert!(payout_vern > 0, "valid PoP quorum must pay > 0 vern to V0's Bech32m address");
        let faucet_before_restart = state.lock().unwrap().faucet_treasury_remaining_vern;
        state.lock().unwrap().tokenomics.check_invariants().unwrap();

        // 4. Verify payout persists across node restart AND H-28 faucet treasury is NEVER inflated!
        drop(state);
        let recovered = TestnetState::new(cfg).expect("recover after restart");
        assert_eq!(
            recovered.address_balances.get(&payout_addr).copied(),
            Some(payout_vern),
            "Bech32m PoP mining payout must survive node restart"
        );
        assert_eq!(
            recovered.faucet_treasury_remaining_vern, faucet_before_restart,
            "H-28: Bech32m PoP payout must NEVER double-count into faucet_treasury_remaining_vern"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_c13_multibyte_utf8_hex_payloads_never_panic_or_poison_mutex() {
        let state = Arc::new(Mutex::new(
            TestnetState::new(TestnetConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                num_buckets: 2,
                max_accounts: 32,
                data_dir: None,
                enforce_mining_anti_cartel: false,
            })
            .expect("init state"),
        ));

        // Multi-byte UTF-8 characters (2-byte, 3-byte, 4-byte) in hex fields would panic `&s[i..i+2]`!
        let cases = [
            ("/tx/signed", r#"{"signed_tx_hex":"aééé"}"#),
            ("/tx/signed", r#"{"sender":1,"recipient":2,"amount":1,"nullifier":"€€€€€€€€€€€€€€€€€€€€€€","auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#),
            ("/account/register", r#"{"account_id":1,"ots_root":"a🦀🦀🦀🦀🦀🦀🦀🦀🦀🦀🦀🦀🦀🦀🦀b"}"#),
            ("/uss/share", r#"{"account_hex":"0000000000000000000000000000000000000000000000000000000000000001","share_hex":"aébc"}"#),
            ("/pop/commit", r#"{"validator_id":0,"pad_pages_mined":1,"beaver_triples_mined":1,"page_digests":["aééé"],"batch_commitment":"aééééééééééééééé","beaver_triple_digests":["00"],"beaver_commitment":"0000000000000000000000000000000000000000000000000000000000000000"}"#),
            ("/fraud/submit", r#"{"proof_hex":"aééé"}"#),
        ];
        for (path, body) in cases {
            let resp = TestnetServer::route_request(&state, &HttpRequest::post_json(path, body));
            assert!(
                resp.status_code == 400 || resp.status_code == 401,
                "UTF-8 hex on {path} must return 400/401, got {}: {}",
                resp.status_code,
                resp.body
            );
        }
        // State mutex MUST remain unpoisoned and healthy!
        assert!(state.lock().is_ok());
    }

    #[test]
    fn test_c12_h21_h25_hardened_pop_sig_binding_freeze_503_and_aux_persistence() {
        use crate::ots_sig::{
            AuthTier, OtsMerkleTree, OtsSecretSeed, SignedTx, TxAuthProof, UnsignedTx,
        };
        use crate::pop_mining::grind_pop_difficulty_nonce;
        use crate::safety_finality::HashOtsValidatorKey;

        let dir = std::env::temp_dir().join(format!(
            "vernam_h21_h25_test_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: Some(dir.clone()),
            enforce_mining_anti_cartel: false,
        };

        let seed = OtsSecretSeed::from_master_seed(&[0x31u8; 32]);
        let pub_seed = seed.derive_pub_seed();
        let tree = OtsMerkleTree::from_seed(&seed, pub_seed, 4).expect("ots tree");
        let sender_pk = tree.public_key();
        let sender_addr = tree.address();
        let recip_addr = VernamAddress::from_bytes([0x44; 32]);
        let signed_tx_hex = {
            let mut st = TestnetState::new(cfg.clone()).expect("init persistent state");
            st.address_balances.insert(sender_addr, 50_000);
            st.persist_snapshot();
            let state = Arc::new(Mutex::new(st));

            // 1. Submit a real OTS SignedTx with valid Express lane fee (10_000 vern):
            //    leaf 0 is spent, 20% fee burned (2_000 vern), balance moves 50_000 -> 39_800.
            let unsigned = UnsignedTx::express(
                Network::Testnet,
                sender_addr,
                recip_addr,
                200,
                crate::tokenomics::DEFAULT_EXPRESS_FEE,
                0,
                100,
            );
            let msg = unsigned.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig = tree
                .sign_leaf_raw(&seed, 0, unsigned.domain, unsigned.chain_id, &msg)
                .expect("sign leaf 0");
            let signed = SignedTx {
                tx: unsigned,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: sender_pk,
                    sig,
                },
            };
            let stx_hex = hex_encode(&signed.to_bytes());
            let r_tx = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/tx/signed", format!("{{\"signed_tx_hex\":\"{stx_hex}\"}}")),
            );
            assert_eq!(r_tx.status_code, 200, "signed tx failed: {}", r_tx.body);

            // Check GET /account/<addr> exposes next_nonce and spent_leaves == 1.
            let r_acct = TestnetServer::route_request(
                &state,
                &HttpRequest::get(format!("/account/{}", sender_addr.to_bech32m(Network::Testnet))),
            );
            assert_eq!(r_acct.status_code, 200);
            assert_eq!(parse_json_u64(&r_acct.body, "next_nonce"), Some(1));
            assert_eq!(parse_json_u64(&r_acct.body, "spent_leaves"), Some(1));

            // 2. Register 4 operator validator keys, enable hardened mode, test /pop/cosign 403 & tampered payout 401.
            {
                let mut g = state.lock().unwrap();
                let op_pks: Vec<_> = (0..4u64)
                    .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0xB1 + vid as u8; 32], 5).public_key())
                    .collect();
                g.set_validator_pubkeys(op_pks).expect("set explicit 4-validator committee");
                g.enable_hardened_mode().expect("enable hardened mode");
                // Trigger slash on validator 1 and trigger Emergency Safety Freeze!
                let _ = g
                    .tokenomics
                    .slash_validator(1, crate::tokenomics::SlashingOffense::Equivocation);
                g.finality_guard.restore_safety_freeze(
                    [1u64],
                    Some("test freeze".to_string()),
                    true,
                );
                g.persist_snapshot();
            }

            // Hardened /pop/cosign MUST return 403!
            let r_cosign = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/pop/cosign",
                    r#"{"validator_id":0,"epoch":0,"pad_pages_hex":["00"],"qber_bits":0,"sifted_bits":1000,"decoy_ratio_bits":0,"y1_bits":0}"#,
                ),
            );
            assert_eq!(r_cosign.status_code, 403);

            // H-25: Under Emergency Safety Freeze, /faucet (when dev enabled), /tx/express, /tx/shielded,
            // and /tx/signed (Path A & B) MUST return 503 Service Unavailable!
            {
                let mut g = state.lock().unwrap();
                g.allow_dev_faucet = true;
            }
            for (path, body) in [
                ("/faucet", r#"{"account_id":1,"express":10}"#),
                ("/tx/express", r#"{"sender":1,"recipient":2,"amount":10,"auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#),
                ("/tx/shielded", r#"{"sender":1,"recipient_bucket":0,"recipient_slot":2,"amount":10,"auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#),
                ("/tx/signed", r#"{"sender":1,"recipient":2,"amount":10,"nullifier":"0000000000000000000000000000000000000000000000000000000000000001","auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#),
            ] {
                let r = TestnetServer::route_request(&state, &HttpRequest::post_json(path, body));
                assert_eq!(r.status_code, 503, "{path} must return 503 while frozen: {}", r.body);
            }
            let _ = grind_pop_difficulty_nonce;
            stx_hex
        };

        // 3. H-21: Restart from disk and verify ALL security state survived!
        let recovered = TestnetState::new(cfg.clone()).expect("recover from disk");
        assert!(
            recovered.finality_guard.is_safety_frozen(),
            "safety_frozen must persist across restart"
        );
        assert_eq!(
            recovered.tokenomics.vault(1).unwrap().status,
            ValidatorStatus::Ejected,
            "validator 1 slashing/ejection must persist across restart"
        );
        assert_eq!(recovered.address_balances.get(&sender_addr).copied(), Some(39_800));
        assert_eq!(recovered.address_balances.get(&recip_addr).copied(), Some(200));
        assert!(
            recovered.tokenomics.total_burned() >= 2_000,
            "H-26: 20% permanent fee burn from POST /tx/signed must persist"
        );
        assert_eq!(
            recovered.spent_leaf_registry.min_unused_leaf(&sender_addr),
            1,
            "spent OTS leaf 0 must persist across restart!"
        );

        // Confirm safety freeze is monotonic (restore_safety_freeze(..., false) cannot unfreeze),
        // then test with a fresh unfrozen FinalityGuard that replaying the pre-restart SignedTx
        // is STILL rejected with 401 because spent_leaf_registry survived restart!
        let mut recovered_mut = recovered;
        recovered_mut
            .finality_guard
            .restore_safety_freeze(std::iter::empty(), None, false);
        assert!(recovered_mut.finality_guard.is_safety_frozen());
        // M-15: Ring 2 DurableKernel must ALSO have persisted the freeze latch across restart!
        assert!(
            recovered_mut.durable_kernel.as_ref().is_some_and(|dk| dk.is_frozen()),
            "M-15: Ring 2 DurableKernel must persist SafetyFreeze across restart"
        );
        recovered_mut.finality_guard = FinalityGuard::new(4, DEFAULT_MAX_REORG_DEPTH).unwrap();
        recovered_mut.durable_kernel = None;
        let state2 = Arc::new(Mutex::new(recovered_mut));
        let r_replay = TestnetServer::route_request(
            &state2,
            &HttpRequest::post_json("/tx/signed", format!("{{\"signed_tx_hex\":\"{signed_tx_hex}\"}}")),
        );
        assert_eq!(
            r_replay.status_code, 401,
            "replaying pre-restart OTS SignedTx must fail with 401: {}",
            r_replay.body
        );
        drop(state2);

        // 4. Tampering aux_state.bin on disk MUST fail MAC verification (startup error)!
        let aux_path = dir.join("aux_state.bin");
        let mut raw_aux = std::fs::read(&aux_path).expect("aux_state.bin exists");
        raw_aux[0] ^= 0xff;
        std::fs::write(&aux_path, &raw_aux).expect("tamper aux_state.bin");
        let tampered_res = TestnetState::new(cfg);
        assert!(
            tampered_res.is_err(),
            "tampered aux_state.bin MUST be rejected on startup!"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_c02_pop_duplicate_commit_and_pad_pages_tamper_zero_slash() {
        let mut st = TestnetState::new(TestnetConfig::default()).unwrap();
        let k0 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(0, [0x71; 32], 5);
        let k1 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(1, [0x72; 32], 4);
        let k2 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(2, [0x73; 32], 4);
        let k3 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(3, [0x74; 32], 4);
        st.set_validator_pubkeys(vec![
            k0.public_key(),
            k1.public_key(),
            k2.public_key(),
            k3.public_key(),
        ])
        .expect("set explicit 4-validator committee");
        for cp in 1..4u64 {
            st.register_pop_peer_receipt_key(0, cp, PeerReceiptKey::generate());
        }
        st.enable_hardened_mode().expect("enable hardened mode");
        let state = Arc::new(Mutex::new(st));

        let mut batch0 = PopMiner::mine_pad_batch(0, 8, 8).unwrap();
        let commit0 = PopMiner::commit_batch(&batch0);
        let commit_msg = pop_http_commit_sign_bytes(
            0,
            0,
            commit0.pad_pages_mined,
            commit0.beaver_triples_mined,
            &commit0.page_digests,
            &commit0.batch_commitment,
            &commit0.beaver_triple_digests,
            &commit0.beaver_commitment,
        );
        let sig_commit = k0.sign_message(&commit_msg);
        let sig_hex: String = sig_commit
            .ots_sig_bytes
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let base_commit = format_pop_commit_body(&commit0);
        let signed_commit = format!(
            "{},\"validator_sig_hex\":\"{}\"}}",
            &base_commit[..base_commit.len() - 1],
            sig_hex
        );

        let r1 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", signed_commit.clone()),
        );
        assert_eq!(r1.status_code, 200, "first signed /pop/commit failed: {}", r1.body);

        // C-02: Replaying or overwriting an already-pending /pop/commit in the active epoch MUST return 409!
        let r_dup = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", signed_commit),
        );
        assert_eq!(
            r_dup.status_code, 409,
            "C-02: duplicate /pop/commit must return 409 Conflict: {}",
            r_dup.body
        );

        // C-02: Tampering `pad_pages_mined` on a signed `/pop/submit` MUST return 401 with ZERO slashing!
        let bond_before = state.lock().unwrap().tokenomics.vault(0).unwrap().bond;
        let challenge = {
            let g = state.lock().unwrap();
            g.pending_pop_commits.get(&0).unwrap().5.clone()
        };
        let proof = PopMiner::answer_challenge(&mut batch0, &challenge);
        let rcpt = BilateralDeliveryReceipt::issue_from_peer_pages(
            0,
            1,
            0,
            &batch0.pad_pages,
            8,
            commit0.beaver_commitment,
            batch0.qkd_telemetry,
            &PeerReceiptKey::generate(),
        )
        .unwrap();
        let raw_samples: Vec<Vec<u8>> = proof
            .audited_pad_samples
            .iter()
            .map(|(_, s)| s.clone())
            .collect();
        let submit_msg = pop_http_submit_sign_bytes(
            proof.validator_id,
            proof.epoch,
            proof.pad_pages_mined,
            proof.beaver_triples_mined,
            proof.audited_pad_index as u64,
            proof.audited_triple_index as u64,
            &raw_samples,
            proof.sacrificed_triple.a,
            proof.sacrificed_triple.b,
            proof.sacrificed_triple.c,
            &proof.page_digests,
            &proof.batch_commitment,
            &proof.sample_commitment_tag,
            &proof.challenged_slots_tag,
            proof.qkd_telemetry.qber.to_bits(),
            proof.qkd_telemetry.sifted_bits as u64,
            proof.qkd_telemetry.signal_yield.to_bits(),
            proof.qkd_telemetry.decoy_yield.to_bits(),
            proof.qkd_telemetry.vacuum_yield.to_bits(),
            proof.qkd_telemetry.decoy_yield_ratio.to_bits(),
            proof.qkd_telemetry.single_photon_yield_lower_bound.to_bits(),
            rcpt.counterparty_id,
            &rcpt.pages_commitment_root,
            &rcpt.beaver_commitment_root,
            &rcpt.counterparty_mac,
            1,
            1,
            "",
            Some(0),
            None,
        );
        let sig_submit = k0.sign_message(&submit_msg);
        let sig_submit_hex: String = sig_submit
            .ots_sig_bytes
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let base_submit = format_pop_submit_body(&proof, &rcpt);
        // Third-party attacker injects forged `pad_pages_mined: 999` while keeping V0's valid signature!
        let tampered_submit = format!(
            "{},\"pad_pages_mined\":999,\"difficulty_nonce\":0,\"validator_sig_hex\":\"{}\"}}",
            &base_submit[..base_submit.len() - 1],
            sig_submit_hex
        );
        let r_tamper = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/submit", tampered_submit),
        );
        assert_eq!(
            r_tamper.status_code, 401,
            "C-02: tampered pad_pages_mined must fail signature check with 401: {}",
            r_tamper.body
        );
        assert_eq!(
            state.lock().unwrap().tokenomics.vault(0).unwrap().bond,
            bond_before,
            "C-02: honest validator must NEVER be slashed when attacker tampers pad_pages_mined"
        );
    }

    #[test]
    fn test_c06_pop_commit_mitm_digest_tamper_and_epoch_zero_rejected_without_slashing() {
        let mut st = TestnetState::new(TestnetConfig::default()).unwrap();
        // Advance tokenomics epoch 0 -> 1 so active epoch is 1!
        let _ = st.tokenomics.settle_epoch();
        assert_eq!(st.tokenomics.current_epoch(), 1);
        let k0 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(0, [0x77; 32], 5);
        let k1 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(1, [0x78; 32], 4);
        let k2 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(2, [0x79; 32], 4);
        let k3 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(3, [0x7A; 32], 4);
        st.set_validator_pubkeys(vec![
            k0.public_key(),
            k1.public_key(),
            k2.public_key(),
            k3.public_key(),
        ])
        .expect("set explicit 4-validator committee");
        for cp in 1..4u64 {
            st.register_pop_peer_receipt_key(0, cp, PeerReceiptKey::generate());
        }
        st.enable_hardened_mode().expect("enable hardened mode");
        let state = Arc::new(Mutex::new(st));

        let batch = PopMiner::mine_pad_batch(0, 6, 6).unwrap();
        let commit_ep1 = PopMiner::commit_batch_for_epoch(&batch, 1);

        // 1. C-06: Submitting epoch: 0 when active epoch is 1 MUST be rejected (400), no exemption!
        let commit_ep0 = PopMiner::commit_batch_for_epoch(&batch, 0);
        let msg0 = pop_http_commit_sign_bytes(
            0,
            0,
            commit_ep0.pad_pages_mined,
            commit_ep0.beaver_triples_mined,
            &commit_ep0.page_digests,
            &commit_ep0.batch_commitment,
            &commit_ep0.beaver_triple_digests,
            &commit_ep0.beaver_commitment,
        );
        let sig0_hex = hex_encode(&k0.sign_message(&msg0).ots_sig_bytes);
        let base0 = format_pop_commit_body(&commit_ep0);
        let body0 = format!("{},\"validator_sig_hex\":\"{}\"}}", &base0[..base0.len() - 1], sig0_hex);
        let r_ep0 = TestnetServer::route_request(&state, &HttpRequest::post_json("/pop/commit", body0));
        assert_eq!(r_ep0.status_code, 400, "C-06: epoch=0 on active epoch=1 must return 400");

        // 2. C-06: Sign honest epoch-1 commitment, then have MITM mutate one entry of page_digests
        //    (keeping batch_commitment & signature unchanged) -> MUST fail with 400/401 & ZERO slash!
        let msg1 = pop_http_commit_sign_bytes(
            0,
            1,
            commit_ep1.pad_pages_mined,
            commit_ep1.beaver_triples_mined,
            &commit_ep1.page_digests,
            &commit_ep1.batch_commitment,
            &commit_ep1.beaver_triple_digests,
            &commit_ep1.beaver_commitment,
        );
        let sig1_hex = hex_encode(&k0.sign_message(&msg1).ots_sig_bytes);
        let mut tampered_commit = commit_ep1.clone();
        tampered_commit.page_digests[0][0] ^= 0xff;
        let base_tamper = format_pop_commit_body(&tampered_commit);
        let body_tamper = format!(
            "{},\"validator_sig_hex\":\"{}\"}}",
            &base_tamper[..base_tamper.len() - 1],
            sig1_hex
        );
        let bond_before = state.lock().unwrap().tokenomics.vault(0).unwrap().bond;
        let r_mitm =
            TestnetServer::route_request(&state, &HttpRequest::post_json("/pop/commit", body_tamper));
        assert!(
            r_mitm.status_code == 400 || r_mitm.status_code == 401,
            "C-06: MITM tampered page_digests must fail closed: {} {}",
            r_mitm.status_code,
            r_mitm.body
        );
        assert_eq!(
            state.lock().unwrap().tokenomics.vault(0).unwrap().bond,
            bond_before,
            "C-06: MITM tamper must never slash honest validator"
        );
    }

    #[test]
    fn test_c24_hardened_blocks_explicit_cw_mac_and_persists_auth_keys_across_restart() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_c24_persist_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: Some(dir.clone()),
            enforce_mining_anti_cartel: false,
        };

        // 1. Hardened mode MUST block explicit (pad_id, r, s) registration AND legacy CW-MAC routes!
        let mut hard = TestnetState::new(TestnetConfig::default()).unwrap();
        let hard_pks: Vec<_> = (0..4u64)
            .map(|vid| crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(vid, [0xC4 + vid as u8; 32], 4).public_key())
            .collect();
        hard.set_validator_pubkeys(hard_pks).unwrap();
        hard.enable_hardened_mode().unwrap();
        let hard_arc = Arc::new(Mutex::new(hard));
        let r_val = random_nonzero_field_elem();
        let s_val = random_field_elem();
        let r_explicit = TestnetServer::route_request(
            &hard_arc,
            &HttpRequest::post_json(
                "/account/register",
                format!(
                    "{{\"account_id\":1,\"pad_id\":1,\"r\":\"0x{:032x}\",\"s\":\"0x{:032x}\"}}",
                    r_val, s_val
                ),
            ),
        );
        assert_eq!(
            r_explicit.status_code, 403,
            "C-24: hardened mode must forbid explicit (pad_id, r, s) registration: {}",
            r_explicit.body
        );
        for (path, body) in [
            ("/tx/express", r#"{"sender":1,"recipient":2,"amount":10,"auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#),
            ("/tx/shielded", r#"{"sender":1,"recipient_bucket":0,"recipient_slot":2,"amount":10,"auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#),
            ("/balance/private", r#"{"account_id":1,"auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#),
            ("/tx/signed", r#"{"sender":1,"recipient":2,"amount":10,"nullifier":"0000000000000000000000000000000000000000000000000000000000000001","auth_pad_id":1,"auth_tag":"00000000000000000000000000000000"}"#),
        ] {
            let resp = TestnetServer::route_request(&hard_arc, &HttpRequest::post_json(path, body));
            assert_eq!(
                resp.status_code, 403,
                "C-24: hardened mode must disable legacy CW-MAC route {path}: {}",
                resp.body
            );
        }

        // 2. Dev mode with persistence: register account 1 BEFORE funding, verify already-funded
        //    account 9 cannot be claimed via CW-MAC (409), then restart from disk and prove
        //    auth_keys survived intact!
        let acct1_keys = {
            let st = Arc::new(Mutex::new(TestnetState::new(cfg.clone()).unwrap()));
            let r_reg = TestnetServer::route_request(
                &st,
                &HttpRequest::post_json("/account/register", r#"{"account_id":1,"count":3}"#),
            );
            assert_eq!(r_reg.status_code, 200);
            let keys = parse_registered_keys(&r_reg.body);
            st.lock().unwrap().faucet(1, 50_000, 0).unwrap();

            // Account 9 funded without registration MUST reject CW-MAC claim with 409!
            st.lock().unwrap().faucet(9, 10_000, 0).unwrap();
            let r_claim_funded = TestnetServer::route_request(
                &st,
                &HttpRequest::post_json("/account/register", r#"{"account_id":9,"count":2}"#),
            );
            assert_eq!(
                r_claim_funded.status_code, 409,
                "C-24: registering CW-MAC on already-funded account must fail with 409"
            );
            keys
        };

        // Reopen from disk after simulated restart: auth_keys MUST survive!
        let recovered = Arc::new(Mutex::new(TestnetState::new(cfg).unwrap()));
        // Attacker trying to hijack account 1 after restart MUST get 409 Conflict!
        let r_hijack = TestnetServer::route_request(
            &recovered,
            &HttpRequest::post_json("/account/register", r#"{"account_id":1,"count":2}"#),
        );
        assert_eq!(
            r_hijack.status_code, 409,
            "C-24: account 1 auth_keys must survive restart and block re-registration"
        );
        // Legitimate owner with pre-restart key can spend immediately!
        let (pid, r, s) = acct1_keys[0];
        let tag = compute_account_auth_tag(AUTH_DOMAIN_EXPRESS, 1, 2, 1_000, 0, pid, r, s);
        let r_spend = TestnetServer::route_request(
            &recovered,
            &HttpRequest::post_json(
                "/tx/express",
                format!(
                    "{{\"sender\":1,\"recipient\":2,\"amount\":1000,\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
                    pid,
                    hex_encode(&tag)
                ),
            ),
        );
        assert_eq!(r_spend.status_code, 200, "C-24: pre-restart auth key must work: {}", r_spend.body);
        assert_eq!(recovered.lock().unwrap().account_balance(2).unwrap().express_balance, 1_000);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_h34_uss_share_size_bounds_and_real_express_shielded_fee_debit() {
        let mut st = TestnetState::new(TestnetConfig::default()).unwrap();
        // Fund account 1 with 10,000 Express (less than 100 + 10,000 Express fee) and 500 Shielded.
        st.faucet(1, 10_000, 500).unwrap();
        // Express transfer requiring 100 + 10,000 = 10,100 MUST fail without moving funds!
        assert!(
            st.express_transfer(1, 2, 100).is_err(),
            "H-34: express_transfer must require balance >= amount + fee"
        );
        assert_eq!(st.account_balance(1).unwrap().express_balance, 10_000);
        // Shielded transfer requiring 250,000 Express fee MUST fail without moving shielded funds!
        assert!(
            st.shielded_transfer(1, 0, 2, 100).is_err(),
            "H-34: shielded_transfer must require Express balance >= 250,000 fee"
        );
        assert_eq!(st.account_balance(1).unwrap().shielded_balance, 500);
        assert_eq!(st.account_balance(2).unwrap().shielded_balance, 0);

        let state = Arc::new(Mutex::new(st));
        // H-34: Oversized share_hex (> 512 chars) and tx_id (> 128 chars) on /uss/share -> 400!
        let huge_share = "aa".repeat(400);
        let r_big_share = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/uss/share",
                format!("{{\"tx_id\":\"t1\",\"share_hex\":\"{huge_share}\"}}"),
            ),
        );
        assert_eq!(r_big_share.status_code, 400, "H-34: oversized share_hex must return 400");
        let huge_tx_id = "x".repeat(200);
        let r_big_tx = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/uss/share",
                format!("{{\"tx_id\":\"{huge_tx_id}\",\"share_hex\":\"abcd\"}}"),
            ),
        );
        assert_eq!(r_big_tx.status_code, 400, "H-34: oversized tx_id must return 400");

        // In hardened mode, legacy /uss/share Path B returns 403!
        {
            let mut g = state.lock().unwrap();
            let uss_pks: Vec<_> = (0..4u64)
                .map(|vid| crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(vid, [0xD4 + vid as u8; 32], 4).public_key())
                .collect();
            g.set_validator_pubkeys(uss_pks).unwrap();
            g.enable_hardened_mode().unwrap();
        }
        let r_hard_uss = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/uss/share", r#"{"tx_id":"t1","share_hex":"abcd"}"#),
        );
        assert_eq!(r_hard_uss.status_code, 403, "H-34: hardened /uss/share Path B must return 403");
    }

    #[test]
    fn test_h36_m15_testnet_csrf_rejection_and_faucet_shielded_redaction() {
        let server = TestnetServer::bind(TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        })
        .expect("bind server");
        let addr = server.local_addr().expect("local_addr");
        server.state().lock().unwrap().faucet(1, 0, 5000).unwrap();
        let handle = thread::spawn(move || server.serve_n_requests(4));

        // 1. H-36: text/plain POST MUST return 415 Unsupported Media Type!
        let (c_plain, _) = send_raw_bytes(
            addr,
            b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nContent-Type: text/plain\r\nContent-Length: 29\r\n\r\n{\"account_id\":1,\"express\":10}",
        );
        assert_eq!(c_plain, 415, "H-36: text/plain POST must be rejected with 415");

        // 2. H-36: Sec-Fetch-Site: cross-site MUST return 403 Forbidden!
        let (c_sec, _) = send_raw_bytes(
            addr,
            b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nSec-Fetch-Site: cross-site\r\nContent-Length: 29\r\n\r\n{\"account_id\":1,\"express\":10}",
        );
        assert_eq!(c_sec, 403, "H-36: cross-site Sec-Fetch-Site must return 403");

        // 3. H-36: Foreign Origin MUST return 403 Forbidden!
        let (c_orig, _) = send_raw_bytes(
            addr,
            b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nOrigin: https://evil.example\r\nContent-Type: application/json\r\nContent-Length: 29\r\n\r\n{\"account_id\":1,\"express\":10}",
        );
        assert_eq!(c_orig, 403, "H-36: foreign Origin must return 403");

        // 4. M-15: Legitimate JSON POST /faucet succeeds and redacts shielded_balance
        //    (defeating the 1-vern balance-oracle probe)!
        let (c_ok, _, body_ok) = send_raw_http(
            addr,
            "POST",
            "/faucet",
            r#"{"account_id":1,"express":100,"shielded":1}"#,
        );
        assert_eq!(c_ok, 200);
        assert_eq!(
            parse_json_str(&body_ok, "shielded_balance").as_deref(),
            Some("REDACTED")
        );
        assert!(
            !body_ok.contains("5001"),
            "M-15: POST /faucet must NEVER leak victim's total shielded_balance (5001): {body_ok}"
        );

        handle.join().expect("server exited cleanly");
    }

    #[test]
    fn test_r5_c13_h26_h28_m19_testnet_security_regressions() {
        use crate::ots_sig::{
            AuthTier, OtsMerkleTree, OtsSecretSeed, SignedTx, TxAuthProof, UnsignedTx,
        };
        use crate::storage::WalDeltaEvent;
        use crate::tokenomics::DEFAULT_EXPRESS_FEE;
        use crate::uss_it::{UssParams, UssSigningSlot};

        // --- 1. C-13: Validator key parsing, devnet auto-bootstrap, and strict hardened gate ---
        let dev_keys = devnet_genesis_validator_pubkeys(4);
        assert_eq!(dev_keys.len(), 4);
        let json_txt = format_validator_pubkeys_json(&dev_keys);
        let parsed_json = parse_validator_pubkeys_str(&json_txt).expect("parse JSON validator keys");
        assert_eq!(parsed_json, dev_keys);
        let line_txt: String = dev_keys
            .iter()
            .map(|pk| format!("{}:{}\n", pk.validator_id, encode_validator_pubkey_hex(pk)))
            .collect();
        let parsed_lines = parse_validator_pubkeys_str(&line_txt).expect("parse line validator keys");
        assert_eq!(parsed_lines, dev_keys);
        assert!(parse_validator_pubkeys_str("").is_err(), "empty registry must fail");
        let dup_txt = format!(
            "{}:{}\n{}:{}\n",
            dev_keys[0].validator_id,
            encode_validator_pubkey_hex(&dev_keys[0]),
            dev_keys[0].validator_id,
            encode_validator_pubkey_hex(&dev_keys[0])
        );
        assert!(parse_validator_pubkeys_str(&dup_txt).is_err(), "duplicate validator_id must fail");

        let mut st_c13 = TestnetState::new(TestnetConfig::default()).expect("init");
        assert!(
            !st_c13.validator_auth_registry.ots_keys.is_empty(),
            "C-13: TestnetState must never start with empty ValidatorAuthRegistry"
        );
        assert!(
            st_c13.enable_hardened_mode_strict().is_err(),
            "C-13/H-31: hardened mode must fail closed unless explicit non-devnet validator keys are loaded"
        );
        // H-31: Publicly derivable devnet genesis keys MUST also be rejected in hardened mode!
        st_c13
            .set_validator_pubkeys(dev_keys.clone())
            .expect("set dev keys in non-hardened mode");
        assert!(
            st_c13.enable_hardened_mode().is_err(),
            "H-31: hardened mode must reject publicly derivable devnet genesis keys"
        );
        let op_keys: Vec<HashOtsPublicKey> = (0..4u64)
            .map(|vid| {
                HashOtsValidatorKey::from_seed_with_height(vid, [0xC0 + vid as u8; 32], 4)
                    .public_key()
            })
            .collect();
        st_c13
            .set_validator_pubkeys(op_keys)
            .expect("set explicit non-devnet operator keys");
        st_c13
            .enable_hardened_mode_strict()
            .expect("hardened mode succeeds once explicit non-devnet keys are loaded");

        // --- 2. H-26: POST /tx/signed rejects amount == 0 and fee < min_fee, applies 20% burn,
        //              and POST /uss/share enforces 503 freeze + caps + burned-share pruning ---
        let seed = OtsSecretSeed::from_master_seed(&[0x5Au8; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
        let sender_pk = tree.public_key();
        let sender_addr = tree.address();
        let recip_addr = VernamAddress::from_bytes([0x6Bu8; 32]);

        let state = Arc::new(Mutex::new(TestnetState::new(TestnetConfig::default()).unwrap()));
        state
            .lock()
            .unwrap()
            .address_balances
            .insert(sender_addr, 200_000);

        let sign_ots = |unsigned: UnsignedTx, leaf_idx: u32| -> String {
            let msg = unsigned.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig = tree
                .sign_leaf_raw(&seed, leaf_idx, unsigned.domain, unsigned.chain_id, &msg)
                .unwrap();
            let signed = SignedTx {
                tx: unsigned,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: sender_pk.clone(),
                    sig,
                },
            };
            hex_encode(&signed.to_bytes())
        };

        // amount == 0 on Express -> 400 Bad Request
        let zero_amt_hex = sign_ots(
            UnsignedTx::express(
                Network::Testnet,
                sender_addr,
                recip_addr,
                0,
                DEFAULT_EXPRESS_FEE,
                0,
                100,
            ),
            0,
        );
        let r_zero_amt = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/tx/signed", format!("{{\"signed_tx_hex\":\"{zero_amt_hex}\"}}")),
        );
        assert_eq!(r_zero_amt.status_code, 400, "H-26: amount==0 must return 400: {}", r_zero_amt.body);

        // fee == 0 on Express -> 400 Bad Request
        let zero_fee_hex = sign_ots(
            UnsignedTx::express(Network::Testnet, sender_addr, recip_addr, 500, 0, 1, 100),
            1,
        );
        let r_zero_fee = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/tx/signed", format!("{{\"signed_tx_hex\":\"{zero_fee_hex}\"}}")),
        );
        assert_eq!(r_zero_fee.status_code, 400, "H-26: fee==0 must return 400: {}", r_zero_fee.body);

        // Valid Express SignedTx with DEFAULT_EXPRESS_FEE -> 200 + 20% fee burn!
        let burned_before = state.lock().unwrap().tokenomics.total_burned();
        let valid_hex = sign_ots(
            UnsignedTx::express(
                Network::Testnet,
                sender_addr,
                recip_addr,
                5_000,
                DEFAULT_EXPRESS_FEE,
                2,
                100,
            ),
            2,
        );
        let r_valid = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/tx/signed", format!("{{\"signed_tx_hex\":\"{valid_hex}\"}}")),
        );
        assert_eq!(r_valid.status_code, 200, "valid SignedTx failed: {}", r_valid.body);
        assert_eq!(parse_json_u64(&r_valid.body, "burned_vern"), Some(2_000));
        assert_eq!(
            state.lock().unwrap().tokenomics.total_burned(),
            burned_before + 2_000
        );

        // POST /uss/share enforces global cap (429) and Emergency Safety Freeze (503)!
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let slot = UssSigningSlot::generate(0, params).unwrap();
        let v_share = slot.derive_verifier_share(0).unwrap();
        let share_raw = v_share.to_bytes();
        let enroll_msg = uss_share_enrollment_message(v_share.verifier_x, &share_raw);
        let enroll_sig = tree
            .sign_leaf_raw(&seed, 3, TxDomain::KeyRotate, Network::Testnet.chain_id(), &enroll_msg)
            .unwrap();
        let uss_body = format!(
            "{{\"account_hex\":\"{}\",\"share_hex\":\"{}\",\"owner_pubkey_hex\":\"{}\",\"owner_sig_hex\":\"{}\"}}",
            sender_addr.to_hex(),
            hex_encode(&share_raw),
            hex_encode(&sender_pk.to_bytes()),
            hex_encode(&enroll_sig.to_bytes()),
        );
        // Freeze -> 503 on POST /uss/share!
        state
            .lock()
            .unwrap()
            .finality_guard
            .restore_safety_freeze([1u64], Some("h26 freeze".into()), true);
        let r_uss_frozen = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/uss/share", uss_body.clone()),
        );
        assert_eq!(
            r_uss_frozen.status_code, 503,
            "H-26: POST /uss/share Path A must return 503 when frozen"
        );
        let r_uss_b_frozen = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/uss/share", r#"{"tx_id":"t1","share_hex":"abcd"}"#),
        );
        assert_eq!(
            r_uss_b_frozen.status_code, 503,
            "H-26: POST /uss/share Path B must return 503 when frozen"
        );

        // --- 3. M-19: Sequence-bound chain.snap + aux_state.bin mismatch rejected & full WAL replay ---
        let dir = std::env::temp_dir().join(format!(
            "vernam_m19_wal_aux_test_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = TestnetConfig {
            data_dir: Some(dir.clone()),
            ..TestnetConfig::default()
        };
        {
            let mut st = TestnetState::new(cfg.clone()).unwrap();
            st.faucet(1, 50_000, 1_000).unwrap();
            let burned_snap = st.tokenomics.total_burned();
            // Append an uncompacted WAL ExpressTransfer + ShieldedBucketUpdate without calling persist_snapshot.
            let mut updated_slots = Vec::new();
            let bucket_shares = st.shielded_ledger.bucket_shares(0).unwrap();
            updated_slots.push(PersistedShieldedSlot {
                bucket_id: 0,
                slot_id: 1,
                shares: bucket_shares[1].clone(),
            });
            let store = st.store.as_mut().unwrap();
            store
                .append_wal(&WalDeltaEvent::ExpressTransfer {
                    sender: 1,
                    recipient: 2,
                    amount: 1_000,
                    sender_nonce: 7,
                    block_height: st.blocks_finalized + 1,
                    next_page_id: st.next_page_id + 5,
                    fee_burned: 2_000,
                })
                .unwrap();
            store
                .append_wal(&WalDeltaEvent::ShieldedBucketUpdate {
                    bucket_id: 0,
                    pss_epoch: 3,
                    slots: updated_slots,
                    fee_burned: 50_000,
                })
                .unwrap();
            assert_eq!(st.tokenomics.total_burned(), burned_snap);
        }
        // Reopen: WAL replay must restore sender_nonces (7), tokenomics fee burns (+52_000), and pss_epoch (3)!
        let replayed = TestnetState::new(cfg.clone()).expect("M-19 WAL replay reopen");
        assert_eq!(replayed.sender_nonces.get(&1).copied(), Some(7));
        assert_eq!(replayed.tokenomics.total_burned(), 52_000);
        assert_eq!(replayed.shielded_ledger.epoch(), 3);
        drop(replayed);

        // Corrupt sequence binding by saving a new chain.snap without updating aux_state.bin -> MUST fail closed!
        {
            let mut store = CrashSafeChainStore::open(&dir).unwrap();
            let (snap_opt, _) = store.load_latest().unwrap();
            let mut next_snap = snap_opt.unwrap();
            next_snap.blocks_finalized += 1;
            store.save_snapshot(&next_snap).unwrap();
        }
        let err_mismatch = match TestnetState::new(cfg) {
            Ok(_) => panic!("M-19: mismatched chain.snap vs aux_state.bin must fail closed"),
            Err(e) => e,
        };
        assert!(
            err_mismatch.contains("M-19 persistence mismatch"),
            "M-19: mismatched chain.snap vs aux_state.bin must fail closed, got: {err_mismatch}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_h27_m23_l14_testnet_atomic_persist_announce_hardening_and_exact_fee() {
        use crate::ots_sig::{
            AuthTier, OtsMerkleTree, OtsSecretSeed, SignedTx, TxAuthProof, UnsignedTx,
        };

        // --- 1. H-27: Crash-atomic TestnetState::persist_snapshot across chain.snap + aux_state.bin ---
        let dir = std::env::temp_dir().join(format!(
            "vernam_h27_testnet_atomic_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = TestnetConfig {
            data_dir: Some(dir.clone()),
            ..TestnetConfig::default()
        };

        // Phase 1 crash simulation: stage aux_state.staged for next_epoch WITHOUT updating chain.snap.
        let blocks_v1: u64;
        {
            let mut st = TestnetState::new(cfg.clone()).expect("init persisted testnet");
            st.faucet(1, 25_000, 500).unwrap();
            st.persist_snapshot();
            blocks_v1 = st.blocks_finalized;

            // Simulate Phase 1 completing and crashing BEFORE Phase 2 writes chain.snap:
            st.blocks_finalized += 10;
            let snap_next = st.export_snapshot();
            let next_ep = st.store.as_ref().unwrap().next_snapshot_epoch().unwrap();
            let commit_next = compute_snapshot_aux_commitment(next_ep, &snap_next);
            let staged_bytes = st.encode_aux_state(next_ep, snap_next.blocks_finalized, commit_next);
            st.store
                .as_mut()
                .unwrap()
                .save_aux_blob("aux_state.staged", &staged_bytes)
                .unwrap();
        }
        // Recovery MUST cleanly resume at blocks_v1 (ignoring uncommitted aux_state.staged)!
        {
            let st_rec1 = TestnetState::new(cfg.clone()).expect("H-27 Phase-1 crash must recover");
            assert_eq!(st_rec1.blocks_finalized, blocks_v1);
        }

        // Phase 2 crash simulation: stage aux_state.staged AND commit chain.snap, crashing BEFORE
        // Phase 3 promotes aux_state.bin!
        let blocks_v2 = blocks_v1 + 5;
        {
            let mut st = TestnetState::new(cfg.clone()).expect("reopen for phase-2 crash");
            st.blocks_finalized = blocks_v2;
            let snap_v2 = st.export_snapshot();
            let next_ep = st.store.as_ref().unwrap().next_snapshot_epoch().unwrap();
            let commit_v2 = compute_snapshot_aux_commitment(next_ep, &snap_v2);
            let staged_bytes = st.encode_aux_state(next_ep, snap_v2.blocks_finalized, commit_v2);
            st.store
                .as_mut()
                .unwrap()
                .save_aux_blob("aux_state.staged", &staged_bytes)
                .unwrap();
            st.store.as_mut().unwrap().save_snapshot(&snap_v2).unwrap();
            // Crash BEFORE Phase 3 (`save_aux_blob("aux_state.bin", ...)`)!
        }
        // Recovery MUST promote MAC-verified matching aux_state.staged -> aux_state.bin cleanly!
        {
            let st_rec2 = TestnetState::new(cfg.clone()).expect("H-27 Phase-2 crash must recover");
            assert_eq!(st_rec2.blocks_finalized, blocks_v2);
        }
        let _ = std::fs::remove_dir_all(&dir);

        // --- 2. M-23: POST /p2p/announce forbids overwrites & starts verified_healthy = false ---
        let state = Arc::new(Mutex::new(
            TestnetState::new(TestnetConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                num_buckets: 2,
                max_accounts: 32,
                data_dir: None,
                enforce_mining_anti_cartel: false,
            })
            .expect("init state"),
        ));
        let ann1 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/announce",
                r#"{"addr":"198.51.100.42:9001","node_id":42,"height":10,"pop_score":250}"#,
            ),
        );
        assert_eq!(ann1.status_code, 200);
        // Unprobed peer MUST NOT appear as `"healthy":true` in GET /p2p/peers!
        let peers_resp = TestnetServer::route_request(&state, &HttpRequest::get("/p2p/peers"));
        assert_eq!(peers_resp.status_code, 200);
        assert!(
            !peers_resp.body.contains("198.51.100.42:9001"),
            "M-23: unprobed peer must NEVER be advertised as healthy: {}",
            peers_resp.body
        );
        // Re-announcing same addr with different metadata MUST NOT overwrite node_id/height/pop_score!
        let ann_overwrite = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/announce",
                r#"{"addr":"198.51.100.42:9001","node_id":999,"height":99999,"pop_score":1}"#,
            ),
        );
        assert_eq!(ann_overwrite.status_code, 200);
        {
            let g = state.lock().unwrap();
            let rec = g.external_peers.get("198.51.100.42:9001").unwrap();
            assert_eq!(rec.node_id, 42, "M-23: announce must not overwrite node_id");
            assert_eq!(rec.height, 10, "M-23: announce must not overwrite height");
            assert_eq!(rec.pop_score, 250, "M-23: announce must not overwrite pop_score");
            assert!(!rec.verified_healthy, "M-23: unprobed peer must have verified_healthy=false");
        }
        // Outbound reachability probe against a real live HTTP /health listener promotes verified_healthy = true!
        let live_listener = TcpListener::bind("127.0.0.1:0").expect("bind live peer");
        let live_peer_addr = live_listener.local_addr().unwrap().to_string();
        let peer_handle = thread::spawn(move || {
            if let Ok((mut s, _)) = live_listener.accept() {
                let mut req_buf = [0u8; 256];
                let _ = s.read(&mut req_buf);
                let _ = s.write_all(
                    b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 15\r\n\r\n{\"status\":\"ok\"}",
                );
                let _ = s.flush();
            }
        });
        let ann_live = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/announce",
                format!("{{\"addr\":\"{live_peer_addr}\",\"node_id\":77,\"height\":3}}"),
            ),
        );
        assert_eq!(ann_live.status_code, 200);
        assert!(
            !TestnetServer::route_request(&state, &HttpRequest::get("/p2p/peers"))
                .body
                .contains(&live_peer_addr),
            "M-23: live peer must still be hidden before outbound reachability probe"
        );
        assert!(
            TestnetServer::probe_external_peer_health(&state, &live_peer_addr),
            "M-23: outbound reachability probe to live peer must succeed"
        );
        let _ = peer_handle.join();
        let peers_after = TestnetServer::route_request(&state, &HttpRequest::get("/p2p/peers"));
        assert!(
            peers_after.body.contains(&live_peer_addr),
            "M-23: verified reachable peer must appear in GET /p2p/peers: {}",
            peers_after.body
        );

        // --- 3. L-14: POST /tx/signed rejects fee overpayment & preserves exact supply conservation ---
        let seed_s = OtsSecretSeed::from_master_seed(&[0x77; 32]);
        let tree_s = OtsMerkleTree::from_seed(&seed_s, seed_s.derive_pub_seed(), 4).unwrap();
        let sender_pk = tree_s.public_key();
        let sender_addr = tree_s.address();
        let recip_addr = VernamAddress::from_bytes([0x88; 32]);
        let exact_express_fee = {
            let mut g = state.lock().unwrap();
            g.address_balances.insert(sender_addr, 500_000);
            g.tokenomics
                .config()
                .fee_schedule
                .breakdown(FeeLane::Express)
                .total_fee
        };
        let sign_ots = |unsigned: UnsignedTx, leaf_idx: u32| -> String {
            let msg = unsigned.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig = tree_s
                .sign_leaf_raw(&seed_s, leaf_idx, unsigned.domain, unsigned.chain_id, &msg)
                .unwrap();
            let signed = SignedTx {
                tx: unsigned,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: sender_pk.clone(),
                    sig,
                },
            };
            hex_encode(&signed.to_bytes())
        };

        // Fee overpayment (exact_express_fee + 5_000) MUST be rejected with 400 (no silent vern destruction)!
        let overpay_hex = sign_ots(
            UnsignedTx::express(
                Network::Testnet,
                sender_addr,
                recip_addr,
                10_000,
                exact_express_fee + 5_000,
                0,
                100,
            ),
            0,
        );
        let resp_over = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/tx/signed", format!("{{\"signed_tx_hex\":\"{overpay_hex}\"}}")),
        );
        assert_eq!(
            resp_over.status_code, 400,
            "L-14: fee overpayment must be rejected with 400: {}",
            resp_over.body
        );
        assert_eq!(
            state.lock().unwrap().address_balances.get(&sender_addr).copied(),
            Some(500_000),
            "L-14: sender balance must be untouched after overpayment rejection"
        );

        // Exact lane fee MUST succeed (200 OK) and keep circulating + burned == minted exact!
        let exact_hex = sign_ots(
            UnsignedTx::express(
                Network::Testnet,
                sender_addr,
                recip_addr,
                10_000,
                exact_express_fee,
                1,
                100,
            ),
            1,
        );
        let resp_ok = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/tx/signed", format!("{{\"signed_tx_hex\":\"{exact_hex}\"}}")),
        );
        assert_eq!(
            resp_ok.status_code, 200,
            "L-14: exact lane fee SignedTx must succeed: {}",
            resp_ok.body
        );
        let g = state.lock().unwrap();
        assert_eq!(
            g.address_balances.get(&sender_addr).copied(),
            Some(500_000 - 10_000 - exact_express_fee)
        );
        assert_eq!(g.address_balances.get(&recip_addr).copied(), Some(10_000));
        assert_eq!(
            g.tokenomics.circulating_supply() + g.tokenomics.total_burned(),
            g.tokenomics.total_minted(),
            "L-14: exact supply conservation invariant must hold"
        );
    }

    #[test]
    fn test_r7_h29_h30_h31_h34_h35_m23_l11_testnet_regressions() {
        use crate::safety_finality::{
            BlockHeader, EquivocationProof, HashOtsValidatorKey, QuorumCertificate, VotePhase,
        };

        // 1. H-30: Installing 10 validator pubkeys resizes FinalityGuard to N=10 (3-of-10 QC fails!).
        let ten_keys: Vec<HashOtsValidatorKey> = (0..10u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x60 + vid as u8; 32], 4))
            .collect();
        let ten_pks: Vec<HashOtsPublicKey> = ten_keys.iter().map(|k| k.public_key()).collect();
        {
            let mut st = TestnetState::new(TestnetConfig::default()).unwrap();
            st.set_validator_pubkeys(ten_pks.clone()).unwrap();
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
            let TestnetState {
                finality_guard,
                validator_auth_registry,
                ..
            } = &mut st;
            assert!(
                finality_guard
                    .check_and_lock_header(&h1, &qc_3, validator_auth_registry)
                    .is_err(),
                "H-30: 3-of-10 QC must fail after FinalityGuard resizes to N=10"
            );
        }

        // 2. H-31: enable_hardened_mode rejects both implicit devnet keys AND explicitly passed devnet keys!
        {
            let mut st = TestnetState::new(TestnetConfig::default()).unwrap();
            assert!(st.enable_hardened_mode().is_err(), "H-31: default devnet keys must be rejected");
            assert!(
                st.validator_auth_registry.ots_keys.is_empty(),
                "H-31: failed enable_hardened_mode must clear devnet keys"
            );
            st.set_validator_pubkeys(devnet_genesis_validator_pubkeys(4))
                .unwrap();
            assert!(
                st.enable_hardened_mode().is_err(),
                "H-31: explicit devnet genesis keys must also be rejected in hardened mode"
            );
        }

        // 3. H-34: POST /account/register ots_root MUST reject funded accounts, already CW-MAC-registered
        //    accounts, AND safety-frozen nodes!
        {
            let state = Arc::new(Mutex::new(TestnetState::new(TestnetConfig::default()).unwrap()));
            // Fund account 2 without registering it.
            state.lock().unwrap().faucet(2, 500, 0).unwrap();
            let ots_hex = "cd".repeat(32);
            let r_funded = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/account/register",
                    format!("{{\"account_id\":2,\"ots_root\":\"{ots_hex}\"}}"),
                ),
            );
            assert_eq!(
                r_funded.status_code, 409,
                "H-34: ots_root squatting on funded account must return 409: {}",
                r_funded.body
            );
            // Register account 3 with CW-MAC first, then attempt ots_root lockout -> 409!
            let r_cw = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/account/register", r#"{"account_id":3,"count":2}"#),
            );
            assert_eq!(r_cw.status_code, 200);
            let r_lockout = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/account/register",
                    format!("{{\"account_id\":3,\"ots_root\":\"{ots_hex}\"}}"),
                ),
            );
            assert_eq!(
                r_lockout.status_code, 409,
                "H-34: ots_root lockout on CW-MAC registered account must return 409: {}",
                r_lockout.body
            );
            // Freeze node -> ots_root on fresh account 4 must return 503!
            state.lock().unwrap().finality_guard.restore_safety_freeze(
                [0u64, 1u64],
                Some("H-34 freeze test".to_string()),
                true,
            );
            let r_frozen = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/account/register",
                    format!("{{\"account_id\":4,\"ots_root\":\"{ots_hex}\"}}"),
                ),
            );
            assert_eq!(
                r_frozen.status_code, 503,
                "H-34: ots_root registration under safety freeze must return 503: {}",
                r_frozen.body
            );
        }

        // 4. H-29 & H-35: Uncached DNS hostname rejected immediately without blocking DNS,
        //    and permanently stored resolved_ip enforces /24 eclipse cap!
        {
            let state = Arc::new(Mutex::new(TestnetState::new(TestnetConfig::default()).unwrap()));
            let r_dns = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/p2p/announce",
                    r#"{"addr":"nonexistent-r7-h35.invalid:8080","node_id":77}"#,
                ),
            );
            assert_eq!(
                r_dns.status_code, 400,
                "H-35: uncached DNS hostname must be rejected non-blockingly with 400: {}",
                r_dns.body
            );
            // Insert 4 peers in 203.0.113.0/24 under hostname keys with permanently stored resolved_ip,
            // then announce a 5th peer in 203.0.113.0/24 -> MUST hit eclipse cap even with empty cache!
            {
                let mut g = state.lock().unwrap();
                for i in 1..=MAX_PEERS_PER_SUBNET {
                    g.external_peers.insert(
                        format!("peer{i}.example.net:8080"),
                        ExternalPeerRecord {
                            node_id: i as u64,
                            height: 0,
                            pop_score: 100,
                            qber: 0.0,
                            verified_healthy: false,
                            resolved_ip: Some(IpAddr::V4(std::net::Ipv4Addr::new(
                                203, 0, 113, i as u8,
                            ))),
                            announced_at_secs: now_unix_secs(),
                            last_probe_secs: 0,
                            consecutive_failures: 0,
                        },
                    );
                }
            }
            let r_cap = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/p2p/announce",
                    r#"{"addr":"203.0.113.99:8080","node_id":99}"#,
                ),
            );
            assert_eq!(
                r_cap.status_code, 400,
                "H-29: permanently stored resolved_ip must enforce /24 eclipse cap: {}",
                r_cap.body
            );
        }

        // 5. M-23: seen_fraud_proof_ids persists across restart in aux_state.bin so replaying an
        //    historical EquivocationProof returns duplicate and NEVER slashes validator again!
        {
            let dir = std::env::temp_dir().join(format!(
                "vernam_m23_fraud_persist_{}_{}",
                std::process::id(),
                random_field_elem() as u64
            ));
            let _ = std::fs::remove_dir_all(&dir);
            let cfg = TestnetConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                num_buckets: 4,
                max_accounts: 64,
                data_dir: Some(dir.clone()),
                enforce_mining_anti_cartel: false,
            };
            let op_keys: Vec<HashOtsValidatorKey> = (0..4u64)
                .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x70 + vid as u8; 32], 4))
                .collect();
            let op_pks: Vec<HashOtsPublicKey> = op_keys.iter().map(|k| k.public_key()).collect();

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
            let proof = EquivocationProof {
                validator_id: 0,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: Some(VotePhase::Commit),
                sig_a: op_keys[0].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                sig_b: op_keys[0].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                header_b: hb,
            };
            let proof_hex = hex_encode(&proof.to_compact_bytes().unwrap());
            let body = format!("{{\"proof_hex\":\"{proof_hex}\"}}");

            let bond_after_first = {
                let mut st = TestnetState::new(cfg.clone()).unwrap();
                st.set_validator_pubkeys(op_pks.clone()).unwrap();
                let st_arc = Arc::new(Mutex::new(st));
                let r1 = TestnetServer::route_request(
                    &st_arc,
                    &HttpRequest::post_json("/fraud/submit", body.clone()),
                );
                assert_eq!(r1.status_code, 200, "first fraud submit must succeed: {}", r1.body);
                assert!(r1.body.contains("verified_and_slashed") || r1.body.contains("slashed"));
                st_arc.lock().unwrap().tokenomics.vault(0).unwrap().bond
            };

            // Restart from disk and replay the exact same EquivocationProof -> MUST return duplicate!
            {
                let mut st2 = TestnetState::new(cfg).unwrap();
                st2.set_validator_pubkeys(op_pks).unwrap();
                let st2_arc = Arc::new(Mutex::new(st2));
                let r2 = TestnetServer::route_request(
                    &st2_arc,
                    &HttpRequest::post_json("/fraud/submit", body),
                );
                assert_eq!(r2.status_code, 200, "replayed fraud submit: {}", r2.body);
                assert!(
                    r2.body.contains("\"status\":\"duplicate\""),
                    "M-23: replayed fraud proof after restart must be deduplicated: {}",
                    r2.body
                );
                assert_eq!(
                    st2_arc.lock().unwrap().tokenomics.vault(0).unwrap().bond,
                    bond_after_first,
                    "M-23: replayed fraud proof after restart must NOT re-slash validator"
                );
            }
            let _ = std::fs::remove_dir_all(&dir);
        }
    }

    #[test]
    fn test_r8_crit01_high06_med05_testnet_regressions() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_r8_testnet_reg_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = TestnetConfig {
            data_dir: Some(dir.clone()),
            ..TestnetConfig::default()
        };
        let st = TestnetState::new(cfg).unwrap();
        // CRIT-01: TestnetState with data_dir MUST initialize Ring 2 DurableKernel MANIFEST.current!
        assert!(
            dir.join("nest_durable_kernel").join("MANIFEST.current").exists(),
            "CRIT-01: TestnetState must back persistence with vernam_persist::DurableKernel"
        );
        let st_arc = Arc::new(Mutex::new(st));

        // MED-05: Unauthenticated POST /pop/commit with valid commitments MUST return 401 BEFORE
        // fixing current_epoch_beacon!
        let page_d = [0x11u8; 32];
        let beaver_d = [0x33u8; 32];
        let batch_c = compute_pages_sha3_root(0, 0, &[page_d]);
        let beaver_c = compute_beaver_sha3_root(0, 0, &[beaver_d]);
        let bad_pop = format!(
            "{{\"validator_id\":0,\"epoch\":0,\"pad_pages_mined\":1,\"beaver_triples_mined\":1,\"page_digests\":[\"{}\"],\"batch_commitment\":\"{}\",\"beaver_triple_digests\":[\"{}\"],\"beaver_commitment\":\"{}\"}}",
            hex_encode(&page_d),
            hex_encode(&batch_c),
            hex_encode(&beaver_d),
            hex_encode(&beaver_c),
        );
        let r_pop = TestnetServer::route_request(
            &st_arc,
            &HttpRequest::post_json("/pop/commit", bad_pop),
        );
        assert_eq!(
            r_pop.status_code, 401,
            "MED-05: unauthenticated /pop/commit must return 401, got {}",
            r_pop.body
        );
        assert!(
            st_arc.lock().unwrap().current_epoch_beacon.is_none(),
            "MED-05: unauthenticated /pop/commit must NOT trigger beacon or fix current_epoch_beacon!"
        );

        // HIGH-06: POST /tx/signed with TxDomain::Shielded MUST return 501 without deducting fees!
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed, UnsignedTx};
        let seed = OtsSecretSeed::from_master_seed(&[0x66u8; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
        st_arc
            .lock()
            .unwrap()
            .address_balances
            .insert(tree.address(), 75_000);
        let shielded_u = UnsignedTx::shielded(
            Network::Testnet,
            tree.address(),
            [0xDEu8; 32],
            5_000,
            1,
            0,
        );
        let sig = tree
            .sign_leaf_raw(
                &seed,
                0,
                TxDomain::Shielded,
                Network::Testnet.chain_id(),
                &shielded_u.canonical_signing_bytes(),
            )
            .unwrap();
        let signed = SignedTx {
            tx: shielded_u,
            auth: crate::ots_sig::TxAuthProof::OtsHash {
                sender_pubkey: tree.public_key(),
                sig,
            },
        };
        let body = format!("{{\"signed_tx_hex\":\"{}\"}}", hex_encode(&signed.to_bytes()));
        let r_sh = TestnetServer::route_request(
            &st_arc,
            &HttpRequest::post_json("/tx/signed", body),
        );
        assert_eq!(
            r_sh.status_code, 501,
            "HIGH-06: shielded /tx/signed must return 501, got {}",
            r_sh.body
        );
        assert_eq!(
            st_arc
                .lock()
                .unwrap()
                .address_balances
                .get(&tree.address())
                .copied(),
            Some(75_000),
            "HIGH-06: sender balance must NOT be debited on rejected shielded /tx/signed"
        );

        drop(st_arc);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r9_crit03_crit04_high08_high10_testnet_regressions() {
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed, TxAuthProof, TxDomain, UnsignedTx};
        use crate::uss_it::{UssParams, UssSigningSlot};

        // CRIT-04: `refill_explicit` binds `(r, s)` into CW-MAC under `AUTH_DOMAIN_REGISTER_EXPLICIT`
        // so MITM key replacement AND cross-mode `refill_generated` replay both fail!
        let mut book = AccountAuthKeyBook::default();
        let initial = book.register_new_generated(7, 4).unwrap();
        let (auth_pad, auth_r, auth_s) = initial[0];
        let good_r = 0x1111_2222_3333_4444u128;
        let good_s = 0x5555_6666_7777_8888u128;
        let evil_r = 0x9999_AAAA_BBBB_CCCCu128;
        let (b_lo, b_hi) = compute_explicit_register_binding(7, 50, good_r, good_s);
        let valid_explicit_tag = compute_account_auth_tag(
            AUTH_DOMAIN_REGISTER_EXPLICIT,
            7,
            50,
            b_lo,
            b_hi,
            auth_pad,
            auth_r,
            auth_s,
        );
        // MITM swapping r -> evil_r MUST fail!
        assert!(
            book.refill_explicit(7, 50, evil_r, good_s, auth_pad, &valid_explicit_tag)
                .is_err(),
            "CRIT-04: MITM swapping r in refill_explicit must fail MAC check"
        );
        // Cross-mode replay: generated tag for count=50 MUST fail in refill_explicit!
        let (auth_pad2, auth_r2, auth_s2) = initial[1];
        let gen_tag = compute_account_auth_tag(
            AUTH_DOMAIN_REGISTER_GENERATED,
            7,
            50,
            0,
            0,
            auth_pad2,
            auth_r2,
            auth_s2,
        );
        assert!(
            book.refill_explicit(7, 50, good_r, good_s, auth_pad2, &gen_tag)
                .is_err(),
            "CRIT-04: cross-mode refill_generated tag must fail in refill_explicit"
        );
        // Genuine explicit refill with valid binding tag succeeds!
        let (auth_pad3, auth_r3, auth_s3) = initial[2];
        let valid_tag3 = compute_account_auth_tag(
            AUTH_DOMAIN_REGISTER_EXPLICIT,
            7,
            50,
            b_lo,
            b_hi,
            auth_pad3,
            auth_r3,
            auth_s3,
        );
        book.refill_explicit(7, 50, good_r, good_s, auth_pad3, &valid_tag3)
            .expect("CRIT-04: genuine bound explicit refill must succeed");

        // CRIT-03 & HIGH-10: Persist `required_tiers` + `burned_slots` via VTNAUX06 across reboot,
        // AND reject zero-balance unauthenticated `POST /uss/share` DoS with 402!
        let dir = std::env::temp_dir().join(format!("vernam_r9_crit03_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = TestnetConfig {
            data_dir: Some(dir.clone()),
            ..TestnetConfig::default()
        };
        let seed = OtsSecretSeed::from_master_seed(&[0xC3; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
        let sender_addr = tree.address();
        let recip_addr = VernamAddress::from_bytes([0xD4; 32]);

        let params = UssParams::full_dishonest_majority(4).unwrap();
        let slot = UssSigningSlot::generate(0, params).unwrap();
        let v_share = slot.derive_verifier_share(0).unwrap();
        let share_raw = v_share.to_bytes();
        let enroll_msg = uss_share_enrollment_message(v_share.verifier_x, &share_raw);
        let enroll_sig = tree
            .sign_leaf_raw(&seed, 0, TxDomain::KeyRotate, Network::Testnet.chain_id(), &enroll_msg)
            .unwrap();
        let uss_body = format!(
            "{{\"account_hex\":\"{}\",\"share_hex\":\"{}\",\"owner_pubkey_hex\":\"{}\",\"owner_sig_hex\":\"{}\"}}",
            sender_addr.to_hex(),
            hex_encode(&share_raw),
            hex_encode(&tree.public_key().to_bytes()),
            hex_encode(&enroll_sig.to_bytes()),
        );
        {
            let st_arc = Arc::new(Mutex::new(TestnetState::new(cfg.clone()).unwrap()));
            // HIGH-10: Unfunded account (balance 0) MUST be rejected with 402!
            let r_unfunded = TestnetServer::route_request(
                &st_arc,
                &HttpRequest::post_json("/uss/share", uss_body.clone()),
            );
            assert_eq!(
                r_unfunded.status_code, 402,
                "HIGH-10: zero-balance POST /uss/share must return 402: {}",
                r_unfunded.body
            );

            // Fund address and enroll USS share, then spend a HybridDual tx burning slot 0!
            st_arc.lock().unwrap().address_balances.insert(sender_addr, 100_000);
            let r_ok = TestnetServer::route_request(
                &st_arc,
                &HttpRequest::post_json("/uss/share", uss_body.clone()),
            );
            assert_eq!(r_ok.status_code, 200, "funded /uss/share failed: {}", r_ok.body);

            let u_tx = UnsignedTx::express(
                Network::Testnet,
                sender_addr,
                recip_addr,
                5_000,
                10_000,
                1,
                0,
            );
            let sign_bytes = u_tx.canonical_signing_bytes_for_tier(crate::ots_sig::AuthTier::HybridDual);
            let ots_sig = tree
                .sign_leaf_raw(&seed, 1, TxDomain::Express, Network::Testnet.chain_id(), &sign_bytes)
                .unwrap();
            let uss_limbs = u_tx.to_uss_limbs_for_tier(0, crate::ots_sig::AuthTier::HybridDual);
            let uss_sig = slot.sign_and_consume(&uss_limbs);
            let hybrid_tx = SignedTx {
                tx: u_tx,
                auth: TxAuthProof::HybridDual {
                    sender_pubkey: tree.public_key(),
                    ots_sig,
                    uss_sig,
                },
            };
            let r_hyb = TestnetServer::route_request(
                &st_arc,
                &HttpRequest::post_json(
                    "/tx/signed",
                    format!("{{\"signed_tx_hex\":\"{}\"}}", hex_encode(&hybrid_tx.to_bytes())),
                ),
            );
            assert_eq!(r_hyb.status_code, 200, "HybridDual tx failed: {}", r_hyb.body);
        }

        // Reboot TestnetState from disk!
        {
            let st_reborn = Arc::new(Mutex::new(TestnetState::new(cfg.clone()).unwrap()));
            // CRIT-03 (1): Plain OtsHash downgrade tx MUST be rejected with 401 after reboot!
            let u_down = UnsignedTx::express(
                Network::Testnet,
                sender_addr,
                recip_addr,
                5_000,
                10_000,
                2,
                0,
            );
            let ots_down = tree
                .sign_leaf_raw(
                    &seed,
                    2,
                    TxDomain::Express,
                    Network::Testnet.chain_id(),
                    &u_down.canonical_signing_bytes(),
                )
                .unwrap();
            let down_tx = SignedTx {
                tx: u_down,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: tree.public_key(),
                    sig: ots_down,
                },
            };
            let r_down = TestnetServer::route_request(
                &st_reborn,
                &HttpRequest::post_json(
                    "/tx/signed",
                    format!("{{\"signed_tx_hex\":\"{}\"}}", hex_encode(&down_tx.to_bytes())),
                ),
            );
            assert_eq!(
                r_down.status_code, 401,
                "CRIT-03: post-restart HybridDual -> OtsHash downgrade must fail with 401: {}",
                r_down.body
            );

            // CRIT-03 (2): Re-installing burned slot_id=0 after reboot MUST fail!
            let enroll_sig2 = tree
                .sign_leaf_raw(&seed, 3, TxDomain::KeyRotate, Network::Testnet.chain_id(), &enroll_msg)
                .unwrap();
            let uss_reinstall = format!(
                "{{\"account_hex\":\"{}\",\"share_hex\":\"{}\",\"owner_pubkey_hex\":\"{}\",\"owner_sig_hex\":\"{}\"}}",
                sender_addr.to_hex(),
                hex_encode(&share_raw),
                hex_encode(&tree.public_key().to_bytes()),
                hex_encode(&enroll_sig2.to_bytes()),
            );
            let r_reinstall = TestnetServer::route_request(
                &st_reborn,
                &HttpRequest::post_json("/uss/share", uss_reinstall),
            );
            assert_eq!(
                r_reinstall.status_code, 400,
                "CRIT-03: burned USS slot must remain burned after reboot: {}",
                r_reinstall.body
            );

            // HIGH-08: Hardened mode forbids unilateral POST /tx/signed Path A with 403!
            {
                let mut g = st_reborn.lock().unwrap();
                let hard_pks: Vec<_> = (0..4u64)
                    .map(|vid| {
                        crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                            vid,
                            [0xF1 + vid as u8; 32],
                            4,
                        )
                        .public_key()
                    })
                    .collect();
                g.set_validator_pubkeys(hard_pks).unwrap();
                g.enable_hardened_mode().unwrap();
            }
            let r_hard = TestnetServer::route_request(
                &st_reborn,
                &HttpRequest::post_json(
                    "/tx/signed",
                    format!("{{\"signed_tx_hex\":\"{}\"}}", hex_encode(&down_tx.to_bytes())),
                ),
            );
            assert_eq!(r_hard.status_code, 403, "HIGH-08: hardened /tx/signed Path A must return 403");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r10_h4_h5_m4_testnet_regressions() {
        // M-4: Security headers (X-Frame-Options, Referrer-Policy, CSP frame-ancestors, Cache-Control)
        // AND zero inline onclick/onchange/oninput handlers in VERNAM_EXPLORER_HTML!
        let html_resp = HttpResponse::html(VERNAM_EXPLORER_HTML.to_string()).to_http_bytes();
        let html_str = String::from_utf8(html_resp).unwrap();
        assert!(html_str.contains("X-Frame-Options: DENY"));
        assert!(html_str.contains("Referrer-Policy: no-referrer"));
        assert!(html_str.contains("frame-ancestors 'none'"));
        assert!(html_str.contains("Cache-Control: no-store"));
        assert!(!VERNAM_EXPLORER_HTML.contains("onclick="));
        assert!(!VERNAM_EXPLORER_HTML.contains("onchange="));
        assert!(!VERNAM_EXPLORER_HTML.contains("oninput="));

        // H-5: shielded_transfer MUST NOT mutate shielded_ledger when < 3 BFT validators are online!
        let mut st = TestnetState::new(TestnetConfig::default()).unwrap();
        st.faucet(1, 50_000, 500).unwrap();
        let before_s1 = st.shielded_ledger.reconstruct_balance(1).unwrap();
        let before_s2 = st.shielded_ledger.reconstruct_balance(2).unwrap();
        st.bft.validators[2].online = false;
        st.bft.validators[3].online = false;
        assert!(
            st.shielded_transfer(1, 0, 2, 100).is_err(),
            "H-5: shielded_transfer must fail when < 3 BFT validators are online"
        );
        assert_eq!(
            st.shielded_ledger.reconstruct_balance(1).unwrap(),
            before_s1,
            "H-5: sender shielded balance must remain untouched on BFT quorum failure"
        );
        assert_eq!(
            st.shielded_ledger.reconstruct_balance(2).unwrap(),
            before_s2,
            "H-5: recipient shielded balance must remain untouched on BFT quorum failure"
        );

        // H-4: Path B nullifier MUST NOT poison Path A spent_nullifiers!
        st.bft.validators[2].online = true;
        st.bft.validators[3].online = true;
        let state = Arc::new(Mutex::new(st));
        let victim_nullifier = [0xEEu8; 32];
        let (pad_id, tag) = {
            let mut g = state.lock().unwrap();
            let (pid, r, s) = (1001u64, random_nonzero_field_elem(), random_field_elem());
            g.auth_keys.register_new_explicit(1, pid, r, s).unwrap();
            let t = compute_account_auth_tag(AUTH_DOMAIN_EXPRESS, 1, 2, 50, 0, pid, r, s);
            (pid, t)
        };
        let resp = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/tx/signed",
                format!(
                    "{{\"sender\":1,\"recipient\":2,\"amount\":50,\"nullifier\":\"{}\",\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
                    hex_encode(&victim_nullifier),
                    pad_id,
                    hex_encode(&tag)
                ),
            ),
        );
        assert_eq!(resp.status_code, 200);
        assert!(
            !state
                .lock()
                .unwrap()
                .spent_nullifiers
                .contains_key(&victim_nullifier),
            "H-4: Path B nullifier must NEVER enter Path A spent_nullifiers namespace"
        );
    }

    #[test]
    fn test_v53_hardened_signed_tx_succeeds_with_real_bft_qc_and_rejects_unilateral() {
        use crate::address::{Network, VernamAddress};
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed, SignedTx, TxAuthProof, TxDomain, UnsignedTx};
        use crate::safety_finality::{HashOtsValidatorKey, QuorumCertificate, VotePhase};

        let mut st = TestnetState::new(TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 2,
            max_accounts: 32,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        })
        .unwrap();

        // Install 4 explicit operator validator keys and fund sender BEFORE enabling hardened mode.
        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x40 + vid as u8; 32], 4))
            .collect();
        let pubkeys: Vec<_> = vkeys.iter().map(|k| k.public_key()).collect();
        st.set_validator_pubkeys(pubkeys).unwrap();

        let seed = OtsSecretSeed::from_master_seed(&[0x99u8; 32]);
        let pub_seed = seed.derive_pub_seed();
        let tree = OtsMerkleTree::from_seed(&seed, pub_seed, 4).expect("ots tree");
        let sender_addr = tree.address();
        let recip_addr = VernamAddress::from_bytes([0x22u8; 32]);
        let sender_before = 500_000u64;
        st.address_balances.insert(sender_addr, sender_before);
        let recip_before = 0u64;

        st.enable_hardened_mode().unwrap();
        let expected_h = st.blocks_finalized + 1;
        let state = Arc::new(Mutex::new(st));

        let fee = crate::tokenomics::DEFAULT_EXPRESS_FEE;
        let amount = 50_000u64;
        let unsigned = UnsignedTx::express(
            Network::Testnet,
            sender_addr,
            recip_addr,
            amount,
            fee,
            0,
            100,
        );
        let sign_bytes = unsigned.canonical_signing_bytes();
        let sig = tree
            .sign_leaf_raw(&seed, 0, TxDomain::Express, Network::Testnet.chain_id(), &sign_bytes)
            .unwrap();
        let signed = SignedTx {
            tx: unsigned,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: tree.public_key(),
                sig,
            },
        };
        let raw = signed.to_bytes();

        // 1. Unilateral POST /tx/signed without bft_qc_hex MUST still fail with 403.
        let r_no_qc = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/tx/signed",
                format!("{{\"signed_tx_hex\":\"{}\"}}", hex_encode(&raw)),
            ),
        );
        assert_eq!(r_no_qc.status_code, 403);

        // 2. Insufficient 2-of-4 QC MUST fail with 403.
        let view = 0u64;
        let tx_hash = domain_digest_256(
            b"VRNM_HARDENED_SIGNED_TX_QC_V1",
            &[&raw, &expected_h.to_le_bytes(), &view.to_le_bytes()],
        );
        let vote_msg = domain_digest_256(
            b"VRNM_HARDENED_SIGNED_TX_VOTE_V1",
            &[&expected_h.to_le_bytes(), &view.to_le_bytes(), &tx_hash],
        );
        let qc_2 = QuorumCertificate {
            height: expected_h,
            view,
            header_hash: tx_hash,
            phase: VotePhase::Commit,
            signatures: vec![
                vkeys[0].sign_message(&vote_msg),
                vkeys[1].sign_message(&vote_msg),
            ],
        };
        let r_qc2 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/tx/signed",
                format!(
                    "{{\"signed_tx_hex\":\"{}\",\"bft_qc_hex\":\"{}\"}}",
                    hex_encode(&raw),
                    hex_encode(&qc_2.to_bytes())
                ),
            ),
        );
        assert_eq!(r_qc2.status_code, 403, "2-of-4 QC must fail: {}", r_qc2.body);

        // 3. Real 3-of-4 validator-signed QuorumCertificate MUST settle cleanly in hardened mode!
        let qc_3 = QuorumCertificate {
            height: expected_h,
            view,
            header_hash: tx_hash,
            phase: VotePhase::Commit,
            signatures: vec![
                vkeys[0].sign_message(&vote_msg),
                vkeys[1].sign_message(&vote_msg),
                vkeys[2].sign_message(&vote_msg),
            ],
        };
        let r_qc3 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/tx/signed",
                format!(
                    "{{\"signed_tx_hex\":\"{}\",\"bft_qc_hex\":\"{}\"}}",
                    hex_encode(&raw),
                    hex_encode(&qc_3.to_bytes())
                ),
            ),
        );
        assert_eq!(
            r_qc3.status_code, 200,
            "3-of-4 certified hardened POST /tx/signed must succeed: {}",
            r_qc3.body
        );
        let g = state.lock().unwrap();
        assert_eq!(
            *g.address_balances.get(&sender_addr).unwrap_or(&0),
            sender_before - amount - fee
        );
        assert_eq!(
            *g.address_balances.get(&recip_addr).unwrap_or(&0),
            recip_before + amount
        );
    }

    #[test]
    fn test_r11_testnet_h14_h15_h16_m12_m13_l04_l05_l06_regressions() {
        use crate::address::{Network, VernamAddress};
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed, SignedTx, TxAuthProof, TxDomain, UnsignedTx};
        use crate::pop_mining::PopMiner;
        use crate::safety_finality::{HashOtsValidatorKey, QuorumCertificate, VotePhase};

        // 1. H-14, L-04, /health CARGO_PKG_VERSION, /status hardened_mode over live TCP!
        {
            let server = TestnetServer::bind(TestnetConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                num_buckets: 2,
                max_accounts: 32,
                data_dir: None,
                enforce_mining_anti_cartel: false,
            })
            .expect("bind TestnetServer");
            let addr = server.local_addr().unwrap();
            let h = thread::spawn(move || server.serve_n_requests(6));

            let send_exact = |raw: &str| -> String {
                let mut s = TcpStream::connect(addr).unwrap();
                s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
                s.write_all(raw.as_bytes()).unwrap();
                let mut out = String::new();
                let _ = s.read_to_string(&mut out);
                out
            };

            // GET /status includes "hardened_mode":false
            let r_st = send_exact(&format!("GET /status HTTP/1.1\r\nHost: {addr}\r\nConnection: close\r\n\r\n"));
            assert!(r_st.starts_with("HTTP/1.1 200 OK"));
            assert!(r_st.contains("\"hardened_mode\":false"), "missing hardened_mode in /status: {r_st}");

            // H-14: DNS-rebinding Host rejected with 403 on BOTH GET and POST!
            let r_get_rebind = send_exact("GET /health HTTP/1.1\r\nHost: evil.rebind.attacker:8080\r\nConnection: close\r\n\r\n");
            assert!(r_get_rebind.starts_with("HTTP/1.1 403"), "H-14 GET rebind must be 403: {r_get_rebind}");
            let r_post_rebind = send_exact(
                "POST /faucet HTTP/1.1\r\nHost: evil.rebind.attacker:8080\r\nContent-Type: application/json\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{}",
            );
            assert!(r_post_rebind.starts_with("HTTP/1.1 403"), "H-14 POST rebind must be 403: {r_post_rebind}");

            // L-04: Missing Host on HTTP/1.1 and duplicate Host/Origin rejected with 400!
            let r_no_host = send_exact("GET /health HTTP/1.1\r\nConnection: close\r\n\r\n");
            assert!(r_no_host.starts_with("HTTP/1.1 400"), "L-04 missing Host must be 400: {r_no_host}");
            let r_dup_host = send_exact(&format!(
                "GET /health HTTP/1.1\r\nHost: {addr}\r\nHost: {addr}\r\nConnection: close\r\n\r\n"
            ));
            assert!(r_dup_host.starts_with("HTTP/1.1 400"), "L-04 duplicate Host must be 400: {r_dup_host}");
            let r_dup_orig = send_exact(&format!(
                "POST /faucet HTTP/1.1\r\nHost: {addr}\r\nOrigin: http://{addr}\r\nOrigin: http://{addr}\r\nContent-Type: application/json\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{{}}"
            ));
            assert!(r_dup_orig.starts_with("HTTP/1.1 400"), "L-04 duplicate Origin must be 400: {r_dup_orig}");

            h.join().unwrap();
        }

        // 2. M-12: Devnet ots_root requires cryptographic Proof-of-Possession; hardened rejects 403!
        {
            let state = Arc::new(Mutex::new(TestnetState::new(TestnetConfig::default()).unwrap()));
            let seed = OtsSecretSeed::from_master_seed(&[0x33u8; 32]);
            let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
            let pk = tree.public_key();
            let ots_root_hex = hex_encode(&pk.root);

            // Missing PoP -> 401!
            let r_no_pop = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/account/register",
                    format!("{{\"account_id\":5,\"ots_root\":\"{ots_root_hex}\"}}"),
                ),
            );
            assert_eq!(r_no_pop.status_code, 401, "M-12: missing PoP must return 401: {}", r_no_pop.body);

            // Valid PoP -> 200!
            let pop_msg = domain_digest_256(
                b"VRNM_OTS_ROOT_POP_V1",
                &[
                    &Network::Testnet.chain_id().to_le_bytes(),
                    &5u32.to_le_bytes(),
                    &pk.root,
                ],
            );
            let sig = tree
                .sign_leaf_raw(&seed, 0, TxDomain::KeyRotate, Network::Testnet.chain_id(), &pop_msg)
                .unwrap();
            let r_pop_ok = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/account/register",
                    format!(
                        "{{\"account_id\":5,\"ots_root\":\"{ots_root_hex}\",\"ots_pubkey_hex\":\"{}\",\"ots_pop_sig_hex\":\"{}\"}}",
                        hex_encode(&pk.to_bytes()),
                        hex_encode(&sig.to_bytes()),
                    ),
                ),
            );
            assert_eq!(r_pop_ok.status_code, 200, "M-12: valid PoP must succeed: {}", r_pop_ok.body);

            // L-05: /pop/cosign returns 503 when Emergency Safety Freeze is active!
            state.lock().unwrap().finality_guard.restore_safety_freeze(
                [0u64, 1u64],
                Some("L-05 freeze".to_string()),
                true,
            );
            let r_cosign_frozen = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/pop/cosign", r#"{"validator_id":0,"epoch":0}"#),
            );
            assert_eq!(r_cosign_frozen.status_code, 503, "L-05: frozen /pop/cosign must return 503");
        }

        // 3. L-05, L-06, M-13: Hardened mode requires >= 4 keys, pre-provisioned PeerReceiptKey,
        //    and rejects jailed/slashed TokenomicsEngine validators in bft_qc_hex!
        {
            let mut st = TestnetState::new(TestnetConfig::default()).unwrap();
            let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
                .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x80 + vid as u8; 32], 5))
                .collect();
            let pks: Vec<_> = vkeys.iter().map(|k| k.public_key()).collect();

            // L-06: < 4 keys MUST fail enable_hardened_mode!
            st.set_validator_pubkeys(pks[..3].to_vec()).unwrap();
            assert!(st.enable_hardened_mode().is_err(), "L-06: < 4 keys must fail hardened mode");

            st.set_validator_pubkeys(pks.clone()).unwrap();
            st.enable_hardened_mode().unwrap();
            assert!(st.status_json().contains("\"hardened_mode\":true"));
            assert!(
                st.set_validator_pubkeys(pks[..2].to_vec()).is_err(),
                "L-06: downgrading below 4 keys while hardened must fail"
            );

            let state = Arc::new(Mutex::new(st));

            // L-05: Hardened /pop/commit without pre-provisioned PeerReceiptKey MUST return 503!
            let batch0 = PopMiner::mine_pad_batch(0, 6, 6).unwrap();
            let commit0 = PopMiner::commit_batch(&batch0);
            let r_unprov = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&commit0, &vkeys[0])),
            );
            assert_eq!(
                r_unprov.status_code, 503,
                "L-05: hardened /pop/commit without registered PeerReceiptKey must return 503: {}",
                r_unprov.body
            );

            // M-13: Jail validator 2 in TokenomicsEngine ONLY (not FinalityGuard), then build a
            // 3-of-4 bft_qc_hex signed by V0, V1, V2 -> MUST reject V2 with 403 Forbidden!
            let seed = OtsSecretSeed::from_master_seed(&[0x44u8; 32]);
            let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
            let sender_addr = tree.address();
            let recip_addr = VernamAddress::from_bytes([0x55u8; 32]);
            let expected_h = {
                let mut g = state.lock().unwrap();
                g.address_balances.insert(sender_addr, 500_000);
                g.tokenomics
                    .slash_validator(2, SlashingOffense::InconsistentMpcShare)
                    .expect("jail V2 in tokenomics");
                g.blocks_finalized + 1
            };
            let fee = crate::tokenomics::DEFAULT_EXPRESS_FEE;
            let unsigned = UnsignedTx::express(Network::Testnet, sender_addr, recip_addr, 10_000, fee, 0, 100);
            let sig = tree
                .sign_leaf_raw(&seed, 0, TxDomain::Express, Network::Testnet.chain_id(), &unsigned.canonical_signing_bytes())
                .unwrap();
            let signed = SignedTx {
                tx: unsigned,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: tree.public_key(),
                    sig,
                },
            };
            let raw = signed.to_bytes();
            let tx_hash = domain_digest_256(
                b"VRNM_HARDENED_SIGNED_TX_QC_V1",
                &[&raw, &expected_h.to_le_bytes(), &0u64.to_le_bytes()],
            );
            let vote_msg = domain_digest_256(
                b"VRNM_HARDENED_SIGNED_TX_VOTE_V1",
                &[&expected_h.to_le_bytes(), &0u64.to_le_bytes(), &tx_hash],
            );
            let qc_jailed = QuorumCertificate {
                height: expected_h,
                view: 0,
                header_hash: tx_hash,
                phase: VotePhase::Commit,
                signatures: vec![
                    vkeys[0].sign_message(&vote_msg),
                    vkeys[1].sign_message(&vote_msg),
                    vkeys[2].sign_message(&vote_msg),
                ],
            };
            let r_jailed = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/tx/signed",
                    format!(
                        "{{\"signed_tx_hex\":\"{}\",\"bft_qc_hex\":\"{}\"}}",
                        hex_encode(&raw),
                        hex_encode(&qc_jailed.to_bytes()),
                    ),
                ),
            );
            assert_eq!(
                r_jailed.status_code, 403,
                "M-13: bft_qc_hex with jailed TokenomicsEngine validator must return 403: {}",
                r_jailed.body
            );
        }

        // 4. H-15 & L-06: Persisted VTNAUX07 preserves legacy Path B nullifiers across restart,
        //    AND failed DurableKernel persistence atomically rolls back RAM state!
        {
            let dir = std::env::temp_dir().join(format!(
                "vernam_r11_h15_l06_{}_{}",
                std::process::id(),
                random_field_elem() as u64
            ));
            let _ = std::fs::remove_dir_all(&dir);
            let cfg = TestnetConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                num_buckets: 2,
                max_accounts: 32,
                data_dir: Some(dir.clone()),
                enforce_mining_anti_cartel: false,
            };
            let path_b_null = [0xABu8; 32];
            {
                let mut st = TestnetState::new(cfg.clone()).unwrap();
                st.faucet(1, 50_000, 0).unwrap();
                let (pid, r, s) = (77u64, random_nonzero_field_elem(), random_field_elem());
                st.auth_keys.register_new_explicit(1, pid, r, s).unwrap();
                let tag = compute_account_auth_tag(AUTH_DOMAIN_EXPRESS, 1, 2, 100, 0, pid, r, s);
                let state = Arc::new(Mutex::new(st));
                let r_ok = TestnetServer::route_request(
                    &state,
                    &HttpRequest::post_json(
                        "/tx/signed",
                        format!(
                            "{{\"sender\":1,\"recipient\":2,\"amount\":100,\"nullifier\":\"{}\",\"auth_pad_id\":{},\"auth_tag\":\"{}\"}}",
                            hex_encode(&path_b_null),
                            pid,
                            hex_encode(&tag),
                        ),
                    ),
                );
                assert_eq!(r_ok.status_code, 200, "Path B tx failed: {}", r_ok.body);

                // H-15: Freeze DurableKernel behind the scenes so try_persist_snapshot fails on
                // apply_epoch_refresh_with_qkd -> RAM tokenomics epoch MUST roll back cleanly!
                let mut g = state.lock().unwrap();
                let ep_before = g.tokenomics.current_epoch();
                let pss_before = g.shielded_ledger.epoch();
                g.durable_kernel
                    .as_mut()
                    .unwrap()
                    .latch_safety_freeze("H-15 simulated persist failure")
                    .unwrap();
                assert!(
                    g.apply_epoch_refresh_with_qkd(0.01, 1000, 0.5).is_err(),
                    "H-15: apply_epoch_refresh_with_qkd must fail closed when persistence fails"
                );
                assert_eq!(
                    g.tokenomics.current_epoch(),
                    ep_before,
                    "H-15: tokenomics epoch must roll back on persistence failure"
                );
                assert_eq!(
                    g.shielded_ledger.epoch(),
                    pss_before,
                    "H-15: shielded PSS epoch must roll back on persistence failure"
                );
            }

            // Reopen from disk and prove L-06 VTNAUX07 restored spent_legacy_path_b_nullifiers!
            let recovered = TestnetState::new(cfg).unwrap();
            let expected_key = domain_digest_256(
                b"VRNM_LEGACY_PATH_B_NULLIFIER_V1",
                &[&1u32.to_le_bytes(), &path_b_null],
            );
            assert!(
                recovered
                    .spent_legacy_path_b_nullifiers
                    .contains_key(&expected_key),
                "L-06: VTNAUX07 must persist spent_legacy_path_b_nullifiers across restart"
            );
            let _ = std::fs::remove_dir_all(&dir);
        }
    }

    #[test]
    fn test_r12_testnet_server_c01_h12_h13_h14_m16_m17_m18_l04_regressions() {
        // 1. L-04: Single-FD loader rejects directories and oversized (> 1 MiB) files.
        {
            let dir = std::env::temp_dir().join(format!(
                "vernam_r12_l04_{}_{}",
                std::process::id(),
                random_field_elem() as u64
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            assert!(
                load_validator_pubkeys_file(&dir).is_err(),
                "L-04: directory must be rejected by load_validator_pubkeys_file"
            );
            assert!(
                load_checkpoints_file(&dir).is_err(),
                "L-04: directory must be rejected by load_checkpoints_file"
            );
            let big = dir.join("oversized.txt");
            std::fs::write(&big, vec![b'a'; MAX_OPERATOR_KEY_FILE_BYTES + 8]).unwrap();
            assert!(
                load_validator_pubkeys_file(&big).is_err(),
                "L-04: oversized validator keys file must be rejected"
            );
            assert!(
                load_checkpoints_file(&big).is_err(),
                "L-04: oversized checkpoints file must be rejected"
            );
            let _ = std::fs::remove_dir_all(&dir);
        }

        // 2. M-16: Rollback BEFORE first Express faucet drip MUST preserve TREASURY_ACCOUNT_ID!
        {
            let dir = std::env::temp_dir().join(format!(
                "vernam_r12_m16_{}_{}",
                std::process::id(),
                random_field_elem() as u64
            ));
            let _ = std::fs::remove_dir_all(&dir);
            let cfg = TestnetConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                num_buckets: 2,
                max_accounts: 32,
                data_dir: Some(dir.clone()),
                enforce_mining_anti_cartel: false,
            };
            let mut st = TestnetState::new(cfg).unwrap();
            assert!(st.bft.validators[0].ledger.balance_of(TREASURY_ACCOUNT_ID) > 0);
            let cp = st.capture_rollback_checkpoint().expect("disk checkpoint");
            st.restore_rollback_checkpoint(cp);
            assert_eq!(
                st.bft.validators[0].ledger.balance_of(TREASURY_ACCOUNT_ID),
                TREASURY_INITIAL_BALANCE,
                "M-16: rollback before first faucet drip must preserve TREASURY_ACCOUNT_ID balance"
            );
            assert!(
                st.faucet(1, 500, 0).is_ok(),
                "M-16: faucet after pre-drip rollback must succeed"
            );
            let _ = std::fs::remove_dir_all(&dir);
        }

        // 3. C-01 & H-12: >34 persisted mutations succeed cleanly across bridge generation rotation,
        //    AND frozen DurableKernel leaves chain.snap/aux_state.bin untouched on failed persist.
        {
            let dir = std::env::temp_dir().join(format!(
                "vernam_r12_c01_h12_{}_{}",
                std::process::id(),
                random_field_elem() as u64
            ));
            let _ = std::fs::remove_dir_all(&dir);
            let cfg = TestnetConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                num_buckets: 2,
                max_accounts: 32,
                data_dir: Some(dir.clone()),
                enforce_mining_anti_cartel: false,
            };
            let bal_after_35;
            {
                let mut st = TestnetState::new(cfg.clone()).unwrap();
                for _ in 0..35 {
                    st.faucet(1, 100, 0)
                        .expect("C-01: persisted mutation past height 32 must rotate bridge cleanly");
                }
                assert_eq!(
                    st.durable_kernel().unwrap().bridge_generation(),
                    0,
                    "H-26: 35 persisted mutations must stay on generation 0 without destructive Ring 0 wipe"
                );
                assert!(
                    st.durable_kernel().unwrap().height() >= 35,
                    "H-26: DurableKernel height must advance cleanly past 35"
                );
                bal_after_35 = st.bft.validators[0].ledger.balance_of(1);

                // H-12: Freeze DurableKernel and attempt a mutation: MUST fail closed without
                // advancing chain.snap/aux_state.bin ahead of rolled-back RAM!
                st.durable_kernel
                    .as_mut()
                    .unwrap()
                    .latch_safety_freeze("H-12 disk atomicity check")
                    .unwrap();
                assert!(st.apply_epoch_refresh_with_qkd(0.01, 1000, 0.5).is_err());
                assert_eq!(st.tokenomics.current_epoch(), 0);
            }
            let reopened = TestnetState::new(cfg).unwrap();
            assert_eq!(reopened.bft.validators[0].ledger.balance_of(1), bal_after_35);
            assert_eq!(
                reopened.tokenomics.current_epoch(),
                0,
                "H-12: disk epoch must match rolled-back RAM after failed DurableKernel commit"
            );
            let _ = std::fs::remove_dir_all(&dir);
        }

        // 4. H-13 & M-17: One-time PeerReceiptKey consumption in hardened mode, at-most-once
        //    devnet /pop/cosign (409 on repeat), and VTNAUX08 persistence of in-epoch PoP state.
        {
            let dir = std::env::temp_dir().join(format!(
                "vernam_r12_h13_m17_{}_{}",
                std::process::id(),
                random_field_elem() as u64
            ));
            let _ = std::fs::remove_dir_all(&dir);
            let cfg = TestnetConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                num_buckets: 2,
                max_accounts: 32,
                data_dir: Some(dir.clone()),
                enforce_mining_anti_cartel: false,
            };
            let payout_addr = VernamAddress::from_bytes([0x99u8; 32]);
            let payout_str = payout_addr.to_bech32m(Network::Testnet);
            {
                let st = TestnetState::new(cfg.clone()).unwrap();
                let vkeys: Vec<HashOtsValidatorKey> =
                    (0..4u64).map(devnet_genesis_validator_key).collect();
                let state = Arc::new(Mutex::new(st));
                let batch0 = PopMiner::mine_pad_batch(0, 6, 6).unwrap();
                let commit0 = PopMiner::commit_batch(&batch0);
                let r_commit = TestnetServer::route_request(
                    &state,
                    &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&commit0, &vkeys[0])),
                );
                assert_eq!(r_commit.status_code, 200, "devnet commit failed: {}", r_commit.body);

                let pages_json: Vec<String> = batch0
                    .pad_pages
                    .iter()
                    .map(|p| format!("\"{}\"", hex_encode(p)))
                    .collect();
                let triples_json: Vec<String> = batch0
                    .beaver_triples
                    .iter()
                    .map(|t| {
                        let mut b = [0u8; 48];
                        b[0..16].copy_from_slice(&t.a.to_le_bytes());
                        b[16..32].copy_from_slice(&t.b.to_le_bytes());
                        b[32..48].copy_from_slice(&t.c.to_le_bytes());
                        format!("\"{}\"", hex_encode(&b))
                    })
                    .collect();
                let cosign_body_1 = format!(
                    "{{\"validator_id\":0,\"epoch\":0,\"pad_pages_hex\":[{}],\"beaver_triples_hex\":[{}],\"qber_bits\":{},\"sifted_bits\":{},\"decoy_ratio_bits\":{},\"y1_bits\":{}}}",
                    pages_json.join(","),
                    triples_json.join(","),
                    0.01f64.to_bits(),
                    2048u64,
                    0.85f64.to_bits(),
                    0.30f64.to_bits(),
                );
                let r_cosign_1 = TestnetServer::route_request(
                    &state,
                    &HttpRequest::post_json("/pop/cosign", cosign_body_1),
                );
                assert_eq!(r_cosign_1.status_code, 200, "first /pop/cosign failed: {}", r_cosign_1.body);

                // H-13: Second /pop/cosign with different y1_bits MUST be rejected with 409!
                let cosign_body_2 = format!(
                    "{{\"validator_id\":0,\"epoch\":0,\"pad_pages_hex\":[{}],\"beaver_triples_hex\":[{}],\"qber_bits\":{},\"sifted_bits\":{},\"decoy_ratio_bits\":{},\"y1_bits\":{}}}",
                    pages_json.join(","),
                    triples_json.join(","),
                    0.01f64.to_bits(),
                    2048u64,
                    0.85f64.to_bits(),
                    0.31f64.to_bits(),
                );
                let r_cosign_2 = TestnetServer::route_request(
                    &state,
                    &HttpRequest::post_json("/pop/cosign", cosign_body_2),
                );
                assert_eq!(
                    r_cosign_2.status_code, 409,
                    "H-13: second /pop/cosign must be rejected with 409 Conflict: {}",
                    r_cosign_2.body
                );

                // M-17: Record mid-epoch verified validator + payout target and persist.
                let mut g = state.lock().unwrap();
                g.epoch_pop_verified_validators.insert(0);
                g.epoch_pop_payout_targets
                    .insert(0, (payout_str.clone(), payout_addr));
                g.try_persist_snapshot().unwrap();
            }

            // Reopen and verify VTNAUX08 preserved beacon, verified validator, payout target, and cosign lock!
            let mut reopened = TestnetState::new(cfg).unwrap();
            assert!(reopened.current_epoch_beacon.is_some(), "M-17: beacon must survive restart");
            assert!(
                reopened.epoch_pop_verified_validators.contains(&0),
                "M-17: verified PoP validator must survive restart"
            );
            assert_eq!(
                reopened.epoch_pop_payout_targets.get(&0).map(|(_, a)| *a),
                Some(payout_addr),
                "M-17: payout target must survive restart"
            );
            assert!(
                reopened.cosigned_pop_sessions.contains(&(0, 0)),
                "H-13: cosign consumption must survive restart"
            );

            // H-14: apply_epoch_refresh_with_qkd MUST clear in-epoch PoP state!
            reopened.apply_epoch_refresh_with_qkd(0.01, 2048, 0.5).unwrap();
            assert!(reopened.current_epoch_beacon.is_none());
            assert!(reopened.epoch_pop_verified_validators.is_empty());
            assert!(reopened.epoch_pop_payout_targets.is_empty());
            assert!(reopened.cosigned_pop_sessions.is_empty());
            let _ = std::fs::remove_dir_all(&dir);
        }

        // 5. H-13 (hardened one-time queue), H-14 (jailed rejected on /pop/commit), and M-18 (5-validator non-0..4 committee).
        {
            let mut st = TestnetState::new(TestnetConfig::default()).unwrap();
            let vkeys: Vec<HashOtsValidatorKey> = (10..15u64)
                .map(|id| {
                    let mut seed = [0xC0u8; 32];
                    seed[0] = id as u8;
                    HashOtsValidatorKey::from_seed_with_height(id, seed, 5)
                })
                .collect();
            let pks: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();
            st.set_validator_pubkeys(pks).unwrap();
            st.enable_hardened_mode().unwrap();
            assert_eq!(st.active_committee_validator_ids(), vec![10, 11, 12, 13, 14]);
            for id in 10..15u64 {
                assert!(
                    st.tokenomics.vault(id).is_some_and(|v| v.is_eligible_for_consensus()),
                    "M-18: set_validator_pubkeys must synchronize tokenomics vault for V{id}"
                );
            }
            // Pre-register exactly ONE one-time PeerReceiptKey for V10 against every peer.
            for peer in 11..15u64 {
                st.register_pop_peer_receipt_key(10, peer, PeerReceiptKey::generate());
            }
            // Jail V11 so H-14 rejects its /pop/commit with 403!
            st.tokenomics
                .slash_validator(11, SlashingOffense::InconsistentMpcShare)
                .unwrap();

            let state = Arc::new(Mutex::new(st));
            let batch11 = PopMiner::mine_pad_batch(11, 6, 6).unwrap();
            let commit11 = PopMiner::commit_batch(&batch11);
            let r_jailed = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&commit11, &vkeys[1])),
            );
            assert_eq!(
                r_jailed.status_code, 403,
                "H-14: jailed validator /pop/commit must be rejected with 403: {}",
                r_jailed.body
            );

            // V10 consumes its single one-time key on epoch 0.
            let batch10_e0 = PopMiner::mine_pad_batch(10, 6, 6).unwrap();
            let commit10_e0 = PopMiner::commit_batch(&batch10_e0);
            let r_ok = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&commit10_e0, &vkeys[0])),
            );
            assert_eq!(r_ok.status_code, 200, "M-18/H-13: V10 commit failed: {}", r_ok.body);
            let expected_cp = parse_json_u64(&r_ok.body, "expected_counterparty").unwrap();
            {
                let g = state.lock().unwrap();
                let rem = g
                    .registered_peer_receipt_keys
                    .get(&(10, expected_cp))
                    .map_or(0, |q| q.len());
                assert_eq!(
                    rem, 0,
                    "H-13: one-time PeerReceiptKey must be popped and burned on first /pop/commit"
                );
            }
        }
    }

    #[test]
    fn test_r14_h22_h23_m15_m16_testnet_server_regressions() {
        use crate::pop_mining::{MinedPadBatch, PopMiner, grind_pop_difficulty_nonce};
        use crate::safety_finality::{BlockHeader, EquivocationProof, VotePhase};

        let k0 = devnet_genesis_validator_key(0);
        let k1 = devnet_genesis_validator_key(1);
        let k2 = devnet_genesis_validator_key(2);
        let k3 = devnet_genesis_validator_key(3);
        let keys = [&k0, &k1, &k2, &k3];

        // 1. H-22: Single Byzantine validator (f=1) in V_honest -> V_evil -> V_other steals
        //    honest provider's pages and submits `/pop/submit` FIRST! Batch directed-Sattolo
        //    attribution MUST slash V_evil 50% and keep V_honest 100% UNSLASHED!
        {
            let st = TestnetState::new(TestnetConfig::default()).unwrap();
            let req_bond = st.tokenomics.config().required_bond;
            let state = Arc::new(Mutex::new(st));

            // Honest V0 commits first to lock epoch 0 beacon and learn its assigned counterparty (V_evil).
            let mut batch_honest = PopMiner::mine_pad_batch(0, 8, 8).unwrap();
            let commit_honest = PopMiner::commit_batch_for_epoch(&batch_honest, 0);
            let r_c0 = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&commit_honest, keys[0])),
            );
            assert_eq!(r_c0.status_code, 200, "honest V0 commit failed: {}", r_c0.body);
            let (ep0, _g0, v_evil, ch_honest, diff0) = parse_challenge_only(0, &r_c0.body);
            let rcpt_honest = request_devnet_cosign(&state, 0, ep0, &batch_honest);

            // Byzantine V_evil copies honest V0's raw pages and commits & submits FIRST!
            let mut batch_evil = MinedPadBatch::from_raw_parts(
                v_evil,
                batch_honest.pad_pages.clone(),
                PopMiner::mine_pad_batch(v_evil, 8, 8).unwrap().beaver_triples.clone(),
                batch_honest.qkd_telemetry,
            );
            let commit_evil = PopMiner::commit_batch_for_epoch(&batch_evil, 0);
            let r_ce = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/pop/commit",
                    sign_pop_commit_body(&commit_evil, keys[v_evil as usize]),
                ),
            );
            assert_eq!(r_ce.status_code, 200, "evil commit failed: {}", r_ce.body);
            let (ep_e, _, v_third, ch_evil, diff_e) = parse_challenge_only(v_evil, &r_ce.body);
            let rcpt_evil = request_devnet_cosign(&state, v_evil, ep_e, &batch_evil);
            let proof_evil = PopMiner::answer_challenge(&mut batch_evil, &ch_evil).with_liveness(1, 1);
            let (n_e, _) = grind_pop_difficulty_nonce(
                ch_evil.challenge_r,
                &commit_evil.batch_commitment,
                "",
                diff_e,
                0,
                100_000,
            )
            .unwrap();
            // Byzantine V_evil submits FIRST!
            let r_se = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/pop/submit",
                    sign_pop_submit_body(&proof_evil, &rcpt_evil, "", Some(n_e), keys[v_evil as usize]),
                ),
            );
            assert_eq!(r_se.status_code, 200, "evil staged submit failed: {}", r_se.body);

            // Honest V0 submits SECOND -> MUST NOT be slashed!
            let proof_honest =
                PopMiner::answer_challenge(&mut batch_honest, &ch_honest).with_liveness(1, 1);
            let (n_0, _) = grind_pop_difficulty_nonce(
                ch_honest.challenge_r,
                &commit_honest.batch_commitment,
                "",
                diff0,
                0,
                100_000,
            )
            .unwrap();
            let r_s0 = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/pop/submit",
                    sign_pop_submit_body(&proof_honest, &rcpt_honest, "", Some(n_0), keys[0]),
                ),
            );
            assert_eq!(
                r_s0.status_code, 200,
                "H-22: honest V0 submitting after hijacker V_evil must be staged cleanly, got: {}",
                r_s0.body
            );
            assert_eq!(
                state.lock().unwrap().tokenomics.vault(0).unwrap().bond,
                req_bond,
                "H-22: honest V0 MUST keep 100% bond after submitting second"
            );

            // Honest third validator triggers 3-of-4 quorum batch resolution!
            let mut batch_3 = PopMiner::mine_pad_batch(v_third, 8, 8).unwrap();
            let commit_3 = PopMiner::commit_batch_for_epoch(&batch_3, 0);
            let r_c3 = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/pop/commit",
                    sign_pop_commit_body(&commit_3, keys[v_third as usize]),
                ),
            );
            assert_eq!(r_c3.status_code, 200);
            let (ep_3, _, _, ch_3, diff_3) = parse_challenge_only(v_third, &r_c3.body);
            let rcpt_3 = request_devnet_cosign(&state, v_third, ep_3, &batch_3);
            let proof_3 = PopMiner::answer_challenge(&mut batch_3, &ch_3).with_liveness(1, 1);
            let (n_3, _) = grind_pop_difficulty_nonce(
                ch_3.challenge_r,
                &commit_3.batch_commitment,
                "",
                diff_3,
                0,
                100_000,
            )
            .unwrap();
            let _r_s3 = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/pop/submit",
                    sign_pop_submit_body(&proof_3, &rcpt_3, "", Some(n_3), keys[v_third as usize]),
                ),
            );

            let g = state.lock().unwrap();
            assert_eq!(
                g.tokenomics.vault(0).unwrap().bond,
                req_bond,
                "H-22: honest V0 MUST suffer 0% slashing after batch Sattolo attribution"
            );
            assert_eq!(
                g.tokenomics.vault(v_evil).unwrap().bond,
                req_bond / 2,
                "H-22: hijacker V_evil MUST be slashed 50% even though V_evil submitted first!"
            );
        }

        // 2. H-23: Malicious counterparty corrupting `counterparty_mac` + signing
        //    `counterparty_sig_hex` MUST slash malicious counterparty 50% and keep honest provider
        //    100% UNSLASHED!
        {
            let st = TestnetState::new(TestnetConfig::default()).unwrap();
            let req_bond = st.tokenomics.config().required_bond;
            let state = Arc::new(Mutex::new(st));

            let mut batch = PopMiner::mine_pad_batch(0, 8, 8).unwrap();
            let commit = PopMiner::commit_batch_for_epoch(&batch, 0);
            let r_c = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&commit, keys[0])),
            );
            assert_eq!(r_c.status_code, 200);
            let (ep, _, cp_id, ch, diff) = parse_challenge_only(0, &r_c.body);
            let mut tampered_rcpt = request_devnet_cosign(&state, 0, ep, &batch);
            tampered_rcpt.counterparty_mac[0] ^= 0xFF; // Malicious counterparty sabotages MAC!
            let proof = PopMiner::answer_challenge(&mut batch, &ch).with_liveness(1, 1);
            let (nonce, _) = grind_pop_difficulty_nonce(
                ch.challenge_r,
                &commit.batch_commitment,
                "",
                diff,
                0,
                100_000,
            )
            .unwrap();
            let cp_msg =
                pop_http_receipt_sign_bytes(&tampered_rcpt, PopTransportProvenance::Tier1EtsiQkd);
            let cp_sig = keys[cp_id as usize].sign_message(&cp_msg);
            let base_json = sign_pop_submit_body_with_provenance(
                &proof,
                &tampered_rcpt,
                "",
                Some(nonce),
                Some(("tier1_etsi_qkd", PopTransportProvenance::Tier1EtsiQkd)),
                keys[0],
            );
            let enriched_json = format!(
                "{},\"counterparty_sig_hex\":\"{}\"}}",
                &base_json[..base_json.len() - 1],
                hex_encode(&cp_sig.ots_sig_bytes),
            );
            let r_s = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/pop/submit", enriched_json),
            );
            assert_eq!(r_s.status_code, 400, "sabotaged MAC must return 400: {}", r_s.body);
            let g = state.lock().unwrap();
            assert_eq!(
                g.tokenomics.vault(0).unwrap().bond,
                req_bond,
                "H-23: honest provider V0 MUST suffer 0% slashing when counterparty sabotages MAC!"
            );
            assert_eq!(
                g.tokenomics.vault(cp_id).unwrap().bond,
                req_bond / 2,
                "H-23: malicious counterparty MUST be slashed 50% via CounterpartyReceiptMacFraud!"
            );
        }

        // 3. M-15 & M-16: `POST /fraud/submit` triggering `SlashAndSafetyFreeze` (> f=1) MUST
        //    latch Ring 2 `DurableKernel::is_frozen() == true` across restart, AND
        //    `restore_rollback_checkpoint` MUST reconstruct `BftCluster` cleanly without bricking H+1!
        {
            let dir_m15 = std::env::temp_dir().join(format!(
                "vernam_r14_m15_m16_{}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir_m15);
            let cfg = TestnetConfig {
                data_dir: Some(dir_m15.clone()),
                ..TestnetConfig::default()
            };
            let mut st = TestnetState::new(cfg.clone()).unwrap();
            // M-16: Capture rollback checkpoint, mutate BFT cluster, restore rollback checkpoint,
            // and verify a subsequent express transfer succeeds cleanly on the restored BftCluster!
            st.faucet(0, 100_000, 0).unwrap();
            let cp = st.capture_rollback_checkpoint().unwrap();
            let _ = st.express_transfer(0, 1, 1_000).unwrap();
            st.restore_rollback_checkpoint(cp);
            assert!(
                st.express_transfer(0, 1, 1_000).is_ok(),
                "M-16: BftCluster after restore_rollback_checkpoint must finalize height H+1 cleanly"
            );

            // M-15: Submit 2 (> f=1) valid EquivocationProofs via `POST /fraud/submit`!
            let state = Arc::new(Mutex::new(st));
            for vid in [0u64, 1u64] {
                let ha = BlockHeader {
                    shard_id: 0,
                    height: 10 + vid,
                    epoch: 0,
                    view: 1,
                    proposer_id: vid,
                    prev_header_hash: [0x11; 32],
                    tx_root: [0x22; 32],
                    state_root: [0xAA; 32],
                    validator_set_root: [0x33; 32],
                    nullifier_root: [0u8; 32],
                    total_minted: 1_000_000,
                    total_burned: 0,
                    circulating_supply: 1_000_000,
                    timestamp_secs: 1_700_000_000,
                };
                let mut hb = ha.clone();
                hb.state_root = [0xBB; 32];
                let ep = EquivocationProof {
                    validator_id: vid,
                    height: ha.height,
                    view_a: 1,
                    view_b: 1,
                    phase: VotePhase::Commit,
                    phase_b: Some(VotePhase::Commit),
                    sig_a: keys[vid as usize].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                    sig_b: keys[vid as usize].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                    header_a: ha,
                    header_b: hb,
                };
                let resp = TestnetServer::route_request(
                    &state,
                    &HttpRequest::post_json(
                        "/fraud/submit",
                        format!(
                            "{{\"proof_hex\":\"{}\"}}",
                            hex_encode(&ep.to_compact_bytes().unwrap())
                        ),
                    ),
                );
                assert_eq!(resp.status_code, 200, "fraud submit v{vid} failed: {}", resp.body);
            }
            {
                let g = state.lock().unwrap();
                assert!(g.finality_guard.is_safety_frozen());
                assert!(
                    g.durable_kernel.as_ref().unwrap().is_frozen(),
                    "M-15: SlashAndSafetyFreeze MUST propagate Emergency Safety Freeze to Ring 2 DurableKernel!"
                );
            }
            drop(state);
            // Restart from disk: Ring 2 DurableKernel MUST STILL be frozen!
            let st_reopen = TestnetState::new(cfg).unwrap();
            assert!(
                st_reopen.durable_kernel.as_ref().unwrap().is_frozen(),
                "M-15: Ring 2 DurableKernel Emergency Safety Freeze MUST survive restart!"
            );
            let _ = std::fs::remove_dir_all(&dir_m15);
        }
    }

    #[test]
    fn test_r15_crit6_high7_testnet_pop_security() {
        use crate::pop_mining::{AuthenticatedPopCommitment, AuthenticatedPopSubmission, PopMiner};

        // 1. CRIT-6: `pop_http_receipt_sign_bytes` MUST bind `sifted_bits`, `signal_yield`,
        //    `decoy_yield`, and `vacuum_yield` (exact parity with `BilateralDeliveryReceipt::compute_mac`
        //    and `AuthenticatedPopSubmission::receipt_sign_bytes`) so tampering `sifted_bits` cannot
        //    frame and 50%-slash an honest counterparty!
        let peer_key = PeerReceiptKey::generate();
        let (batch, commit, receipt) =
            PopMiner::mine_bilateral_pad_batch(0, 1, 1, 6, 4, &peer_key).unwrap();
        let mut tampered_sifted = receipt.clone();
        tampered_sifted.observed_qkd.sifted_bits += 1;
        let orig_bytes =
            pop_http_receipt_sign_bytes(&receipt, PopTransportProvenance::Tier1EtsiQkd);
        let tampered_bytes =
            pop_http_receipt_sign_bytes(&tampered_sifted, PopTransportProvenance::Tier1EtsiQkd);
        assert_ne!(
            orig_bytes, tampered_bytes,
            "CRIT-6: altering sifted_bits MUST invalidate pop_http_receipt_sign_bytes"
        );
        let dummy_sig = ValidatorVoteSig {
            validator_id: 0,
            ots_sig_bytes: vec![],
            uss_tag: None,
        };
        let auth_sub = AuthenticatedPopSubmission {
            authenticated_commitment: AuthenticatedPopCommitment {
                commitment: commit.clone(),
                validator_sig: dummy_sig.clone(),
            },
            proof: PopProof {
                validator_id: 0,
                epoch: 1,
                pad_pages_mined: 6,
                beaver_triples_mined: 4,
                audited_pad_index: 0,
                audited_triple_index: 0,
                audit_pad_sample: batch.pad_pages[0].clone(),
                audited_pad_samples: vec![(0, batch.pad_pages[0].clone())],
                sacrificed_triple: batch.beaver_triples[0].clone(),
                page_digests: vec![1; 6],
                batch_commitment: [0u8; 16],
                sample_commitment_tag: [0u8; 16],
                challenged_slots_tag: [0u8; 16],
                qkd_telemetry: batch.qkd_telemetry,
                blocks_finalized: 1,
                pss_refreshes_completed: 1,
            },
            proof_sig: dummy_sig.clone(),
            peer_receipt: receipt.clone(),
            counterparty_sig: dummy_sig,
            provenance: PopTransportProvenance::Tier1EtsiQkd,
        };
        assert_eq!(
            orig_bytes,
            auth_sub.receipt_sign_bytes(),
            "CRIT-6: pop_http_receipt_sign_bytes MUST match AuthenticatedPopSubmission::receipt_sign_bytes bit-for-bit"
        );

        // 2. HIGH-7: `staged_epoch_pop_submissions` MUST survive VTNAUX09 persist + restart!
        let dir_h7 = std::env::temp_dir().join(format!(
            "vernam_r15_high7_staged_pop_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir_h7);
        let mut cfg = TestnetConfig::default();
        cfg.data_dir = Some(dir_h7.clone());
        {
            let mut st = TestnetState::new(cfg.clone()).unwrap();
            let staged = StagedHttpPopSubmission {
                validator_id: 0,
                epoch: 1,
                commitment: commit.clone(),
                proof: auth_sub.proof.clone(),
                peer_receipt: receipt.clone(),
                verified_receipt: PopVerificationReceipt {
                    validator_id: 0,
                    counterparty_id: Some(1),
                    epoch: 1,
                    mined_pad_pages: 6,
                    usable_pad_pages: 5,
                    mined_beaver_triples: 4,
                    usable_beaver_triples: 3,
                    entropy_stats: EntropyAuditStats {
                        sample_bytes: 256,
                        total_bits: 2048,
                        ones_count: 1024,
                        ones_ratio: 0.5,
                        monobit_z_score: 0.0,
                        runs_count: 1024,
                        expected_runs: 1025.0,
                        runs_z_score: 0.04,
                        unique_bytes: 160,
                        non_zero_bytes: 255,
                    },
                    qkd_telemetry: batch.qkd_telemetry,
                    contribution: EpochContribution {
                        pad_pages_supplied: 5,
                        beaver_triples_contributed: 3,
                        blocks_finalized: 1,
                        pss_refreshes_completed: 1,
                    },
                    verified_commitment_tag: [0xAB; 16],
                },
            };
            st.epoch_pop_verified_validators.insert(0);
            st.staged_epoch_pop_submissions.insert(0, staged);
            st.try_persist_snapshot().unwrap();
        }
        {
            let st_reopen = TestnetState::new(cfg).unwrap();
            assert!(
                st_reopen.staged_epoch_pop_submissions.contains_key(&0),
                "HIGH-7: staged_epoch_pop_submissions MUST survive restart in VTNAUX09!"
            );
            let restored = &st_reopen.staged_epoch_pop_submissions[&0];
            assert_eq!(restored.validator_id, 0);
            assert_eq!(restored.commitment.batch_commitment, commit.batch_commitment);
            assert_eq!(restored.peer_receipt.counterparty_mac, receipt.counterparty_mac);
            assert_eq!(restored.verified_receipt.contribution.pad_pages_supplied, 5);
        }
        let _ = std::fs::remove_dir_all(&dir_h7);
    }

    #[test]
    fn test_v62_public_mining_work_submit_persist_and_freeze() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_v62_pubmine_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: Some(dir.clone()),
            enforce_mining_anti_cartel: false,
        };
        let payout_addr = VernamAddress::from_bytes([0x42; 32]);
        let payout_bech32 = payout_addr.to_bech32m(Network::Testnet);
        let zero_bech32 = VernamAddress::from_bytes([0u8; 32]).to_bech32m(Network::Testnet);

        let (mined_work_hash, mined_reward) = {
            let state = Arc::new(Mutex::new(TestnetState::new(cfg.clone()).unwrap()));
            let work_resp = TestnetServer::route_request(&state, &HttpRequest::get("/mine/work"));
            assert_eq!(work_resp.status_code, 200);
            assert!(work_resp.body.contains("\"mining_enabled\":true"));
            let height = parse_json_u64(&work_resp.body, "height").unwrap();
            assert_eq!(height, 0);
            let diff = parse_json_u64(&work_resp.body, "network_difficulty").unwrap();
            assert!(diff >= PUBLIC_MINING_MIN_DIFF_DEVNET);
            let reward = parse_json_u64(&work_resp.body, "reward_vern").unwrap();
            assert_eq!(reward, PUBLIC_MINING_BLOCK_REWARD_VERN);
            let chal_hex = parse_json_str(&work_resp.body, "challenge_hex").unwrap();
            let chal = parse_hex_32(&chal_hex).unwrap();
            let solve_ts = parse_json_u64(&work_resp.body, "solve_timestamp_secs").unwrap();

            // Zero address rejected (400).
            let r_zero = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/mine/submit",
                    format!(
                        "{{\"height\":0,\"challenge_hex\":\"{chal_hex}\",\"payout_address\":\"{zero_bech32}\",\"nonce\":0,\"solve_timestamp_secs\":{solve_ts}}}"
                    ),
                ),
            );
            assert_eq!(r_zero.status_code, 400);

            // Find an invalid nonce and a valid nonce.
            let mut bad_nonce = None;
            let mut good_nonce = None;
            for n in 0..100_000u64 {
                let d = compute_public_mining_pow_digest(&chal, &payout_bech32, solve_ts, n);
                if NetworkDifficultyController::meets_target(&d, diff) {
                    if good_nonce.is_none() {
                        good_nonce = Some((n, d));
                    }
                } else if bad_nonce.is_none() {
                    bad_nonce = Some(n);
                }
                if bad_nonce.is_some() && good_nonce.is_some() {
                    break;
                }
            }
            let bad_n = bad_nonce.expect("must find non-matching nonce");
            let (good_n, good_digest) = good_nonce.expect("must find matching PoW nonce");

            // Bad PoW rejected (400).
            let r_bad = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/mine/submit",
                    format!(
                        "{{\"height\":0,\"challenge_hex\":\"{chal_hex}\",\"payout_address\":\"{payout_bech32}\",\"nonce\":{bad_n},\"solve_timestamp_secs\":{solve_ts}}}"
                    ),
                ),
            );
            assert_eq!(r_bad.status_code, 400);

            // Valid PoW accepted (200), credits balance, conserves supply.
            let r_ok = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/mine/submit",
                    format!(
                        "{{\"height\":0,\"challenge_hex\":\"{chal_hex}\",\"payout_address\":\"{payout_bech32}\",\"nonce\":{good_n},\"solve_timestamp_secs\":{solve_ts}}}"
                    ),
                ),
            );
            assert_eq!(r_ok.status_code, 200, "valid PoW must succeed: {}", r_ok.body);
            assert_eq!(parse_json_u64(&r_ok.body, "payout_vern"), Some(reward));
            assert_eq!(parse_json_u64(&r_ok.body, "next_height"), Some(1));

            // Stale height 0 rejected with 409 Conflict + fresh work template.
            let r_stale = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json(
                    "/mine/submit",
                    format!(
                        "{{\"height\":0,\"challenge_hex\":\"{chal_hex}\",\"payout_address\":\"{payout_bech32}\",\"nonce\":{good_n},\"solve_timestamp_secs\":{solve_ts}}}"
                    ),
                ),
            );
            assert_eq!(r_stale.status_code, 409, "stale height must return 409: {}", r_stale.body);
            assert_eq!(parse_json_u64(&r_stale.body, "height"), Some(1));

            {
                let g = state.lock().unwrap();
                assert_eq!(g.public_mining_height, 1);
                assert_eq!(g.prev_work_hash, good_digest);
                assert_eq!(g.address_balances.get(&payout_addr).copied(), Some(reward));
                assert!(g.tokenomics.check_invariants().is_ok());
            }
            (good_digest, reward)
        };

        // Restart from disk: VTNAUX10 restores public_mining_height, prev_work_hash, and balance!
        {
            let state2 = Arc::new(Mutex::new(TestnetState::new(cfg).unwrap()));
            {
                let mut g = state2.lock().unwrap();
                assert_eq!(g.public_mining_height, 1);
                assert_eq!(g.prev_work_hash, mined_work_hash);
                assert_eq!(g.address_balances.get(&payout_addr).copied(), Some(mined_reward));
                assert!(g.tokenomics.check_invariants().is_ok());

                // Trigger Emergency Safety Freeze -> POST /mine/submit MUST return 503!
                g.finality_guard.restore_safety_freeze(
                    vec![0, 1],
                    Some("test freeze".to_string()),
                    true,
                );
            }
            let work_frozen = TestnetServer::route_request(&state2, &HttpRequest::get("/mine/work"));
            assert_eq!(work_frozen.status_code, 200);
            assert!(work_frozen.body.contains("\"mining_enabled\":false"));
            let chal1 = parse_json_str(&work_frozen.body, "challenge_hex").unwrap();
            let ts1 = parse_json_u64(&work_frozen.body, "solve_timestamp_secs").unwrap();
            let r_frozen = TestnetServer::route_request(
                &state2,
                &HttpRequest::post_json(
                    "/mine/submit",
                    format!(
                        "{{\"height\":1,\"challenge_hex\":\"{chal1}\",\"payout_address\":\"{payout_bech32}\",\"nonce\":0,\"solve_timestamp_secs\":{ts1}}}"
                    ),
                ),
            );
            assert_eq!(r_frozen.status_code, 503, "frozen chain must reject /mine/submit with 503");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_v62_cross_node_mined_block_gossip_sync() {
        let server_a = TestnetServer::bind(TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        })
        .expect("bind node A");
        let server_b = TestnetServer::bind(TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        })
        .expect("bind node B");
        let addr_b = server_b.local_addr().unwrap().to_string();
        let state_a = server_a.state();
        let state_b = server_b.state();

        // Run Node B to serve /health (probe) + /p2p/mined_block (gossip).
        let b_handle = thread::spawn(move || {
            server_b.serve_n_requests(2);
        });

        let ann = TestnetServer::route_request(
            &state_a,
            &HttpRequest::post_json(
                "/p2p/announce",
                format!("{{\"addr\":\"{addr_b}\",\"node_id\":2,\"height\":0}}"),
            ),
        );
        assert_eq!(ann.status_code, 200);
        assert!(TestnetServer::probe_external_peer_health(&state_a, &addr_b));

        // Mine a real block on Node A.
        let payout_addr = VernamAddress::from_bytes([0x55; 32]);
        let payout_bech32 = payout_addr.to_bech32m(Network::Testnet);
        let work = TestnetServer::route_request(&state_a, &HttpRequest::get("/mine/work"));
        let chal_hex = parse_json_str(&work.body, "challenge_hex").unwrap();
        let chal = parse_hex_32(&chal_hex).unwrap();
        let diff = parse_json_u64(&work.body, "network_difficulty").unwrap();
        let reward = parse_json_u64(&work.body, "reward_vern").unwrap();
        let solve_ts = parse_json_u64(&work.body, "solve_timestamp_secs").unwrap();

        let mut winning_nonce = 0u64;
        for n in 0..100_000u64 {
            let d = compute_public_mining_pow_digest(&chal, &payout_bech32, solve_ts, n);
            if NetworkDifficultyController::meets_target(&d, diff) {
                winning_nonce = n;
                break;
            }
        }
        let submit = TestnetServer::route_request(
            &state_a,
            &HttpRequest::post_json(
                "/mine/submit",
                format!(
                    "{{\"height\":0,\"challenge_hex\":\"{chal_hex}\",\"payout_address\":\"{payout_bech32}\",\"nonce\":{winning_nonce},\"solve_timestamp_secs\":{solve_ts}}}"
                ),
            ),
        );
        assert_eq!(submit.status_code, 200, "Node A submit failed: {}", submit.body);

        // Wait for Node B to receive and process the gossiped /p2p/mined_block.
        let _ = b_handle.join();
        let (a_height, a_prev, a_bal) = {
            let ga = state_a.lock().unwrap();
            (
                ga.public_mining_height,
                ga.prev_work_hash,
                ga.address_balances.get(&payout_addr).copied().unwrap_or(0),
            )
        };
        let (b_height, b_prev, b_bal, b_inv_ok) = {
            let gb = state_b.lock().unwrap();
            (
                gb.public_mining_height,
                gb.prev_work_hash,
                gb.address_balances.get(&payout_addr).copied().unwrap_or(0),
                gb.tokenomics.check_invariants().is_ok(),
            )
        };
        assert_eq!(a_height, 1);
        assert_eq!(b_height, 1, "Node B must sync public_mining_height via /p2p/mined_block");
        assert_eq!(a_prev, b_prev, "Node B prev_work_hash must match Node A");
        assert_eq!(a_bal, reward);
        assert_eq!(b_bal, reward, "Node B must credit exact mined payout to miner address");
        assert!(b_inv_ok, "Node B tokenomics conservation must hold");

        // Re-delivering the same mined block to Node B is idempotent (duplicate:true, no double credit).
        let dup_resp = TestnetServer::route_request(
            &state_b,
            &HttpRequest::post_json(
                "/p2p/mined_block",
                format!(
                    "{{\"height\":0,\"challenge_hex\":\"{chal_hex}\",\"prev_work_hash\":\"{}\",\"payout_address\":\"{payout_bech32}\",\"nonce\":{winning_nonce},\"required_diff\":{diff},\"solve_timestamp_secs\":{solve_ts}}}",
                    hex_encode(&[0u8; 32])
                ),
            ),
        );
        assert_eq!(dup_resp.status_code, 200);
        assert!(dup_resp.body.contains("\"duplicate\":true"));
        assert_eq!(
            state_b.lock().unwrap().address_balances.get(&payout_addr).copied(),
            Some(reward)
        );
    }

    #[test]
    fn test_v62_background_peer_health_probe_loop_promotes_live_peer() {
        let server = TestnetServer::bind(TestnetConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            num_buckets: 4,
            max_accounts: 64,
            data_dir: None,
            enforce_mining_anti_cartel: false,
        })
        .expect("bind server");
        let state = server.state();

        let live_peer = TcpListener::bind("127.0.0.1:0").expect("bind live peer");
        let live_peer_addr = live_peer.local_addr().unwrap().to_string();
        let stop_peer = Arc::new(AtomicBool::new(false));
        let stop_peer_c = Arc::clone(&stop_peer);
        let _ = live_peer.set_nonblocking(true);
        let peer_handle = thread::spawn(move || {
            let deadline = Instant::now() + Duration::from_secs(3);
            while !stop_peer_c.load(Ordering::Acquire) && Instant::now() < deadline {
                if let Ok((mut s, _)) = live_peer.accept() {
                    let _ = s.set_nonblocking(false);
                    let _ = s.set_read_timeout(Some(Duration::from_millis(200)));
                    let mut buf = [0u8; 256];
                    let _ = s.read(&mut buf);
                    let _ = s.write_all(
                        b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 15\r\n\r\n{\"status\":\"ok\"}",
                    );
                    let _ = s.flush();
                } else {
                    thread::sleep(Duration::from_millis(15));
                }
            }
        });

        let ann = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/announce",
                format!("{{\"addr\":\"{live_peer_addr}\",\"node_id\":88,\"height\":1}}"),
            ),
        );
        assert_eq!(ann.status_code, 200);
        assert!(
            !TestnetServer::route_request(&state, &HttpRequest::get("/p2p/peers"))
                .body
                .contains(&live_peer_addr)
        );

        server.start_peer_health_probe_loop_with_interval(Duration::from_millis(50));
        let mut promoted = false;
        for _ in 0..40 {
            let peers = TestnetServer::route_request(&state, &HttpRequest::get("/p2p/peers"));
            if peers.body.contains(&live_peer_addr) {
                promoted = true;
                break;
            }
            thread::sleep(Duration::from_millis(50));
        }
        server.stop_peer_health_probe_loop();
        stop_peer.store(true, Ordering::Release);
        let _ = peer_handle.join();
        assert!(
            promoted,
            "background peer health probe loop must automatically promote live peer to GET /p2p/peers"
        );
    }

    #[test]
    fn test_v62_observability_healthz_ready_and_metrics() {
        let state = Arc::new(Mutex::new(TestnetState::new(TestnetConfig::default()).unwrap()));

        let hz = TestnetServer::route_request(&state, &HttpRequest::get("/healthz"));
        assert_eq!(hz.status_code, 200);
        assert!(hz.body.contains("\"status\":\"alive\""));
        assert!(hz.body.contains(env!("CARGO_PKG_VERSION")));

        let ready_ok = TestnetServer::route_request(&state, &HttpRequest::get("/ready"));
        assert_eq!(ready_ok.status_code, 200);
        let status = TestnetServer::route_request(&state, &HttpRequest::get("/status"));
        assert!(status.body.contains("\"allow_dev_faucet\":true"));
        assert!(status.body.contains("\"safety_frozen\":false"));
        assert!(ready_ok.body.contains("\"status\":\"ready\""));

        let metrics = TestnetServer::route_request(&state, &HttpRequest::get("/metrics"));
        assert_eq!(metrics.status_code, 200);
        assert_eq!(metrics.content_type, "text/plain; version=0.0.4; charset=utf-8");
        for name in [
            "vernam_block_height",
            "vernam_public_mining_height",
            "vernam_public_mining_unique_miners_window",
            "vernam_safety_frozen",
            "vernam_peers_verified",
            "vernam_peers_announced",
            "vernam_circulating_supply_vern",
            "vernam_total_burned_vern",
            "vernam_total_minted_vern",
            "vernam_network_difficulty",
            "vernam_active_validators",
            "vernam_hardened_mode",
            "vernam_uptime_seconds",
        ] {
            assert!(
                metrics.body.contains(name),
                "GET /metrics missing required Prometheus metric: {name}"
            );
        }

        // Freeze chain -> GET /ready MUST return 503 and /metrics MUST report vernam_safety_frozen 1!
        state.lock().unwrap().finality_guard.restore_safety_freeze(
            vec![0, 1],
            Some("obs freeze test".to_string()),
            true,
        );
        let ready_frozen = TestnetServer::route_request(&state, &HttpRequest::get("/ready"));
        assert_eq!(ready_frozen.status_code, 503);
        let status = TestnetServer::route_request(&state, &HttpRequest::get("/status"));
        assert!(status.body.contains("\"safety_frozen\":true"));
        let metrics_frozen = TestnetServer::route_request(&state, &HttpRequest::get("/metrics"));
        assert!(metrics_frozen.body.contains("vernam_safety_frozen 1"));
    }

    #[test]
    fn test_v62_h15_signed_provenance_and_qkd_yields() {
        let keys = [
            devnet_genesis_validator_key(0),
            devnet_genesis_validator_key(1),
            devnet_genesis_validator_key(2),
            devnet_genesis_validator_key(3),
        ];
        let state = Arc::new(Mutex::new(TestnetState::new(TestnetConfig::default()).unwrap()));
        let req_bond = state.lock().unwrap().tokenomics.config().required_bond;

        let mut batch = PopMiner::mine_pad_batch(0, 8, 8).unwrap();
        let commit = PopMiner::commit_batch_for_epoch(&batch, 0);
        let r_c = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/commit", sign_pop_commit_body(&commit, &keys[0])),
        );
        assert_eq!(r_c.status_code, 200);
        let (ep, _, cp_id, ch, diff) = parse_challenge_only(0, &r_c.body);
        let rcpt = request_devnet_cosign(&state, 0, ep, &batch);
        let proof = PopMiner::answer_challenge(&mut batch, &ch).with_liveness(1, 1);
        let (nonce, _) = crate::pop_mining::grind_pop_difficulty_nonce(
            ch.challenge_r,
            &commit.batch_commitment,
            "",
            diff,
            0,
            100_000,
        )
        .unwrap();

        let signed_tier1 = sign_pop_submit_body_with_provenance(
            &proof,
            &rcpt,
            "",
            Some(nonce),
            Some(("tier1_etsi_qkd", PopTransportProvenance::Tier1EtsiQkd)),
            &keys[0],
        );

        // 1. Byzantine counterparty / MITM downgrades provenance tier1_etsi_qkd -> tier4_courier_vault:
        //    MUST fail 401 without slashing or consuming the pending PoP commit!
        let downgraded = signed_tier1.replace("tier1_etsi_qkd", "tier4_courier_vault");
        let r_down = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/submit", downgraded),
        );
        assert_eq!(r_down.status_code, 401, "H-15: downgraded provenance MUST fail 401");
        assert!(state.lock().unwrap().pending_pop_commits.contains_key(&0));
        assert_eq!(state.lock().unwrap().tokenomics.vault(0).unwrap().bond, req_bond);

        // 2. MITM mutates signal_yield_bits / decoy_yield_bits / vacuum_yield_bits:
        //    MUST fail 401 without slashing or consuming the pending PoP commit!
        let old_sig_y = format!("\"signal_yield_bits\":{}", proof.qkd_telemetry.signal_yield.to_bits());
        let new_sig_y = format!("\"signal_yield_bits\":{}", proof.qkd_telemetry.signal_yield.to_bits() ^ 1);
        let tampered_yield = signed_tier1.replace(&old_sig_y, &new_sig_y);
        assert_ne!(tampered_yield, signed_tier1);
        let r_yield = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/submit", tampered_yield),
        );
        assert_eq!(r_yield.status_code, 401, "H-15: mutated signal_yield_bits MUST fail 401");
        assert!(state.lock().unwrap().pending_pop_commits.contains_key(&0));

        // 3. Explicit zero-weight simulated_devnet provenance (even when validly signed) MUST fail 400 + rollback!
        let signed_sim = sign_pop_submit_body_with_provenance(
            &proof,
            &rcpt,
            "",
            Some(nonce),
            Some(("simulated_devnet", PopTransportProvenance::SimulatedDevnet)),
            &keys[0],
        );
        let r_sim = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/submit", signed_sim),
        );
        assert_eq!(r_sim.status_code, 400, "H-15: explicit simulated_devnet (0 bps) MUST be rejected with 400: {}", r_sim.body);
        assert!(state.lock().unwrap().pending_pop_commits.contains_key(&0));

        // 4. Genuine untampered tier1_etsi_qkd submission with counterparty_sig_hex MUST succeed 200!
        let cp_msg = pop_http_receipt_sign_bytes(&rcpt, PopTransportProvenance::Tier1EtsiQkd);
        let cp_sig = keys[cp_id as usize].sign_message(&cp_msg);
        let full_valid = format!(
            "{},\"counterparty_sig_hex\":\"{}\"}}",
            &signed_tier1[..signed_tier1.len() - 1],
            hex_encode(&cp_sig.ots_sig_bytes),
        );
        let r_ok = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json("/pop/submit", full_valid),
        );
        assert_eq!(r_ok.status_code, 200, "H-15: genuine signed tier1_etsi_qkd must succeed: {}", r_ok.body);
    }

    fn mine_single_public_block_via_http(
        state: &Arc<Mutex<TestnetState>>,
        payout_bech32: &str,
    ) -> HttpResponse {
        let work = TestnetServer::route_request(state, &HttpRequest::get("/mine/work"));
        assert_eq!(work.status_code, 200, "GET /mine/work failed: {}", work.body);
        let height = parse_json_u64(&work.body, "height").unwrap();
        let chal_hex = parse_json_str(&work.body, "challenge_hex").unwrap();
        let chal = parse_hex_32(&chal_hex).unwrap();
        let diff = parse_json_u64(&work.body, "network_difficulty").unwrap();
        let solve_ts = parse_json_u64(&work.body, "solve_timestamp_secs").unwrap();
        let mut winning_nonce = None;
        for n in 0..2_000_000u64 {
            let d = compute_public_mining_pow_digest(&chal, payout_bech32, solve_ts, n);
            if NetworkDifficultyController::meets_target(&d, diff) {
                winning_nonce = Some(n);
                break;
            }
        }
        let nonce = winning_nonce.expect("must find valid PoW nonce for test difficulty");
        TestnetServer::route_request(
            state,
            &HttpRequest::post_json(
                "/mine/submit",
                format!(
                    "{{\"height\":{height},\"challenge_hex\":\"{chal_hex}\",\"payout_address\":\"{payout_bech32}\",\"nonce\":{nonce},\"solve_timestamp_secs\":{solve_ts}}}"
                ),
            ),
        )
    }

    #[test]
    fn test_v62_asi_devnet_solo_miner_unthrottled() {
        // Local non-hardened devnet (hardened_mode == false, enforce_mining_anti_cartel == false):
        // a single desktop user mining alone must be able to mine > 10 consecutive blocks cleanly.
        let state = Arc::new(Mutex::new(TestnetState::new(TestnetConfig::default()).unwrap()));
        let solo_addr = VernamAddress::from_bytes([0x11; 32]).to_bech32m(Network::Testnet);

        for expected_h in 0..12u64 {
            let resp = mine_single_public_block_via_http(&state, &solo_addr);
            assert_eq!(
                resp.status_code, 200,
                "solo devnet miner must not be throttled on block {expected_h}: {}",
                resp.body
            );
            assert_eq!(parse_json_u64(&resp.body, "height"), Some(expected_h));
        }

        let g = state.lock().unwrap();
        assert_eq!(g.public_mining_height, 12);
        assert_eq!(g.recent_public_miners.len(), 12);
        assert_eq!(g.unique_public_miners_in_window(), 1);
        assert!(g.tokenomics.check_invariants().is_ok());
        let metrics = g.prometheus_metrics();
        assert!(
            metrics.contains("vernam_public_mining_unique_miners_window 1"),
            "metrics must report 1 unique miner in window: {metrics}"
        );
    }

    #[test]
    fn test_v62_asi_anti_cartel_dominance_cap_cooldown_and_gossip_sync() {
        // 1. Verify hardened_mode automatically enables anti-cartel enforcement.
        {
            let mut st_hard = TestnetState::new(TestnetConfig::default()).unwrap();
            assert!(!st_hard.mining_anti_cartel_enforced());
            let mut custom_keys = Vec::new();
            for vid in 0..4u64 {
                let k = HashOtsValidatorKey::from_seed(vid, [0xA0u8.wrapping_add(vid as u8); 32]);
                custom_keys.push(k.public_key());
            }
            st_hard.set_validator_pubkeys(custom_keys).unwrap();
            st_hard.enable_hardened_mode().unwrap();
            assert!(st_hard.mining_anti_cartel_enforced());
        }

        // 2. Test explicit anti-cartel enforcement at fast devnet difficulty.
        let mut cfg = TestnetConfig::default();
        cfg.enforce_mining_anti_cartel = true;
        let state = Arc::new(Mutex::new(TestnetState::new(cfg).unwrap()));

        let miner_a = VernamAddress::from_bytes([0xAA; 32]).to_bech32m(Network::Testnet);
        let miner_b = VernamAddress::from_bytes([0xBB; 32]).to_bech32m(Network::Testnet);

        // Block 0: Miner A succeeds.
        let r0 = mine_single_public_block_via_http(&state, &miner_a);
        assert_eq!(r0.status_code, 200, "Miner A block 0 must succeed: {}", r0.body);

        // Immediate second solve by Miner A (< 2s cooldown) MUST be rejected with 429!
        let r_cool = mine_single_public_block_via_http(&state, &miner_a);
        assert_eq!(
            r_cool.status_code, 429,
            "Miner A rapid burst within 2s cooldown must return 429: {}",
            r_cool.body
        );
        assert!(
            r_cool.body.contains("cooldown"),
            "cooldown rejection must mention cooldown: {}",
            r_cool.body
        );

        // Distinct honest Miner B can mine block 1 immediately (0s later)!
        let r1 = mine_single_public_block_via_http(&state, &miner_b);
        assert_eq!(
            r1.status_code, 200,
            "distinct honest Miner B must be allowed immediately: {}",
            r1.body
        );
        let metrics_2 = TestnetServer::route_request(&state, &HttpRequest::get("/metrics"));
        assert_eq!(metrics_2.status_code, 200);
        assert!(
            metrics_2
                .body
                .contains("vernam_public_mining_unique_miners_window 2"),
            "metrics must report 2 unique miners in window: {}",
            metrics_2.body
        );

        // Advance Miner A to 8 total wins inside the 16-block window (backdating timestamps past
        // the 2s cooldown after each win so only the 50% sliding-window dominance cap triggers).
        for _ in 0..7 {
            {
                let mut g = state.lock().unwrap();
                for (_, ts) in g.recent_public_miners.iter_mut() {
                    *ts = ts.saturating_sub(10);
                }
            }
            let r = mine_single_public_block_via_http(&state, &miner_a);
            assert_eq!(r.status_code, 200, "Miner A win up to 8/16 must succeed: {}", r.body);
        }

        // Backdate timestamps again so cooldown is completely elapsed; Miner A now holds 8 wins in
        // the 16-block window (9 total blocks mined: 8 by A, 1 by B).
        {
            let mut g = state.lock().unwrap();
            for (_, ts) in g.recent_public_miners.iter_mut() {
                *ts = ts.saturating_sub(10);
            }
            let a_wins = g
                .recent_public_miners
                .iter()
                .filter(|(addr, _)| addr == &miner_a)
                .count();
            assert_eq!(a_wins, PUBLIC_MINING_ANTI_CARTEL_MAX_WINS);
        }

        // 9th win attempt by Miner A MUST be rejected with 429 dominance cap!
        let r_cap = mine_single_public_block_via_http(&state, &miner_a);
        assert_eq!(
            r_cap.status_code, 429,
            "Miner A exceeding 8/16 (50%) window cap must return 429: {}",
            r_cap.body
        );
        assert!(
            r_cap.body.contains(
                "anti-cartel guard: payout address exceeded 50% share of recent 16-block mining window"
            ),
            "unexpected 429 error body: {}",
            r_cap.body
        );

        // Uppercase Bech32m variant of Miner A MUST NOT bypass the 50% cap!
        let miner_a_upper = miner_a.to_ascii_uppercase();
        let r_upper = mine_single_public_block_via_http(&state, &miner_a_upper);
        assert_eq!(
            r_upper.status_code, 429,
            "uppercase Bech32m alias must not bypass 50% cap: {}",
            r_upper.body
        );

        // Distinct honest Miner B MUST still be allowed immediately at the exact same height!
        {
            let mut g = state.lock().unwrap();
            for (_, ts) in g.recent_public_miners.iter_mut() {
                *ts = ts.saturating_sub(10);
            }
        }
        let r_b_ok = mine_single_public_block_via_http(&state, &miner_b);
        assert_eq!(
            r_b_ok.status_code, 200,
            "distinct honest Miner B must succeed while Miner A is capped: {}",
            r_b_ok.body
        );

        // Cross-node gossip (POST /p2p/mined_block) MUST STILL accept a valid block from Miner A
        // even when Miner A is at 8/16 in the window so nodes never diverge out of sync!
        let (h_gossip, prev_gossip, chal_gossip, diff_gossip, ts_gossip) = {
            let g = state.lock().unwrap();
            let h = g.public_mining_height;
            let prev = g.prev_work_hash;
            let chal = compute_public_mining_challenge(g.chain_id, h, &prev);
            let diff = g.public_mining_required_difficulty();
            let now_s = now_unix_secs();
            let ts = now_s.max(g.public_mining_min_solve_timestamp(now_s));
            (h, prev, chal, diff, ts)
        };
        let mut gossip_nonce = 0u64;
        for n in 0..2_000_000u64 {
            let d = compute_public_mining_pow_digest(&chal_gossip, &miner_a, ts_gossip, n);
            if NetworkDifficultyController::meets_target(&d, diff_gossip) {
                gossip_nonce = n;
                break;
            }
        }
        let r_gossip = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/mined_block",
                format!(
                    "{{\"height\":{h_gossip},\"challenge_hex\":\"{}\",\"prev_work_hash\":\"{}\",\"payout_address\":\"{miner_a}\",\"nonce\":{gossip_nonce},\"required_diff\":{diff_gossip},\"solve_timestamp_secs\":{ts_gossip}}}",
                    hex_encode(&chal_gossip),
                    hex_encode(&prev_gossip),
                ),
            ),
        );
        assert_eq!(
            r_gossip.status_code, 200,
            "POST /p2p/mined_block must NEVER reject valid gossip blocks for anti-cartel: {}",
            r_gossip.body
        );
        assert!(state.lock().unwrap().tokenomics.check_invariants().is_ok());
    }

    #[test]
    fn test_crit01_p2p_mined_block_lwma1_timestamp_and_diff_hardening() {
        let mut st = TestnetState::new(TestnetConfig::default()).unwrap();
        st.hardened_mode = true;
        let state = Arc::new(Mutex::new(st));

        let payout_addr = VernamAddress::from_bytes([0x99; 32]);
        let payout = payout_addr.to_bech32m(Network::Testnet);

        let (chal0, prev0, diff0) = {
            let g = state.lock().unwrap();
            assert_eq!(g.difficulty_controller.median_time_past(), 0);
            let c = compute_public_mining_challenge(g.chain_id, 0, &g.prev_work_hash);
            let d = g.public_mining_required_difficulty();
            assert_eq!(d, PUBLIC_MINING_MIN_DIFF_HARDENED);
            (c, g.prev_work_hash, d)
        };

        let find_nonce = |chal: &[u8; 32], addr: &str, ts: u64, diff: u64| -> u64 {
            for n in 0..5_000_000u64 {
                let d = compute_public_mining_pow_digest(chal, addr, ts, n);
                if NetworkDifficultyController::meets_target(&d, diff) {
                    return n;
                }
            }
            panic!("failed to find PoW nonce for diff={diff}");
        };

        // 1. Path A: Fabricated solve_timestamp_secs = 0 when mtp == 0 MUST be rejected (400)!
        let n_zero_ts = find_nonce(&chal0, &payout, 0, diff0);
        let r_zero_ts = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/mined_block",
                format!(
                    "{{\"height\":0,\"challenge_hex\":\"{}\",\"prev_work_hash\":\"{}\",\"payout_address\":\"{payout}\",\"nonce\":{n_zero_ts},\"required_diff\":{diff0},\"solve_timestamp_secs\":0}}",
                    hex_encode(&chal0),
                    hex_encode(&prev0),
                ),
            ),
        );
        assert_eq!(
            r_zero_ts.status_code, 400,
            "CRIT-01: solve_timestamp_secs=0 at genesis must be rejected: {}",
            r_zero_ts.body
        );
        assert_eq!(state.lock().unwrap().public_mining_height, 0);

        // 2. Ancient timestamp (now - MAX_FUTURE_DRIFT_SECS - 10) MUST be rejected (400)!
        let now_s = now_unix_secs();
        let ancient_ts = now_s.saturating_sub(crate::tokenomics::MAX_FUTURE_DRIFT_SECS + 10);
        let n_ancient = find_nonce(&chal0, &payout, ancient_ts, diff0);
        let r_ancient = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/mined_block",
                format!(
                    "{{\"height\":0,\"challenge_hex\":\"{}\",\"prev_work_hash\":\"{}\",\"payout_address\":\"{payout}\",\"nonce\":{n_ancient},\"required_diff\":{diff0},\"solve_timestamp_secs\":{ancient_ts}}}",
                    hex_encode(&chal0),
                    hex_encode(&prev0),
                ),
            ),
        );
        assert_eq!(r_ancient.status_code, 400);

        // 3. Future skew beyond now + MAX_FUTURE_DRIFT_SECS MUST be rejected (400)!
        let future_ts = now_s.saturating_add(crate::tokenomics::MAX_FUTURE_DRIFT_SECS + 10);
        let n_future = find_nonce(&chal0, &payout, future_ts, diff0);
        let r_future = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/mined_block",
                format!(
                    "{{\"height\":0,\"challenge_hex\":\"{}\",\"prev_work_hash\":\"{}\",\"payout_address\":\"{payout}\",\"nonce\":{n_future},\"required_diff\":{diff0},\"solve_timestamp_secs\":{future_ts}}}",
                    hex_encode(&chal0),
                    hex_encode(&prev0),
                ),
            ),
        );
        assert_eq!(r_future.status_code, 400);

        // 4. Mismatched required_diff (e.g. 0 or diff0 - 1) MUST be rejected (400)!
        let n_valid0 = find_nonce(&chal0, &payout, now_s, diff0);
        let r_bad_diff = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/mined_block",
                format!(
                    "{{\"height\":0,\"challenge_hex\":\"{}\",\"prev_work_hash\":\"{}\",\"payout_address\":\"{payout}\",\"nonce\":{n_valid0},\"required_diff\":0,\"solve_timestamp_secs\":{now_s}}}",
                    hex_encode(&chal0),
                    hex_encode(&prev0),
                ),
            ),
        );
        assert_eq!(
            r_bad_diff.status_code, 400,
            "CRIT-01: mismatched required_diff must be rejected"
        );

        // 5. Path B: Tampering solve_timestamp_secs by even +1s MUST fail PoW verification (400)!
        let r_tampered_ts = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/mined_block",
                format!(
                    "{{\"height\":0,\"challenge_hex\":\"{}\",\"prev_work_hash\":\"{}\",\"payout_address\":\"{payout}\",\"nonce\":{n_valid0},\"required_diff\":{diff0},\"solve_timestamp_secs\":{}}}",
                    hex_encode(&chal0),
                    hex_encode(&prev0),
                    now_s + 1,
                ),
            ),
        );
        assert_eq!(
            r_tampered_ts.status_code, 400,
            "CRIT-01: altering solve_timestamp_secs on a mined block must invalidate PoW"
        );

        // 6. Exact valid block with committed timestamp and exact required_diff MUST succeed (200)!
        let r_ok0 = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/mined_block",
                format!(
                    "{{\"height\":0,\"challenge_hex\":\"{}\",\"prev_work_hash\":\"{}\",\"payout_address\":\"{payout}\",\"nonce\":{n_valid0},\"required_diff\":{diff0},\"solve_timestamp_secs\":{now_s}}}",
                    hex_encode(&chal0),
                    hex_encode(&prev0),
                ),
            ),
        );
        assert_eq!(r_ok0.status_code, 200, "valid gossip block failed: {}", r_ok0.body);

        // 7. Monotonic floor: height 1 with solve_ts < prev_ts (now_s - 1) MUST be rejected (400)!
        let (chal1, prev1, diff1) = {
            let g = state.lock().unwrap();
            assert_eq!(g.public_mining_height, 1);
            assert_eq!(g.last_public_mining_ts, now_s);
            let c = compute_public_mining_challenge(g.chain_id, 1, &g.prev_work_hash);
            let d = g.public_mining_required_difficulty();
            (c, g.prev_work_hash, d)
        };
        let back_ts = now_s.saturating_sub(1);
        let n_back = find_nonce(&chal1, &payout, back_ts, diff1);
        let r_back = TestnetServer::route_request(
            &state,
            &HttpRequest::post_json(
                "/p2p/mined_block",
                format!(
                    "{{\"height\":1,\"challenge_hex\":\"{}\",\"prev_work_hash\":\"{}\",\"payout_address\":\"{payout}\",\"nonce\":{n_back},\"required_diff\":{diff1},\"solve_timestamp_secs\":{back_ts}}}",
                    hex_encode(&chal1),
                    hex_encode(&prev1),
                ),
            ),
        );
        assert_eq!(
            r_back.status_code, 400,
            "CRIT-01: non-monotonic solve_timestamp_secs < prev_ts must be rejected"
        );
    }
}
