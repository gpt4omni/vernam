//! Hierarchical Offline OTS Session Delegation + Linearly-Foldable Pure-IT Batch Authentication
//! (`Mode A` Stride-8 Poly-CW & `Mode B` Transferable Linear USS) for Vernam (`VRNM`).
//!
//! Zero external crates (`std` only), zero `unsafe` code.
//!
//! # Architecture (Uniting Air-Gapped Custody + 1B+ TPS Speed + Pure `P = NP`-Proof Security)
//! 1. **Cold Root Custody ([`SessionDelegationCert`])**:
//!    - An air-gapped `vrnm1...` WOTS+ Merkle wallet signs **ONE** compact delegation certificate
//!      per `(shard_id, epoch_start..=epoch_end)` (WAL-burned offline under `TxDomain::KeyRotate`),
//!      binding a strict `max_spend_cap`, `max_seq`, `allowed_lane`, and `session_key_root`.
//!    - Amortized over `1,000,000` txs in an epoch, root WOTS+ overhead collapses to `~0.0024 B/tx`.
//!    - Compromising a hot signer/agent can NEVER exceed `max_spend_cap` or `epoch_end` and can
//!      never touch the cold root vault.
//!    - [`SessionDelegationHeader`] is designed for direct embedding in `agent_capability.rs` and
//!      `it_stream_channel.rs` with zero duplicate delegation structs.
//! 2. **Compact Fast-Path Wire Layouts ([`CompactFastTx`] & [`ImplicitSeqBatchSoA`])**:
//!    - [`CompactFastTx`]: `20 B/tx` explicit-nonce layout packed injectively into 2 canonical
//!      `F_(2^127 - 1)` limbs `(w0, w1)`.
//!    - [`ImplicitSeqBatchSoA`] (`auth_mode = 2`): `16 B/tx` SoA layout (`senders: [u32]`,
//!      `recipients: [u32]`, `amounts: [u64]`) where verifiers supply `page_id = last_page + 1`
//!      implicitly into `w1` so any replay, drop, or reorder immediately invalidates the batch tag!
//! 3. **Mode A - Stride-8 Poly-CW Folded Batch Auth (Zero Degree Blowup, Pure-IT `P = NP`-Proof)**:
//!    - Each sender `u` and verifier `h` share scalar `r_{u,h} in F_p*` + strictly single-use burned
//!      additive pad `s_{u,batch,h} in F_p` bound to `(shard_id, epoch, batch_seq, start_page)`.
//!    - Stride-8 Horner evaluates 8 lanes simultaneously over `F_(2^127 - 1)`.
//!    - Folded across senders under post-commit non-zero `gamma` (`0 -> 1`) into an `N`-verifier
//!      evaluation vector `[T_0 .. T_{N-1}]` (`16 * N` bytes total, ZERO polynomial degree blowup!).
//!    - Pure-IT soundness: `<= 2 * B_u / (2^127 - 1)` (`< 2^-110` for `B_u = 16,384`).
//! 4. **Mode B: Linear Folded Multireceiver USS (Exact Degree `N - 1`, Pure-IT `P = NP`-Proof)**:
//!    - Strictly linear per-tx degree-`(N - 1)` polynomials `sigma_i(X) = A_{0,i}(X) + w0_i * A_{1,i}(X) + w1_i * A_{2,i}(X)`.
//!    - Folded under context-bound post-commit `gamma` into ONE exact degree-`(N - 1)` polynomial
//!      `Sigma_batch(X) = sum_{i=0}^{B-1} gamma^i * sigma_i(X)` (`16 * N` bytes TOTAL for `16,384`
//!      txs = `0.015 B/tx`), verifiable by any honest verifier `V_h` against `N - 1` colluders
//!      with forgery probability `<= B / (2^127 - 1)` (`< 2^-112` for `B = 16,384`).
//!    - **Consensus Transferability Boundary (H-02):** Because degree `N - 1` has zero algebraic
//!      redundancy across `N` verifier points, a dishonest signer who holds `A_0..A_2` can craft a
//!      polynomial accepted by a subset `S` of verifiers and rejected by `N \ S`. Consequently,
//!      standalone degree-`(N - 1)` Mode B USS is **not** algebraically transferable against a
//!      dishonest signer; consensus-critical settlement requires `AuthTier::HybridDual` or BFT
//!      quorum gating strictly before irreversible slot burn.
//! 5. **`O(log B)` Bisection Blame (`bisect_invalid_tx`) & Compact Fraud Proofs (`<= 3.5 KB`)**:
//!    - Pinpoints the exact offending tx index in `<= ceil(log2(B))` steps (or blames a cheating
//!      proposer who refuses/corrupts bisection halves).
//!    - [`DelegationCapBreachProof::to_compact_fraud_bytes`] serializes strictly `<= 3,500 B` for
//!      direct inclusion inside `UniversalFraudCert` (`<= 4,096 B`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    )
))]
const UNIX_O_NOFOLLOW: i32 = 0o100000;

#[cfg(all(
    target_os = "linux",
    not(any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    ))
))]
const UNIX_O_NOFOLLOW: i32 = 0o400000;

#[cfg(any(
    target_os = "macos",
    target_os = "freebsd",
    target_os = "openbsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
const UNIX_O_NOFOLLOW: i32 = 0x0100;

#[cfg(all(
    unix,
    not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))
))]
const UNIX_O_NOFOLLOW: i32 = 0;

/// Maximum hot session WAL file size read into RAM (`L-20`: bounds OOM DoS on untrusted WAL files).
const MAX_HOT_SESSION_WAL_BYTES: u64 = 16 * 1024 * 1024;

/// Process-local lock registry ensuring exclusive hot-session WAL ownership even on non-Linux
/// POSIX targets where `fcntl`/`flock` semantics are per-process (`L-20`).
fn hot_wal_inproc_locks() -> &'static Mutex<BTreeSet<PathBuf>> {
    static LOCKS: OnceLock<Mutex<BTreeSet<PathBuf>>> = OnceLock::new();
    LOCKS.get_or_init(|| Mutex::new(BTreeSet::new()))
}

struct HotWalInProcGuard(PathBuf);

impl HotWalInProcGuard {
    fn acquire(path: &Path) -> Result<Self, SessionError> {
        let key = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
        let mut guard = hot_wal_inproc_locks()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if !guard.insert(key.clone()) {
            return Err(SessionError::Ots(format!(
                "L-20: hot WAL {} is already open in this process",
                path.display()
            )));
        }
        Ok(Self(key))
    }
}

impl Drop for HotWalInProcGuard {
    fn drop(&mut self) {
        let mut guard = hot_wal_inproc_locks()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        guard.remove(&self.0);
    }
}

use crate::address::VernamAddress;
use crate::field::{
    PRIME_P, add_mod, ct_eq_u128, fill_os_random, mul_mod, random_field_elem,
    random_nonzero_field_elem, sub_mod, zeroize_slice, zeroize_u128,
};
use crate::keccak::{Sha3_256, ct_eq_32, sha3_256_domain, shake256};
use crate::ots_sig::{
    OTS_PUBKEY_BYTES, OtsError, OtsPublicKey, OtsSignature, TxDomain, UNSIGNED_TX_SIGNING_BYTES,
    UnsignedTx, verify_ots_signature,
};
use crate::ots_wal::{
    DEFAULT_KDF_ROUNDS, MAX_KDF_ROUNDS, MIN_KDF_ROUNDS, OtsKeystoreWal, derive_keystore_keys,
};

/// Canonical version byte for [`SessionDelegationHeader`].
pub const SESSION_DELEGATION_VERSION: u8 = 1;

/// Exact serialized byte length of [`SessionDelegationHeader`].
/// `version(1) + chain_id(8) + shard_id(2) + epoch_start(8) + epoch_end(8) + max_spend_cap(8)
///  + max_seq(8) + allowed_lane(1) + owner_address(32) + session_key_root(32)
///  + has_owner_account_idx(1) + owner_account_idx(4) = 113` bytes.
pub const SESSION_HEADER_BYTES: usize = 113;

/// Exact wire byte length of an explicit-nonce [`CompactFastTx`].
pub const COMPACT_FAST_TX_BYTES: usize = 20;

/// Exact wire byte length per tx in `auth_mode = 2` [`ImplicitSeqBatchSoA`].
pub const IMPLICIT_SEQ_TX_WIRE_BYTES: usize = 16;

/// Maximum amount encodable in a 56-bit compact fast-path amount field (`2^56 - 1 > 21M VRNM`).
pub const MAX_COMPACT_AMOUNT: u64 = (1u64 << 56) - 1;

/// Hard size cap for compact fraud proof bytes (`<= 3,950 B`, fitting inside `4,096 B`
/// `UniversalFraudCert` even for cold wallet tree heights up to `H = 20` and `138 B` `UnsignedTx`, C-10).
pub const MAX_COMPACT_FRAUD_PROOF_BYTES: usize = 3_950;

/// Errors produced by session delegation, Mode A/B batch folding, bisection, or fraud tracking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionError {
    Ots(String),
    InvalidEncoding(String),
    InvalidParameters(&'static str),
    ChainIdMismatch { expected: u64, got: u64 },
    ShardMismatch { expected: u16, got: u16 },
    EpochOutOfWindow { current: u64, start: u64, end: u64 },
    SpendCapExceeded { attempted_total: u64, max_cap: u64 },
    SeqLimitExceeded { seq: u64, max_seq: u64 },
    ImplicitSeqMismatch { sender: u32, expected: u64, got: u64 },
    PadAlreadyBurned,
    MissingVerifierKey,
    BatchAuthFailed { verifier_idx: usize },
    FraudProofTooLarge { len: usize, max: usize },
    InvalidSessionSignature,
    UnauthenticatedStateWitness,
}

impl fmt::Display for SessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for SessionError {}

impl From<OtsError> for SessionError {
    fn from(e: OtsError) -> Self {
        Self::Ots(e.to_string())
    }
}

// ============================================================================
// 1. Hierarchical Offline OTS Session Delegation
// ============================================================================

/// Authorized execution lane bound into a [`SessionDelegationHeader`].
///
/// Discriminants are aligned directly to single-bit `CAP_DOMAIN_*` bitmasks (C-28 defense-in-depth)
/// so lane values never collide with multi-bit domain masks across `protocol_bridge.rs`,
/// `agent_capability.rs`, and `it_stream_channel.rs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum SessionLane {
    Express = 0x01,
    Shielded = 0x02,
    ItStreamChannel = 0x04,
    AgentCapability = 0x10,
    ShardTeleport = 0x20,
}

impl SessionLane {
    #[inline]
    pub const fn to_u8(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_u8(b: u8) -> Option<Self> {
        match b {
            0x01 => Some(Self::Express),
            0x02 => Some(Self::Shielded),
            0x04 => Some(Self::ItStreamChannel),
            0x10 => Some(Self::AgentCapability),
            0x20 => Some(Self::ShardTeleport),
            _ => None,
        }
    }
}

/// Reusable, canonical delegation header signed once offline by an air-gapped `vrnm1...` root wallet.
///
/// Directly embeddable in `agent_capability.rs` and `it_stream_channel.rs` so hot agents,
/// streaming channels, and fast-path shard sessions share one unified cap/window model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SessionDelegationHeader {
    pub version: u8,
    pub chain_id: u64,
    pub shard_id: u16,
    pub epoch_start: u64,
    pub epoch_end: u64,
    pub max_spend_cap: u64,
    pub max_seq: u64,
    pub allowed_lane: SessionLane,
    pub owner_address: VernamAddress,
    pub session_key_root: [u8; 32],
    /// Optional numeric account index binding `CompactFastTx.sender_idx` to this delegation (`H-13`).
    /// Must be `Some(idx)` for any 20-byte `CompactFastTx` spend to be accepted.
    pub owner_account_idx: Option<u32>,
}

impl SessionDelegationHeader {
    /// Construct a validated [`SessionDelegationHeader`].
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        chain_id: u64,
        shard_id: u16,
        epoch_start: u64,
        epoch_end: u64,
        max_spend_cap: u64,
        max_seq: u64,
        allowed_lane: SessionLane,
        owner_address: VernamAddress,
        session_key_root: [u8; 32],
    ) -> Result<Self, SessionError> {
        if epoch_end < epoch_start {
            return Err(SessionError::InvalidParameters(
                "epoch_end must be >= epoch_start",
            ));
        }
        if max_seq == 0 {
            return Err(SessionError::InvalidParameters("max_seq must be >= 1"));
        }
        Ok(Self {
            version: SESSION_DELEGATION_VERSION,
            chain_id,
            shard_id,
            epoch_start,
            epoch_end,
            max_spend_cap,
            max_seq,
            allowed_lane,
            owner_address,
            session_key_root,
            owner_account_idx: None,
        })
    }

    /// Bind an explicit Express account index (`owner_account_idx`) for `CompactFastTx` sender checks (`H-13`).
    #[inline]
    pub const fn with_owner_account_idx(mut self, owner_account_idx: u32) -> Self {
        self.owner_account_idx = Some(owner_account_idx);
        self
    }

    /// Canonical 113-byte big-endian encoding.
    pub fn to_bytes(&self) -> [u8; SESSION_HEADER_BYTES] {
        let mut out = [0u8; SESSION_HEADER_BYTES];
        out[0] = self.version;
        out[1..9].copy_from_slice(&self.chain_id.to_be_bytes());
        out[9..11].copy_from_slice(&self.shard_id.to_be_bytes());
        out[11..19].copy_from_slice(&self.epoch_start.to_be_bytes());
        out[19..27].copy_from_slice(&self.epoch_end.to_be_bytes());
        out[27..35].copy_from_slice(&self.max_spend_cap.to_be_bytes());
        out[35..43].copy_from_slice(&self.max_seq.to_be_bytes());
        out[43] = self.allowed_lane.to_u8();
        out[44..76].copy_from_slice(self.owner_address.as_bytes());
        out[76..108].copy_from_slice(&self.session_key_root);
        match self.owner_account_idx {
            Some(idx) => {
                out[108] = 1;
                out[109..113].copy_from_slice(&idx.to_be_bytes());
            }
            None => {
                out[108] = 0;
            }
        }
        out
    }

    /// Deserialize from canonical 113-byte encoding.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SessionError> {
        if bytes.len() != SESSION_HEADER_BYTES {
            return Err(SessionError::InvalidEncoding(format!(
                "SessionDelegationHeader len {} != expected {SESSION_HEADER_BYTES}",
                bytes.len()
            )));
        }
        let version = bytes[0];
        if version != SESSION_DELEGATION_VERSION {
            return Err(SessionError::InvalidEncoding(format!(
                "unsupported SessionDelegationHeader version {version}"
            )));
        }
        let chain_id = u64::from_be_bytes(bytes[1..9].try_into().unwrap());
        let shard_id = u16::from_be_bytes(bytes[9..11].try_into().unwrap());
        let epoch_start = u64::from_be_bytes(bytes[11..19].try_into().unwrap());
        let epoch_end = u64::from_be_bytes(bytes[19..27].try_into().unwrap());
        let max_spend_cap = u64::from_be_bytes(bytes[27..35].try_into().unwrap());
        let max_seq = u64::from_be_bytes(bytes[35..43].try_into().unwrap());
        let allowed_lane = SessionLane::from_u8(bytes[43])
            .ok_or_else(|| SessionError::InvalidEncoding("invalid SessionLane".into()))?;
        let mut owner = [0u8; 32];
        let mut root = [0u8; 32];
        owner.copy_from_slice(&bytes[44..76]);
        root.copy_from_slice(&bytes[76..108]);
        let owner_account_idx = match bytes[108] {
            0 => {
                if bytes[109..113] != [0u8; 4] {
                    return Err(SessionError::InvalidEncoding(
                        "non-zero padding for None owner_account_idx".into(),
                    ));
                }
                None
            }
            1 => Some(u32::from_be_bytes(bytes[109..113].try_into().unwrap())),
            other => {
                return Err(SessionError::InvalidEncoding(format!(
                    "invalid owner_account_idx tag {other}"
                )));
            }
        };
        if epoch_end < epoch_start || max_seq == 0 {
            return Err(SessionError::InvalidParameters(
                "invalid epoch window or max_seq == 0",
            ));
        }
        Ok(Self {
            version,
            chain_id,
            shard_id,
            epoch_start,
            epoch_end,
            max_spend_cap,
            max_seq,
            allowed_lane,
            owner_address: VernamAddress::from_bytes(owner),
            session_key_root: root,
            owner_account_idx,
        })
    }

    /// Canonical domain-separated signing bytes signed by the cold WOTS+ Merkle root.
    pub fn signing_bytes(&self) -> Vec<u8> {
        let mut msg = Vec::with_capacity(21 + SESSION_HEADER_BYTES);
        msg.extend_from_slice(b"VRNM_SESSION_DELEG_V1");
        msg.extend_from_slice(&self.to_bytes());
        msg
    }

    /// Deterministic 32-byte delegation identifier (`SHA3-256`).
    pub fn cert_id(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_SESSION_CERT_ID_V1");
        h.update(&self.to_bytes());
        h.finalize()
    }
}

/// Offline-signed epoch session delegation certificate authorizing a hot fast-path key set
/// strictly within `(shard_id, epoch_start..=epoch_end, max_spend_cap, max_seq)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SessionDelegationCert {
    pub header: SessionDelegationHeader,
    pub owner_pubkey: OtsPublicKey,
    pub owner_sig: OtsSignature,
}

impl SessionDelegationCert {
    /// Sign a [`SessionDelegationHeader`] offline on an air-gapped [`OtsKeystoreWal`],
    /// enforcing keystore `chain_id` binding (L-01) and `min_onchain_leaf` backup-restore guard
    /// (H-22), permanently WAL-burning one regular OTS leaf while preserving the reserved emergency
    /// `KeyRotate` leaf.
    pub fn sign_offline(
        ks: &mut OtsKeystoreWal,
        header: SessionDelegationHeader,
        min_onchain_leaf: Option<u32>,
    ) -> Result<Self, SessionError> {
        if ks.address() != header.owner_address {
            return Err(SessionError::InvalidParameters(
                "keystore address does not match SessionDelegationHeader.owner_address",
            ));
        }
        // L-01: Enforce keystore network chain_id binding before burning any WOTS+ leaf.
        let expected_chain_id = ks.network().chain_id();
        if header.chain_id != expected_chain_id {
            return Err(SessionError::ChainIdMismatch {
                expected: expected_chain_id,
                got: header.chain_id,
            });
        }
        let msg = header.signing_bytes();
        let owner_sig = ks.sign_message_crash_safe_with_min_leaf(
            TxDomain::KeyRotate,
            header.chain_id,
            &msg,
            min_onchain_leaf,
        )?;
        Ok(Self {
            header,
            owner_pubkey: ks.public_key(),
            owner_sig,
        })
    }

    /// Independently verify this delegation certificate 100% offline.
    pub fn verify_offline(
        &self,
        expected_chain_id: u64,
        current_epoch: u64,
    ) -> Result<(), SessionError> {
        // L-23: Re-validate header.version, max_seq > 0, epoch window, and Express owner_account_idx
        // on manually constructed in-memory structs as well as wire-decoded certificates.
        if self.header.version != SESSION_DELEGATION_VERSION {
            return Err(SessionError::InvalidParameters(
                "L-23: unsupported session delegation version",
            ));
        }
        if self.header.max_seq == 0 {
            return Err(SessionError::InvalidParameters(
                "L-23: session delegation max_seq must be > 0",
            ));
        }
        if self.header.epoch_start > self.header.epoch_end {
            return Err(SessionError::InvalidParameters(
                "L-23: session delegation epoch_start > epoch_end",
            ));
        }
        if self.header.allowed_lane == SessionLane::Express
            && self.header.owner_account_idx.is_none()
        {
            return Err(SessionError::InvalidParameters(
                "L-23: Express lane delegation requires explicit owner_account_idx",
            ));
        }
        if self.header.chain_id != expected_chain_id {
            return Err(SessionError::ChainIdMismatch {
                expected: expected_chain_id,
                got: self.header.chain_id,
            });
        }
        if current_epoch < self.header.epoch_start || current_epoch > self.header.epoch_end {
            return Err(SessionError::EpochOutOfWindow {
                current: current_epoch,
                start: self.header.epoch_start,
                end: self.header.epoch_end,
            });
        }
        if self.owner_pubkey.address() != self.header.owner_address {
            return Err(SessionError::InvalidParameters(
                "owner_pubkey does not derive header.owner_address",
            ));
        }
        verify_ots_signature(
            &self.owner_pubkey,
            TxDomain::KeyRotate,
            expected_chain_id,
            &self.header.signing_bytes(),
            &self.owner_sig,
        )?;
        Ok(())
    }

    /// Stateful verification and replay-burning helper (`M-22`, `H-28`):
    /// - Enforces [`Self::verify_offline`].
    /// - Enforces verifier-side `AuthTier::HybridDual` / `AuthTier::ItUss` tier pins on BOTH
    ///   `SpentLeafRegistry` AND `UssVerifierKeyStore` (blocking pre-first-spend `HybridDual -> OtsHash`
    ///   delegation downgrades when an account is enrolled in USS before its first OTS spend!).
    /// - Rejects duplicate `cert_id`s in `seen_certs`.
    /// - Atomically burns `(owner_address, owner_sig.leaf_index, cert_id)` in `leaf_registry`
    ///   so replaying a delegation cert into a fresh `SessionCapTracker` cannot reset its spend cap.
    pub fn verify_and_burn_stateful(
        &self,
        expected_chain_id: u64,
        current_epoch: u64,
        leaf_registry: &mut crate::ots_sig::SpentLeafRegistry,
        uss_store: Option<&crate::uss_it::UssVerifierKeyStore>,
        seen_certs: &mut BTreeSet<[u8; 32]>,
    ) -> Result<(), SessionError> {
        self.verify_offline(expected_chain_id, current_epoch)?;
        if let Some(pinned_tier) = leaf_registry.required_auth_tier(&self.header.owner_address)
            && pinned_tier != crate::ots_sig::AuthTier::OtsHash
        {
            return Err(SessionError::Ots(format!(
                "M-22: owner account pins {pinned_tier:?}; OTS-only session delegation rejected"
            )));
        }
        // H-28: Also consult `UssVerifierKeyStore` so a provisioned `HybridDual` / `ItUss` account
        // CANNOT be downgraded to OTS-only session delegation before its first on-chain spend.
        if let Some(store) = uss_store {
            let owner_raw = *self.header.owner_address.as_bytes();
            if let Some(req_u8) = store.required_auth_tier_u8(owner_raw)
                && crate::ots_sig::AuthTier::from_u8(req_u8) != Some(crate::ots_sig::AuthTier::OtsHash)
            {
                return Err(SessionError::Ots(format!(
                    "H-28: owner account pins AuthTier({req_u8}) in UssVerifierKeyStore; OTS-only session delegation rejected"
                )));
            }
            if store.has_enrolled_account(owner_raw) {
                return Err(SessionError::Ots(
                    "H-28: owner account has enrolled Pure-IT USS shares; OTS-only session delegation rejected"
                        .into(),
                ));
            }
        }
        let cid = self.cert_id();
        if seen_certs.contains(&cid) {
            return Err(SessionError::Ots(
                "M-22: session delegation cert_id already activated (replay rejected)".into(),
            ));
        }
        leaf_registry.mark_spent(self.header.owner_address, self.owner_sig.leaf_index, cid)?;
        seen_certs.insert(cid);
        Ok(())
    }

    /// Validator-path strict stateful verification requiring a mandatory [`UssVerifierKeyStore`]
    /// (`H-28`) so callers can never accidentally omit the USS pre-first-spend downgrade guard.
    pub fn verify_and_burn_stateful_validator(
        &self,
        expected_chain_id: u64,
        current_epoch: u64,
        leaf_registry: &mut crate::ots_sig::SpentLeafRegistry,
        uss_store: &crate::uss_it::UssVerifierKeyStore,
        seen_certs: &mut BTreeSet<[u8; 32]>,
    ) -> Result<(), SessionError> {
        self.verify_and_burn_stateful(
            expected_chain_id,
            current_epoch,
            leaf_registry,
            Some(uss_store),
            seen_certs,
        )
    }

    #[inline]
    pub fn cert_id(&self) -> [u8; 32] {
        self.header.cert_id()
    }

    /// Canonical binary serialization.
    pub fn to_bytes(&self) -> Vec<u8> {
        let sig_bytes = self.owner_sig.to_bytes();
        let mut out = Vec::with_capacity(SESSION_HEADER_BYTES + OTS_PUBKEY_BYTES + 4 + sig_bytes.len());
        out.extend_from_slice(&self.header.to_bytes());
        out.extend_from_slice(&self.owner_pubkey.to_bytes());
        out.extend_from_slice(&(sig_bytes.len() as u32).to_be_bytes());
        out.extend_from_slice(&sig_bytes);
        out
    }

    /// Deserialize from bytes produced by [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SessionError> {
        let min_len = SESSION_HEADER_BYTES + OTS_PUBKEY_BYTES + 4;
        if bytes.len() < min_len {
            return Err(SessionError::InvalidEncoding(
                "SessionDelegationCert truncated".into(),
            ));
        }
        let header = SessionDelegationHeader::from_bytes(&bytes[..SESSION_HEADER_BYTES])?;
        let pk_end = SESSION_HEADER_BYTES + OTS_PUBKEY_BYTES;
        let owner_pubkey = OtsPublicKey::from_bytes(&bytes[SESSION_HEADER_BYTES..pk_end])?;
        let sig_len_u32 = u32::from_be_bytes(bytes[pk_end..pk_end + 4].try_into().unwrap());
        let sig_len = usize::try_from(sig_len_u32).map_err(|_| {
            SessionError::InvalidEncoding("SessionDelegationCert sig_len exceeds usize".into())
        })?;
        let sig_start = pk_end + 4;
        let expected_len = sig_start.checked_add(sig_len).ok_or_else(|| {
            SessionError::InvalidEncoding("SessionDelegationCert length overflow".into())
        })?;
        if bytes.len() != expected_len {
            return Err(SessionError::InvalidEncoding(
                "SessionDelegationCert trailing/truncated sig bytes".into(),
            ));
        }
        let owner_sig = OtsSignature::from_bytes(&bytes[sig_start..])?;
        Ok(Self {
            header,
            owner_pubkey,
            owner_sig,
        })
    }
}

// ============================================================================
// 2. Delegation Spend-Cap / Epoch-Expiry Breach Fraud Proof (<= 3.5 KB)
// ============================================================================

/// Randomized 128-bit (`n = 16 B`, `w = 16`) Winternitz WOTS+ parameters for hot-session spend
/// authentication committed by `SessionDelegationHeader.session_key_root` (H-03 + H-20).
///
/// Binds a 256-bit per-tree `pub_seed` and `parent_idx` into every chain/Merkle hash (blocking
/// multi-target precomputation) and mixes a fresh 128-bit per-signature `sig_rand` into
/// `hot_sess_spend_msg16` (blocking chosen-message birthday collisions).
const HOT_SESS_WOTS_LEN: usize = 35;
const HOT_SESS_OTS_HEIGHT: usize = 6; // 64 hot leaves per compact session tree
const HOT_SESS_OTS_LEAVES: usize = 1 << HOT_SESS_OTS_HEIGHT;
const HOT_SESS_SIG_BYTES: usize = 2 + 32 + 16 + HOT_SESS_WOTS_LEN * 16 + HOT_SESS_OTS_HEIGHT * 16; // 706 B
const HOT_SESS_WAL_MAGIC: &[u8; 8] = b"VRNMHSW1";
const HOT_SESS_WAL_MAGIC_V2: &[u8; 8] = b"VRNMHSW2";
const HOT_SESS_WAL_HEADER_LEN: usize = 8 + 32 + 32 + 32; // magic + seed + pub_seed + header_mac = 104 B
// V2 encrypted header: magic(8) + flags(4) + kdf_rounds(4) + salt(32) + enc_seed(32) + pub_seed(32) + hdr_mac(32) = 144 B
const HOT_SESS_WAL_V2_HEADER_LEN: usize = 8 + 4 + 4 + 32 + 32 + 32 + 32;
const HOT_SESS_WAL_FLAG_ENCRYPTED: u32 = 0x0000_0001;
const HOT_SESS_WAL_REC_LEN: usize = 8 + 2 + 16 + 32; // seq + leaf + sig_rand + rec_mac = 58 B
/// Compact 44-byte witness prefix for non-canonical offending tx payloads
/// (`b"DX40" || tx_len_u64_le || tx_digest_32`, C-01).
const NON_CANONICAL_TX_WITNESS_MAGIC: &[u8; 4] = b"DX40";
const NON_CANONICAL_TX_WITNESS_LEN: usize = 4 + 8 + 32;

#[inline]
fn hot_sess_chain_step(
    pub_seed: &[u8; 32],
    leaf_idx: u16,
    chain_idx: u8,
    step: u8,
    val: &[u8; 16],
) -> [u8; 16] {
    let mut pre = [0u8; 32 + 2 + 1 + 1 + 16];
    pre[0..32].copy_from_slice(pub_seed);
    pre[32..34].copy_from_slice(&leaf_idx.to_le_bytes());
    pre[34] = chain_idx;
    pre[35] = step;
    pre[36..52].copy_from_slice(val);
    let mut d = sha3_256_domain(b"VRNM_HOTSESS_WOTS_F_V2", &pre);
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    zeroize_slice(&mut pre);
    zeroize_slice(&mut d);
    out
}

#[inline]
fn hot_sess_sk_elem(seed: &[u8; 32], pub_seed: &[u8; 32], leaf_idx: u16, chain_idx: u8) -> [u8; 16] {
    let mut pre = [0u8; 32 + 32 + 2 + 1];
    pre[0..32].copy_from_slice(seed);
    pre[32..64].copy_from_slice(pub_seed);
    pre[64..66].copy_from_slice(&leaf_idx.to_le_bytes());
    pre[66] = chain_idx;
    let mut d = sha3_256_domain(b"VRNM_HOTSESS_WOTS_SK_V2", &pre);
    zeroize_slice(&mut pre);
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    zeroize_slice(&mut d);
    out
}

#[inline]
fn hot_sess_leaf_pk(
    pub_seed: &[u8; 32],
    leaf_idx: u16,
    endpoints: &[[u8; 16]; HOT_SESS_WOTS_LEN],
) -> [u8; 16] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_HOTSESS_WOTS_PK_V2");
    h.update(pub_seed);
    h.update(&leaf_idx.to_le_bytes());
    for ep in endpoints {
        h.update(ep);
    }
    let d = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    out
}

#[inline]
fn hot_sess_merkle_parent(
    pub_seed: &[u8; 32],
    level: u8,
    parent_idx: u16,
    left: &[u8; 16],
    right: &[u8; 16],
) -> [u8; 16] {
    let mut pre = [0u8; 32 + 1 + 2 + 16 + 16];
    pre[0..32].copy_from_slice(pub_seed);
    pre[32] = level;
    pre[33..35].copy_from_slice(&parent_idx.to_le_bytes());
    pre[35..51].copy_from_slice(left);
    pre[51..67].copy_from_slice(right);
    let d = sha3_256_domain(b"VRNM_HOTSESS_MT_NODE_V2", &pre);
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    out
}

#[inline]
fn hot_sess_nibbles(msg16: &[u8; 16]) -> [u8; HOT_SESS_WOTS_LEN] {
    let mut out = [0u8; HOT_SESS_WOTS_LEN];
    let mut csum: u16 = 0;
    for i in 0..16 {
        let hi = (msg16[i] >> 4) & 0x0F;
        let lo = msg16[i] & 0x0F;
        out[2 * i] = hi;
        out[2 * i + 1] = lo;
        csum += (15 - hi as u16) + (15 - lo as u16);
    }
    out[32] = ((csum >> 8) & 0x0F) as u8;
    out[33] = ((csum >> 4) & 0x0F) as u8;
    out[34] = (csum & 0x0F) as u8;
    out
}

#[inline]
fn hot_sess_root_commitment(pub_seed: &[u8; 32], root_16: &[u8; 16]) -> [u8; 32] {
    let mut pre = [0u8; 48];
    pre[0..32].copy_from_slice(pub_seed);
    pre[32..48].copy_from_slice(root_16);
    sha3_256_domain(b"VRNM_HOT_SESS_ROOT_V2", &pre)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn hot_sess_spend_msg16_from_digest(
    pub_seed: &[u8; 32],
    sig_rand: &[u8; 16],
    cert_id: &[u8; 32],
    lane: SessionLane,
    shard_id: u16,
    epoch: u64,
    amount: u64,
    seq: u64,
    tx_len: u64,
    tx_digest: &[u8; 32],
) -> [u8; 16] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_HOTSESS_SPEND_V3");
    h.update(pub_seed);
    h.update(sig_rand);
    h.update(cert_id);
    h.update(&[lane.to_u8()]);
    h.update(&shard_id.to_be_bytes());
    h.update(&epoch.to_be_bytes());
    h.update(&amount.to_be_bytes());
    h.update(&seq.to_be_bytes());
    h.update(&tx_len.to_le_bytes());
    h.update(tx_digest);
    let d = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    out
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn hot_sess_spend_msg16(
    pub_seed: &[u8; 32],
    sig_rand: &[u8; 16],
    cert_id: &[u8; 32],
    lane: SessionLane,
    shard_id: u16,
    epoch: u64,
    amount: u64,
    seq: u64,
    tx_bytes: &[u8],
) -> [u8; 16] {
    let tx_digest = sha3_256_domain(b"VRNM_HOTSESS_TX_V1", tx_bytes);
    hot_sess_spend_msg16_from_digest(
        pub_seed,
        sig_rand,
        cert_id,
        lane,
        shard_id,
        epoch,
        amount,
        seq,
        tx_bytes.len() as u64,
        &tx_digest,
    )
}

/// C-01 / H-03: Encode offending tx payload for `DelegationCapBreachProof` so every breach proof
/// fits strictly within `MAX_COMPACT_FRAUD_PROOF_BYTES` while cryptographically preserving
/// `tx_bytes.len()`. Canonical 20 B `CompactFastTx` and 138 B `UnsignedTx` are kept verbatim;
/// any other length is compressed to a 44 B `DX40 || tx_len_u64_le || tx_digest` witness.
fn encode_breach_tx_witness(tx_bytes: &[u8]) -> Vec<u8> {
    if tx_bytes.len() == COMPACT_FAST_TX_BYTES || tx_bytes.len() == UNSIGNED_TX_SIGNING_BYTES {
        tx_bytes.to_vec()
    } else {
        let tx_digest = sha3_256_domain(b"VRNM_HOTSESS_TX_V1", tx_bytes);
        let mut out = Vec::with_capacity(NON_CANONICAL_TX_WITNESS_LEN);
        out.extend_from_slice(NON_CANONICAL_TX_WITNESS_MAGIC);
        out.extend_from_slice(&(tx_bytes.len() as u64).to_le_bytes());
        out.extend_from_slice(&tx_digest);
        out
    }
}

/// C-01 / H-03: Extract `(orig_tx_len, tx_digest)` from `offending_tx_bytes`, rejecting any
/// payload length outside `{20, 44 (DX40 witness), 138}` and rejecting any `DX40` witness whose
/// bound `orig_tx_len` is `0` or a canonical length (`20`, `138`) so canonical payloads MUST be
/// supplied verbatim and honest spends can never be forged into `TxAmountMismatch` breaches.
fn extract_breach_tx_digest(offending_tx_bytes: &[u8]) -> Result<(u64, [u8; 32]), SessionError> {
    if offending_tx_bytes.len() == NON_CANONICAL_TX_WITNESS_LEN
        && &offending_tx_bytes[0..4] == NON_CANONICAL_TX_WITNESS_MAGIC
    {
        let mut len_bytes = [0u8; 8];
        len_bytes.copy_from_slice(&offending_tx_bytes[4..12]);
        let orig_tx_len = u64::from_le_bytes(len_bytes);
        if orig_tx_len == 0
            || orig_tx_len == COMPACT_FAST_TX_BYTES as u64
            || orig_tx_len == UNSIGNED_TX_SIGNING_BYTES as u64
        {
            return Err(SessionError::InvalidParameters(
                "DX40 witness cannot encode zero or canonical tx length",
            ));
        }
        let mut d = [0u8; 32];
        d.copy_from_slice(&offending_tx_bytes[12..44]);
        Ok((orig_tx_len, d))
    } else if offending_tx_bytes.len() == COMPACT_FAST_TX_BYTES
        || offending_tx_bytes.len() == UNSIGNED_TX_SIGNING_BYTES
    {
        Ok((
            offending_tx_bytes.len() as u64,
            sha3_256_domain(b"VRNM_HOTSESS_TX_V1", offending_tx_bytes),
        ))
    } else {
        Err(SessionError::InvalidParameters(
            "offending_tx_bytes must be 20B CompactFastTx, 138B UnsignedTx, or 44B DX40 witness",
        ))
    }
}

/// RAII volatile-zeroizing 32-byte key wrapper so early `?`/`Err` returns never leak WAL MAC keys (H-01).
struct ZeroizeKey32([u8; 32]);

impl Drop for ZeroizeKey32 {
    fn drop(&mut self) {
        zeroize_slice(&mut self.0);
    }
}

#[cfg(unix)]
fn sync_parent_dir_session(path: &Path) -> std::io::Result<()> {
    use std::os::unix::fs::OpenOptionsExt;
    let target = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let mut opts = OpenOptions::new();
    opts.read(true);
    if UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(UNIX_O_NOFOLLOW);
    }
    let dir = opts.open(target)?;
    dir.sync_all()?;
    Ok(())
}

fn hot_sess_seed_keystream(enc_key: &[u8; 32], salt: &[u8; 32]) -> [u8; 32] {
    let mut input = Vec::with_capacity(24 + 32 + 32);
    input.extend_from_slice(b"VRNM_HOTSESS_SEED_KS_V2");
    input.extend_from_slice(enc_key);
    input.extend_from_slice(salt);
    let mut ks = [0u8; 32];
    shake256(&input, &mut ks);
    zeroize_slice(&mut input);
    ks
}

const HOT_SESS_HWM_MAGIC: &[u8; 8] = b"VRNMHSH1";
const HOT_SESS_HWM_LEN: usize = 8 + 2 + 8 + 32; // magic(8) + next_leaf(2) + next_seq(8) + mac(32) = 50 B

fn hot_sess_hwm_path(wal_path: &Path) -> std::path::PathBuf {
    let mut os = wal_path.as_os_str().to_os_string();
    os.push(".hwm");
    std::path::PathBuf::from(os)
}

fn hot_sess_hwm_mac(mac_key: &[u8; 32], next_leaf: u16, next_seq: u64) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_HOTSESS_HWM_V1");
    h.update(mac_key);
    h.update(&next_leaf.to_le_bytes());
    h.update(&next_seq.to_be_bytes());
    h.finalize()
}

fn persist_hot_sess_hwm(
    hwm_path: &Path,
    next_leaf: u16,
    next_seq: u64,
    mac_key: &[u8; 32],
) -> Result<(), SessionError> {
    let mut buf = [0u8; HOT_SESS_HWM_LEN];
    buf[0..8].copy_from_slice(HOT_SESS_HWM_MAGIC);
    buf[8..10].copy_from_slice(&next_leaf.to_le_bytes());
    buf[10..18].copy_from_slice(&next_seq.to_be_bytes());
    let mac = hot_sess_hwm_mac(mac_key, next_leaf, next_seq);
    buf[18..50].copy_from_slice(&mac);

    let mut rand_suffix = [0u8; 8];
    fill_os_random(&mut rand_suffix);
    let mut tmp_os = hwm_path.as_os_str().to_os_string();
    tmp_os.push(format!(".tmp.{:016x}", u64::from_le_bytes(rand_suffix)));
    let tmp_path = std::path::PathBuf::from(tmp_os);

    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let write_res = opts
        .open(&tmp_path)
        .and_then(|mut f| {
            f.write_all(&buf)?;
            f.sync_all()
        })
        .and_then(|_| fs::rename(&tmp_path, hwm_path));
    zeroize_slice(&mut buf);
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(SessionError::Ots(format!("hot WAL HWM persist failed: {e}")));
    }
    #[cfg(unix)]
    sync_parent_dir_session(hwm_path)
        .map_err(|e| SessionError::Ots(format!("hot WAL HWM parent dir fsync failed: {e}")))?;
    Ok(())
}

/// LOW-5: Atomically create the initial companion HWM anchor using `create_new(true)` +
/// `O_NOFOLLOW` + `0o600` strictly under the already-acquired exclusive WAL lock so a pre-existing
/// or racing HWM file can NEVER be overwritten!
fn create_initial_hot_sess_hwm(
    hwm_path: &Path,
    next_leaf: u16,
    next_seq: u64,
    mac_key: &[u8; 32],
) -> Result<(), SessionError> {
    let mut buf = [0u8; HOT_SESS_HWM_LEN];
    buf[0..8].copy_from_slice(HOT_SESS_HWM_MAGIC);
    buf[8..10].copy_from_slice(&next_leaf.to_le_bytes());
    buf[10..18].copy_from_slice(&next_seq.to_be_bytes());
    let mac = hot_sess_hwm_mac(mac_key, next_leaf, next_seq);
    buf[18..50].copy_from_slice(&mac);

    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let write_res = opts.open(hwm_path).and_then(|mut f| {
        f.write_all(&buf)?;
        f.sync_all()
    });
    zeroize_slice(&mut buf);
    write_res.map_err(|e| {
        SessionError::Ots(format!(
            "LOW-5: create initial hot WAL HWM anchor {} failed (refusing overwrite): {e}",
            hwm_path.display()
        ))
    })?;
    #[cfg(unix)]
    sync_parent_dir_session(hwm_path)
        .map_err(|e| SessionError::Ots(format!("hot WAL HWM parent dir fsync failed: {e}")))?;
    Ok(())
}

fn read_and_verify_hot_sess_hwm(
    hwm_path: &Path,
    mac_key: &[u8; 32],
) -> Result<(u16, u64), SessionError> {
    // L-20: Open HWM directly with O_NOFOLLOW + regular-file fstat + exact size check.
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let mut f = match opts.open(hwm_path) {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(SessionError::InvalidEncoding(
                "missing companion hot session HWM anchor (refusing WAL rollback risk)".into(),
            ));
        }
        Err(e) => {
            return Err(SessionError::Ots(format!(
                "read hot session HWM failed: {e}"
            )));
        }
    };
    let meta = f
        .metadata()
        .map_err(|e| SessionError::Ots(format!("stat hot session HWM failed: {e}")))?;
    if !meta.file_type().is_file() {
        return Err(SessionError::InvalidEncoding(
            "L-20: hot session HWM path is not a regular file".into(),
        ));
    }
    if meta.len() != HOT_SESS_HWM_LEN as u64 {
        return Err(SessionError::InvalidEncoding(
            "corrupted hot session HWM anchor header or length".into(),
        ));
    }
    let mut raw = [0u8; HOT_SESS_HWM_LEN];
    f.read_exact(&mut raw)
        .map_err(|e| SessionError::Ots(format!("read hot session HWM failed: {e}")))?;
    if &raw[0..8] != HOT_SESS_HWM_MAGIC {
        return Err(SessionError::InvalidEncoding(
            "corrupted hot session HWM anchor header or length".into(),
        ));
    }
    let next_leaf = u16::from_le_bytes(raw[8..10].try_into().unwrap());
    let next_seq = u64::from_be_bytes(raw[10..18].try_into().unwrap());
    let mut stored_mac = [0u8; 32];
    stored_mac.copy_from_slice(&raw[18..50]);
    let expected = hot_sess_hwm_mac(mac_key, next_leaf, next_seq);
    if !ct_eq_32(&stored_mac, &expected) {
        return Err(SessionError::InvalidEncoding(
            "hot session HWM anchor MAC verification failed".into(),
        ));
    }
    Ok((next_leaf, next_seq))
}

fn hot_sess_wal_mac_key(seed: &[u8; 32], pub_seed: &[u8; 32]) -> [u8; 32] {
    let mut pre = [0u8; 64];
    pre[0..32].copy_from_slice(seed);
    pre[32..64].copy_from_slice(pub_seed);
    let key = sha3_256_domain(b"VRNM_HOTSESS_WAL_MACKEY_V1", &pre);
    zeroize_slice(&mut pre);
    key
}

fn hot_sess_wal_header_mac(mac_key: &[u8; 32], header_prefix: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_HOTSESS_WAL_HDR_V1");
    h.update(mac_key);
    h.update(header_prefix);
    h.finalize()
}

fn hot_sess_wal_rec_mac(mac_key: &[u8; 32], seq: u64, leaf: u16, sig_rand: &[u8; 16]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_HOTSESS_WAL_REC_V1");
    h.update(mac_key);
    h.update(&seq.to_be_bytes());
    h.update(&leaf.to_le_bytes());
    h.update(sig_rand);
    h.finalize()
}

struct HotSessionWal {
    file: File,
    hwm_path: std::path::PathBuf,
    mac_key: [u8; 32],
    next_seq: u64,
    _inproc_lock: HotWalInProcGuard,
}

impl Drop for HotSessionWal {
    fn drop(&mut self) {
        zeroize_slice(&mut self.mac_key);
    }
}

/// Randomized 128-bit WOTS+ Merkle signature emitted by the delegated hot session key committed in
/// `SessionDelegationHeader.session_key_root`, binding `(pub_seed, sig_rand, cert_id, lane,
/// shard_id, epoch, amount, seq, offending_tx_bytes)` (closing H-03 & H-20).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HotSessionSpendSig {
    pub leaf_index: u16,
    pub pub_seed: [u8; 32],
    pub sig_rand: [u8; 16],
    pub wots_sig: [[u8; 16]; HOT_SESS_WOTS_LEN],
    pub merkle_path: [[u8; 16]; HOT_SESS_OTS_HEIGHT],
}

impl fmt::Debug for HotSessionSpendSig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HotSessionSpendSig")
            .field("leaf_index", &self.leaf_index)
            .finish()
    }
}

impl HotSessionSpendSig {
    /// Verify this hot-session spend signature strictly against `expected_session_key_root` using
    /// a precomputed `(tx_len, VRNM_HOTSESS_TX_V1 digest)` pair (supports compact 44 B `DX40`
    /// fraud witnesses with length binding, C-01).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_with_tx_digest(
        &self,
        expected_session_key_root: &[u8; 32],
        cert_id: &[u8; 32],
        lane: SessionLane,
        shard_id: u16,
        epoch: u64,
        amount: u64,
        seq: u64,
        tx_len: u64,
        tx_digest: &[u8; 32],
    ) -> bool {
        if (self.leaf_index as usize) >= HOT_SESS_OTS_LEAVES || tx_len == 0 {
            return false;
        }
        let msg16 = hot_sess_spend_msg16_from_digest(
            &self.pub_seed,
            &self.sig_rand,
            cert_id,
            lane,
            shard_id,
            epoch,
            amount,
            seq,
            tx_len,
            tx_digest,
        );
        let nibbles = hot_sess_nibbles(&msg16);
        let mut endpoints = [[0u8; 16]; HOT_SESS_WOTS_LEN];
        for c in 0..HOT_SESS_WOTS_LEN {
            let mut cur = self.wots_sig[c];
            let start = nibbles[c];
            for step in start..15 {
                cur = hot_sess_chain_step(&self.pub_seed, self.leaf_index, c as u8, step, &cur);
            }
            endpoints[c] = cur;
        }
        let mut node = hot_sess_leaf_pk(&self.pub_seed, self.leaf_index, &endpoints);
        let mut idx = self.leaf_index as usize;
        for (level, sib) in self.merkle_path.iter().enumerate() {
            let parent_idx = (idx >> 1) as u16;
            node = if (idx & 1) == 0 {
                hot_sess_merkle_parent(&self.pub_seed, level as u8, parent_idx, &node, sib)
            } else {
                hot_sess_merkle_parent(&self.pub_seed, level as u8, parent_idx, sib, &node)
            };
            idx >>= 1;
        }
        let derived_root = hot_sess_root_commitment(&self.pub_seed, &node);
        ct_eq_32(&derived_root, expected_session_key_root)
    }

    /// Verify this hot-session spend signature strictly against `expected_session_key_root`.
    #[allow(clippy::too_many_arguments)]
    pub fn verify(
        &self,
        expected_session_key_root: &[u8; 32],
        cert_id: &[u8; 32],
        lane: SessionLane,
        shard_id: u16,
        epoch: u64,
        amount: u64,
        seq: u64,
        tx_bytes: &[u8],
    ) -> bool {
        if tx_bytes.is_empty() {
            return false;
        }
        let tx_digest = sha3_256_domain(b"VRNM_HOTSESS_TX_V1", tx_bytes);
        self.verify_with_tx_digest(
            expected_session_key_root,
            cert_id,
            lane,
            shard_id,
            epoch,
            amount,
            seq,
            tx_bytes.len() as u64,
            &tx_digest,
        )
    }

    fn encode_into(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.leaf_index.to_le_bytes());
        out.extend_from_slice(&self.pub_seed);
        out.extend_from_slice(&self.sig_rand);
        for s in &self.wots_sig {
            out.extend_from_slice(s);
        }
        for p in &self.merkle_path {
            out.extend_from_slice(p);
        }
    }

    fn decode_from(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != HOT_SESS_SIG_BYTES {
            return None;
        }
        let mut off = 0usize;
        let leaf_index = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?);
        off += 2;
        let mut pub_seed = [0u8; 32];
        pub_seed.copy_from_slice(&bytes[off..off + 32]);
        off += 32;
        let mut sig_rand = [0u8; 16];
        sig_rand.copy_from_slice(&bytes[off..off + 16]);
        off += 16;
        let mut wots_sig = [[0u8; 16]; HOT_SESS_WOTS_LEN];
        for slot in &mut wots_sig {
            slot.copy_from_slice(&bytes[off..off + 16]);
            off += 16;
        }
        let mut merkle_path = [[0u8; 16]; HOT_SESS_OTS_HEIGHT];
        for slot in &mut merkle_path {
            slot.copy_from_slice(&bytes[off..off + 16]);
            off += 16;
        }
        Some(Self {
            leaf_index,
            pub_seed,
            sig_rand,
            wots_sig,
            merkle_path,
        })
    }
}

/// Delegated hot-session WOTS+ Merkle signer committed into `SessionDelegationHeader.session_key_root`
/// with randomized `pub_seed`/`sig_rand` and crash-safe burn-before-sign WAL support (H-20).
pub struct HotSessionOtsTree {
    seed: [u8; 32],
    pub_seed: [u8; 32],
    layers: Vec<Vec<[u8; 16]>>,
    next_leaf: u16,
    wal: Option<HotSessionWal>,
}

impl HotSessionOtsTree {
    /// Generate a fresh in-memory hot-session WOTS+ Merkle signer using OS entropy.
    ///
    /// Restricted to test/bench-sim builds (`HIGH-15`): production mainnet callers MUST use
    /// [`Self::create_persistent_encrypted`] or [`Self::open_persistent_encrypted`] so every
    /// signed leaf is durably WAL-burned and HWM-anchored before signing.
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn generate() -> Self {
        let mut seed = ZeroizeKey32([0u8; 32]);
        fill_os_random(&mut seed.0);
        let mut pub_seed = [0u8; 32];
        fill_os_random(&mut pub_seed);
        Self::from_seed_and_pub_seed(&seed.0, pub_seed)
    }

    /// Create a crash-safe WAL-backed hot-session WOTS+ Merkle signer (`0600` file, exclusive
    /// `flock` advisory lock, `0700` newly created dir + parent `fsync`, companion MAC HWM
    /// anchor, and burn-before-sign `fsync`, H-01 / HIGH-15).
    pub fn create_persistent(wal_path: impl AsRef<Path>) -> Result<Self, SessionError> {
        Self::create_persistent_encrypted(wal_path, None)
    }

    /// Create a crash-safe WAL-backed hot-session WOTS+ Merkle signer with optional Balloon-KDF +
    /// `SHAKE256` seed encryption, exclusive `File::try_lock()` advisory lock, companion
    /// MAC-authenticated monotonic HWM anchor (`<wal_path>.hwm`), and parent-directory `fsync`
    /// (closing H-01, HIGH-15, and LOW-05).
    pub fn create_persistent_encrypted(
        wal_path: impl AsRef<Path>,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, SessionError> {
        #[cfg(feature = "mainnet")]
        if passphrase.is_none() {
            return Err(SessionError::InvalidEncoding(
                "H-06: mainnet builds require a non-empty passphrase for HotSessionOtsTree; plaintext hot WALs are forbidden on mainnet"
                    .into(),
            ));
        }
        if let Some(pw) = passphrase
            && pw.is_empty()
        {
            return Err(SessionError::InvalidEncoding(
                "L-20: hot session WAL passphrase must not be empty".into(),
            ));
        }
        let wal_path = wal_path.as_ref();
        let hwm_path = hot_sess_hwm_path(wal_path);
        if fs::symlink_metadata(&hwm_path).is_ok() {
            return Err(SessionError::Ots(format!(
                "hot WAL HWM anchor {} already exists (refusing to overwrite and risk leaf reuse)",
                hwm_path.display()
            )));
        }
        if let Some(parent) = wal_path.parent()
            && !parent.as_os_str().is_empty()
        {
            // LOW-5: Reject symlink parent directories before creating or opening WAL files!
            if let Ok(pmeta) = fs::symlink_metadata(parent)
                && pmeta.file_type().is_symlink()
            {
                return Err(SessionError::Ots(format!(
                    "LOW-5: hot WAL parent directory {} must not be a symlink",
                    parent.display()
                )));
            }
            // L-20 / LOW-05: Create new directories atomically with 0o700 (no 0755 -> 0700 race;
            // DirBuilder::recursive does not alter permissions of pre-existing parent dirs like /tmp).
            let mut db = fs::DirBuilder::new();
            db.recursive(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                db.mode(0o700);
            }
            db.create(parent)
                .map_err(|e| SessionError::Ots(format!("hot WAL mkdir failed: {e}")))?;
        }
        let mut seed = ZeroizeKey32([0u8; 32]);
        let mut pub_seed = [0u8; 32];
        let mut salt = [0u8; 32];
        fill_os_random(&mut seed.0);
        fill_os_random(&mut pub_seed);
        fill_os_random(&mut salt);
        let mac_key = ZeroizeKey32(hot_sess_wal_mac_key(&seed.0, &pub_seed));

        let (flags, kdf_rounds, stored_seed, hdr_mac_key) = if let Some(pw) = passphrase {
            let rounds = DEFAULT_KDF_ROUNDS;
            let (enc_k, m_k) = derive_keystore_keys(Some(pw), &salt, rounds);
            let enc_k = ZeroizeKey32(enc_k);
            let m_k = ZeroizeKey32(m_k);
            let ks = ZeroizeKey32(hot_sess_seed_keystream(&enc_k.0, &salt));
            let mut enc_seed = ZeroizeKey32([0u8; 32]);
            for i in 0..32 {
                enc_seed.0[i] = seed.0[i] ^ ks.0[i];
            }
            (HOT_SESS_WAL_FLAG_ENCRYPTED, rounds, enc_seed, m_k)
        } else {
            (0u32, 0u32, ZeroizeKey32(seed.0), ZeroizeKey32(mac_key.0))
        };

        let mut hdr = Vec::with_capacity(HOT_SESS_WAL_V2_HEADER_LEN);
        hdr.extend_from_slice(HOT_SESS_WAL_MAGIC_V2);
        hdr.extend_from_slice(&flags.to_be_bytes());
        hdr.extend_from_slice(&kdf_rounds.to_be_bytes());
        hdr.extend_from_slice(&salt);
        hdr.extend_from_slice(&stored_seed.0);
        hdr.extend_from_slice(&pub_seed);
        let hdr_mac = hot_sess_wal_header_mac(&hdr_mac_key.0, &hdr);
        hdr.extend_from_slice(&hdr_mac);

        let mut opts = OpenOptions::new();
        opts.read(true).write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
            if UNIX_O_NOFOLLOW != 0 {
                opts.custom_flags(UNIX_O_NOFOLLOW);
            }
        }
        let mut file = opts
            .open(wal_path)
            .map_err(|e| SessionError::Ots(format!("create hot WAL failed: {e}")))?;
        let meta = file
            .metadata()
            .map_err(|e| SessionError::Ots(format!("stat hot WAL failed: {e}")))?;
        if !meta.file_type().is_file() {
            zeroize_slice(&mut hdr);
            return Err(SessionError::Ots("L-20: hot WAL path is not a regular file".into()));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            file.set_permissions(fs::Permissions::from_mode(0o600))
                .map_err(|e| SessionError::Ots(format!("hot WAL chmod failed: {e}")))?;
        }
        let inproc_lock = HotWalInProcGuard::acquire(wal_path).inspect_err(|_| {
            zeroize_slice(&mut hdr);
        })?;
        file.try_lock().map_err(|e| {
            zeroize_slice(&mut hdr);
            SessionError::Ots(format!("hot WAL exclusive lock contention: {e}"))
        })?;
        let write_res = file.write_all(&hdr).and_then(|_| file.sync_all());
        zeroize_slice(&mut hdr);
        write_res.map_err(|e| SessionError::Ots(format!("write hot WAL header failed: {e}")))?;
        #[cfg(unix)]
        sync_parent_dir_session(wal_path)
            .map_err(|e| SessionError::Ots(format!("hot WAL parent dir fsync failed: {e}")))?;

        // HIGH-15 / LOW-5: Create companion MAC-authenticated HWM anchor with `create_new(true)`
        // + `O_NOFOLLOW` strictly under the already-held exclusive WAL lock!
        if let Err(e) = create_initial_hot_sess_hwm(&hwm_path, 0, 0, &mac_key.0) {
            let _ = fs::remove_file(wal_path);
            return Err(e);
        }

        let mut tree = Self::from_seed_and_pub_seed(&seed.0, pub_seed);
        tree.wal = Some(HotSessionWal {
            file,
            hwm_path,
            mac_key: mac_key.0,
            next_seq: 0,
            _inproc_lock: inproc_lock,
        });
        Ok(tree)
    }

    /// Reopen a crash-safe WAL-backed hot-session WOTS+ Merkle signer, acquiring an exclusive
    /// advisory lock, verifying all header/record MACs and companion HWM anchor, recovering torn
    /// trailing EOF writes, and restoring the monotonic `next_leaf` high-water mark (H-01 / HIGH-15).
    pub fn open_persistent(wal_path: impl AsRef<Path>) -> Result<Self, SessionError> {
        Self::open_persistent_encrypted(wal_path, None)
    }

    /// Reopen a crash-safe (optionally passphrase-encrypted) WAL-backed hot-session WOTS+ Merkle
    /// signer with exclusive `File::try_lock()`, companion HWM rollback detection, and torn
    /// trailing EOF recovery (H-01 / HIGH-15).
    pub fn open_persistent_encrypted(
        wal_path: impl AsRef<Path>,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, SessionError> {
        #[cfg(feature = "mainnet")]
        if passphrase.is_none() {
            return Err(SessionError::InvalidEncoding(
                "H-06: mainnet builds require a non-empty passphrase for HotSessionOtsTree; plaintext hot WALs are forbidden on mainnet"
                    .into(),
            ));
        }
        if let Some(pw) = passphrase
            && pw.is_empty()
        {
            return Err(SessionError::InvalidEncoding(
                "L-20: hot session WAL passphrase must not be empty".into(),
            ));
        }
        let wal_path = wal_path.as_ref();
        let hwm_path = hot_sess_hwm_path(wal_path);
        let mut opts = OpenOptions::new();
        opts.read(true).write(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            if UNIX_O_NOFOLLOW != 0 {
                opts.custom_flags(UNIX_O_NOFOLLOW);
            }
        }
        let mut file = opts
            .open(wal_path)
            .map_err(|e| SessionError::Ots(format!("open hot WAL failed: {e}")))?;
        let meta = file
            .metadata()
            .map_err(|e| SessionError::Ots(format!("stat hot WAL failed: {e}")))?;
        if !meta.file_type().is_file() {
            return Err(SessionError::Ots(
                "L-20: hot WAL path is not a regular file".into(),
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if (meta.permissions().mode() & 0o077) != 0 {
                return Err(SessionError::Ots(format!(
                    "L-20: hot WAL {} has overly permissive mode {:04o} (expected 0600)",
                    wal_path.display(),
                    meta.permissions().mode() & 0o777
                )));
            }
        }
        let inproc_lock = HotWalInProcGuard::acquire(wal_path)?;
        // H-01: Exclusive kernel advisory lock prevents concurrent hot-signer leaf reuse!
        file.try_lock().map_err(|e| {
            SessionError::Ots(format!(
                "hot WAL {} is already locked by another process: {e}",
                wal_path.display()
            ))
        })?;
        if meta.len() > MAX_HOT_SESSION_WAL_BYTES {
            return Err(SessionError::InvalidEncoding(format!(
                "L-20: hot WAL exceeds MAX_HOT_SESSION_WAL_BYTES ({MAX_HOT_SESSION_WAL_BYTES})"
            )));
        }
        let mut raw = Vec::new();
        std::io::Read::by_ref(&mut file)
            .take(MAX_HOT_SESSION_WAL_BYTES + 1)
            .read_to_end(&mut raw)
            .map_err(|e| SessionError::Ots(format!("read hot WAL failed: {e}")))?;
        if (raw.len() as u64) > MAX_HOT_SESSION_WAL_BYTES {
            zeroize_slice(&mut raw);
            return Err(SessionError::InvalidEncoding(format!(
                "L-20: hot WAL exceeds MAX_HOT_SESSION_WAL_BYTES ({MAX_HOT_SESSION_WAL_BYTES})"
            )));
        }
        if raw.len() < 8 {
            zeroize_slice(&mut raw);
            return Err(SessionError::InvalidEncoding("truncated hot session WAL header".into()));
        }

        let mut seed = ZeroizeKey32([0u8; 32]);
        let mut pub_seed = [0u8; 32];
        let (header_len, mac_key) = if &raw[0..8] == HOT_SESS_WAL_MAGIC_V2 {
            if raw.len() < HOT_SESS_WAL_V2_HEADER_LEN {
                zeroize_slice(&mut raw);
                return Err(SessionError::InvalidEncoding(
                    "truncated v2 hot session WAL header".into(),
                ));
            }
            let flags = u32::from_be_bytes(raw[8..12].try_into().unwrap());
            let kdf_rounds = u32::from_be_bytes(raw[12..16].try_into().unwrap());
            let mut salt = [0u8; 32];
            salt.copy_from_slice(&raw[16..48]);
            let mut stored_seed = ZeroizeKey32([0u8; 32]);
            stored_seed.0.copy_from_slice(&raw[48..80]);
            pub_seed.copy_from_slice(&raw[80..112]);
            let mut stored_hdr_mac = [0u8; 32];
            stored_hdr_mac.copy_from_slice(&raw[112..144]);

            let encrypted = (flags & HOT_SESS_WAL_FLAG_ENCRYPTED) != 0;
            if encrypted {
                let Some(pw) = passphrase else {
                    zeroize_slice(&mut raw);
                    return Err(SessionError::InvalidEncoding(
                        "passphrase required for encrypted hot session WAL".into(),
                    ));
                };
                if !(MIN_KDF_ROUNDS..=MAX_KDF_ROUNDS).contains(&kdf_rounds) {
                    zeroize_slice(&mut raw);
                    return Err(SessionError::InvalidEncoding(format!(
                        "hot session WAL kdf_rounds {kdf_rounds} outside [{MIN_KDF_ROUNDS}, {MAX_KDF_ROUNDS}]"
                    )));
                }
                let (enc_k, m_k) = derive_keystore_keys(Some(pw), &salt, kdf_rounds);
                let enc_k = ZeroizeKey32(enc_k);
                let m_k = ZeroizeKey32(m_k);
                let expected_hdr_mac = hot_sess_wal_header_mac(&m_k.0, &raw[0..112]);
                if !ct_eq_32(&stored_hdr_mac, &expected_hdr_mac) {
                    zeroize_slice(&mut raw);
                    return Err(SessionError::InvalidEncoding(
                        "corrupted hot session WAL header MAC or wrong passphrase".into(),
                    ));
                }
                let ks = ZeroizeKey32(hot_sess_seed_keystream(&enc_k.0, &salt));
                for i in 0..32 {
                    seed.0[i] = stored_seed.0[i] ^ ks.0[i];
                }
                let mk = ZeroizeKey32(hot_sess_wal_mac_key(&seed.0, &pub_seed));
                (HOT_SESS_WAL_V2_HEADER_LEN, mk)
            } else {
                if cfg!(feature = "mainnet") {
                    zeroize_slice(&mut raw);
                    return Err(SessionError::InvalidEncoding(
                        "H-06: mainnet builds forbid unencrypted v2 hot session WAL files".into(),
                    ));
                }
                if passphrase.is_some() {
                    zeroize_slice(&mut raw);
                    return Err(SessionError::InvalidEncoding(
                        "unexpected passphrase for unencrypted hot session WAL".into(),
                    ));
                }
                seed.0.copy_from_slice(&stored_seed.0);
                let mk = ZeroizeKey32(hot_sess_wal_mac_key(&seed.0, &pub_seed));
                let expected_hdr_mac = hot_sess_wal_header_mac(&mk.0, &raw[0..112]);
                if !ct_eq_32(&stored_hdr_mac, &expected_hdr_mac) {
                    zeroize_slice(&mut raw);
                    return Err(SessionError::InvalidEncoding(
                        "corrupted hot session WAL header MAC".into(),
                    ));
                }
                (HOT_SESS_WAL_V2_HEADER_LEN, mk)
            }
        } else if &raw[0..8] == HOT_SESS_WAL_MAGIC {
            if cfg!(feature = "mainnet") {
                zeroize_slice(&mut raw);
                return Err(SessionError::InvalidEncoding(
                    "H-06: mainnet builds forbid unencrypted v1 hot session WAL files".into(),
                ));
            }
            if passphrase.is_some() {
                zeroize_slice(&mut raw);
                return Err(SessionError::InvalidEncoding(
                    "passphrase supplied for unencrypted v1 hot session WAL".into(),
                ));
            }
            if raw.len() < HOT_SESS_WAL_HEADER_LEN {
                zeroize_slice(&mut raw);
                return Err(SessionError::InvalidEncoding(
                    "truncated hot session WAL header".into(),
                ));
            }
            seed.0.copy_from_slice(&raw[8..40]);
            pub_seed.copy_from_slice(&raw[40..72]);
            let mut stored_hdr_mac = [0u8; 32];
            stored_hdr_mac.copy_from_slice(&raw[72..104]);
            let mk = ZeroizeKey32(hot_sess_wal_mac_key(&seed.0, &pub_seed));
            let expected_hdr_mac = hot_sess_wal_header_mac(&mk.0, &raw[0..72]);
            if !ct_eq_32(&stored_hdr_mac, &expected_hdr_mac) {
                zeroize_slice(&mut raw);
                return Err(SessionError::InvalidEncoding(
                    "corrupted hot session WAL header MAC".into(),
                ));
            }
            (HOT_SESS_WAL_HEADER_LEN, mk)
        } else {
            zeroize_slice(&mut raw);
            return Err(SessionError::InvalidEncoding(
                "invalid hot session WAL magic".into(),
            ));
        };

        // HIGH-15: Verify companion MAC-authenticated monotonic HWM anchor BEFORE accepting WAL!
        let (hwm_next_leaf, hwm_next_seq) = read_and_verify_hot_sess_hwm(&hwm_path, &mac_key.0)
            .inspect_err(|_| zeroize_slice(&mut raw))?;

        let rec_bytes = &raw[header_len..];
        let full_count = rec_bytes.len() / HOT_SESS_WAL_REC_LEN;
        let trailing_bytes = rec_bytes.len() % HOT_SESS_WAL_REC_LEN;
        let mut next_leaf = 0u16;
        let mut expected_seq = 0u64;
        for chunk in rec_bytes[..full_count * HOT_SESS_WAL_REC_LEN].chunks_exact(HOT_SESS_WAL_REC_LEN)
        {
            let seq = u64::from_be_bytes(chunk[0..8].try_into().unwrap());
            let leaf = u16::from_le_bytes(chunk[8..10].try_into().unwrap());
            let sig_rand: [u8; 16] = chunk[10..26].try_into().unwrap();
            let stored_mac: [u8; 32] = chunk[26..58].try_into().unwrap();
            let expected_mac = hot_sess_wal_rec_mac(&mac_key.0, seq, leaf, &sig_rand);
            if seq != expected_seq || !ct_eq_32(&stored_mac, &expected_mac) {
                zeroize_slice(&mut raw);
                return Err(SessionError::InvalidEncoding(
                    "corrupted or out-of-order hot session WAL record".into(),
                ));
            }
            next_leaf = next_leaf.max(leaf.saturating_add(1));
            expected_seq += 1;
        }
        zeroize_slice(&mut raw);

        // HIGH-15: Fail closed if WAL was truncated or rolled back behind the authenticated HWM!
        if next_leaf < hwm_next_leaf || expected_seq < hwm_next_seq {
            return Err(SessionError::InvalidEncoding(format!(
                "hot session WAL truncation/rollback detected: WAL (next_leaf={next_leaf}, seq={expected_seq}) lags HWM anchor (next_leaf={hwm_next_leaf}, seq={hwm_next_seq})"
            )));
        }

        // H-01: Recover cleanly from incomplete torn trailing EOF writes after authenticating ALL
        // full records: zero-overwrite partial trailing bytes, truncate to valid boundary, and fsync.
        if trailing_bytes > 0 {
            let valid_len = (header_len + full_count * HOT_SESS_WAL_REC_LEN) as u64;
            let zeros = vec![0u8; trailing_bytes];
            file.seek(SeekFrom::Start(valid_len))
                .and_then(|_| file.write_all(&zeros))
                .and_then(|_| file.set_len(valid_len))
                .and_then(|_| file.sync_all())
                .map_err(|e| SessionError::Ots(format!("hot WAL torn-tail recovery failed: {e}")))?;
        }

        // Forward-heal HWM anchor if crash happened strictly between WAL sync_all and HWM rename.
        if next_leaf > hwm_next_leaf || expected_seq > hwm_next_seq {
            persist_hot_sess_hwm(&hwm_path, next_leaf, expected_seq, &mac_key.0)?;
        }

        let mut tree = Self::from_seed_and_pub_seed(&seed.0, pub_seed);
        tree.next_leaf = next_leaf;
        tree.wal = Some(HotSessionWal {
            file,
            hwm_path,
            mac_key: mac_key.0,
            next_seq: expected_seq,
            _inproc_lock: inproc_lock,
        });
        Ok(tree)
    }

    /// Deterministically derive a hot-session WOTS+ Merkle signer from a 32-byte seed.
    ///
    /// Restricted to test/bench-sim builds (`HIGH-15`): production mainnet callers MUST use
    /// [`Self::create_persistent_encrypted`] or [`Self::open_persistent_encrypted`].
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn from_seed(seed: [u8; 32]) -> Self {
        let seed_guard = ZeroizeKey32(seed);
        let pub_seed = sha3_256_domain(b"VRNM_HOTSESS_PUBSEED_V2", &seed_guard.0);
        Self::from_seed_and_pub_seed(&seed_guard.0, pub_seed)
    }

    fn from_seed_and_pub_seed(seed: &[u8; 32], pub_seed: [u8; 32]) -> Self {
        let mut leaves = Vec::with_capacity(HOT_SESS_OTS_LEAVES);
        for leaf in 0..HOT_SESS_OTS_LEAVES {
            let mut endpoints = [[0u8; 16]; HOT_SESS_WOTS_LEN];
            for c in 0..HOT_SESS_WOTS_LEN {
                let mut cur = hot_sess_sk_elem(seed, &pub_seed, leaf as u16, c as u8);
                for step in 0..15u8 {
                    cur = hot_sess_chain_step(&pub_seed, leaf as u16, c as u8, step, &cur);
                }
                endpoints[c] = cur;
                zeroize_slice(&mut cur);
            }
            leaves.push(hot_sess_leaf_pk(&pub_seed, leaf as u16, &endpoints));
        }
        let mut layers = Vec::with_capacity(HOT_SESS_OTS_HEIGHT + 1);
        layers.push(leaves);
        for level in 0..HOT_SESS_OTS_HEIGHT {
            let prev = &layers[level];
            let mut next = Vec::with_capacity(prev.len() / 2);
            for (parent_idx, pair) in prev.chunks_exact(2).enumerate() {
                next.push(hot_sess_merkle_parent(
                    &pub_seed,
                    level as u8,
                    parent_idx as u16,
                    &pair[0],
                    &pair[1],
                ));
            }
            layers.push(next);
        }
        Self {
            seed: *seed,
            pub_seed,
            layers,
            next_leaf: 0,
            wal: None,
        }
    }

    /// Current monotonic next leaf index.
    #[inline]
    pub fn next_leaf(&self) -> u16 {
        self.next_leaf
    }

    /// 32-byte commitment stored in `SessionDelegationHeader.session_key_root`.
    #[inline]
    pub fn session_key_root(&self) -> [u8; 32] {
        hot_sess_root_commitment(&self.pub_seed, &self.layers[HOT_SESS_OTS_HEIGHT][0])
    }

    /// Sign a fast-path session spend request, WAL-burning and HWM-anchoring one single-use
    /// leaf before signing (H-20 / HIGH-15).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_spend(
        &mut self,
        cert_id: &[u8; 32],
        lane: SessionLane,
        shard_id: u16,
        epoch: u64,
        amount: u64,
        seq: u64,
        tx_bytes: &[u8],
    ) -> Result<HotSessionSpendSig, SessionError> {
        #[cfg(feature = "mainnet")]
        if self.wal.is_none() {
            return Err(SessionError::Ots(
                "mainnet HotSessionOtsTree requires durable WAL + HWM persistence".into(),
            ));
        }
        if tx_bytes.is_empty() {
            return Err(SessionError::InvalidParameters("tx_bytes cannot be empty"));
        }
        if (self.next_leaf as usize) >= HOT_SESS_OTS_LEAVES {
            return Err(SessionError::PadAlreadyBurned);
        }
        let leaf_index = self.next_leaf;
        let mut sig_rand = [0u8; 16];
        fill_os_random(&mut sig_rand);

        // H-20 / HIGH-15: Durability FIRST - fsync WAL burn record AND atomic HWM anchor BEFORE
        // computing any WOTS+ chain!
        if let Some(ref mut wal) = self.wal {
            let seq_wal = wal.next_seq;
            let rec_mac = hot_sess_wal_rec_mac(&wal.mac_key, seq_wal, leaf_index, &sig_rand);
            let mut rec = [0u8; HOT_SESS_WAL_REC_LEN];
            rec[0..8].copy_from_slice(&seq_wal.to_be_bytes());
            rec[8..10].copy_from_slice(&leaf_index.to_le_bytes());
            rec[10..26].copy_from_slice(&sig_rand);
            rec[26..58].copy_from_slice(&rec_mac);
            let prev_len = wal
                .file
                .metadata()
                .map_err(|e| SessionError::Ots(format!("hot WAL stat failed: {e}")))?
                .len();
            let write_res = (|| -> std::io::Result<()> {
                wal.file.seek(SeekFrom::End(0))?;
                wal.file.write_all(&rec)?;
                wal.file.sync_all()?;
                Ok(())
            })();
            zeroize_slice(&mut rec);
            if let Err(e) = write_res {
                let _ = wal.file.set_len(prev_len);
                let _ = wal.file.sync_all();
                return Err(SessionError::Ots(format!("hot WAL burn failed: {e}")));
            }
            let next_seq = seq_wal
                .checked_add(1)
                .ok_or_else(|| SessionError::Ots("hot WAL sequence overflow".into()))?;
            let next_leaf_hwm = leaf_index.saturating_add(1);
            // Advance live handle seq & leaf immediately after WAL fsync so an HWM error
            // never causes duplicate seq or leaf reuse on retry.
            wal.next_seq = next_seq;
            self.next_leaf = next_leaf_hwm;
            persist_hot_sess_hwm(&wal.hwm_path, next_leaf_hwm, next_seq, &wal.mac_key)?;
        } else {
            self.next_leaf += 1;
        }
        let msg16 = hot_sess_spend_msg16(
            &self.pub_seed,
            &sig_rand,
            cert_id,
            lane,
            shard_id,
            epoch,
            amount,
            seq,
            tx_bytes,
        );
        let nibbles = hot_sess_nibbles(&msg16);
        let mut wots_sig = [[0u8; 16]; HOT_SESS_WOTS_LEN];
        for c in 0..HOT_SESS_WOTS_LEN {
            let mut cur = hot_sess_sk_elem(&self.seed, &self.pub_seed, leaf_index, c as u8);
            for step in 0..nibbles[c] {
                cur = hot_sess_chain_step(&self.pub_seed, leaf_index, c as u8, step, &cur);
            }
            wots_sig[c] = cur;
            zeroize_slice(&mut cur);
        }
        let mut merkle_path = [[0u8; 16]; HOT_SESS_OTS_HEIGHT];
        let mut idx = leaf_index as usize;
        for (level, slot) in merkle_path.iter_mut().enumerate() {
            *slot = self.layers[level][idx ^ 1];
            idx >>= 1;
        }
        Ok(HotSessionSpendSig {
            leaf_index,
            pub_seed: self.pub_seed,
            sig_rand,
            wots_sig,
            merkle_path,
        })
    }
}

impl Drop for HotSessionOtsTree {
    fn drop(&mut self) {
        zeroize_slice(&mut self.seed);
    }
}

/// Consensus-authenticated pre-spend ledger state snapshot for stateful [`DelegationCapBreachProof`]
/// verification (cumulative spend cap and post-revocation spends, closing H-03 / H-11).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SessionStateCommitment {
    pub chain_id: u64,
    pub cert_id: [u8; 32],
    pub revoked: bool,
    /// Epoch at which the session was revoked (`H-11`): only spends with `epoch > revocation_epoch`
    /// are provably post-revocation and slashable.
    pub revocation_epoch: Option<u64>,
    pub cumulative_spent: u64,
    pub last_seq: u64,
    pub rejected_leaf_index: u16,
    pub rejected_tx_digest: [u8; 32],
    pub auth_mac: [u8; 32],
}

impl SessionStateCommitment {
    #[allow(clippy::too_many_arguments)]
    fn compute_mac(
        chain_id: u64,
        cert_id: &[u8; 32],
        revoked: bool,
        revocation_epoch: Option<u64>,
        cumulative_spent: u64,
        last_seq: u64,
        rejected_leaf_index: u16,
        rejected_tx_digest: &[u8; 32],
        state_auth_key: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_SESS_STATE_COMMIT_V2");
        h.update(state_auth_key);
        h.update(&chain_id.to_be_bytes());
        h.update(cert_id);
        h.update(&[u8::from(revoked)]);
        match revocation_epoch {
            Some(ep) => {
                h.update(&[1u8]);
                h.update(&ep.to_be_bytes());
            }
            None => {
                h.update(&[0u8]);
                h.update(&0u64.to_be_bytes());
            }
        }
        h.update(&cumulative_spent.to_be_bytes());
        h.update(&last_seq.to_be_bytes());
        h.update(&rejected_leaf_index.to_le_bytes());
        h.update(rejected_tx_digest);
        h.finalize()
    }

    pub fn verify(&self, state_auth_key: &[u8; 32]) -> bool {
        let expected = Self::compute_mac(
            self.chain_id,
            &self.cert_id,
            self.revoked,
            self.revocation_epoch,
            self.cumulative_spent,
            self.last_seq,
            self.rejected_leaf_index,
            &self.rejected_tx_digest,
            state_auth_key,
        );
        ct_eq_32(&self.auth_mac, &expected)
    }
}

/// Specific violation proven by [`DelegationCapBreachProof`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum DelegationBreachKind {
    SpendCapExceeded = 1,
    EpochExpired = 2,
    ShardMismatch = 3,
    SeqLimitExceeded = 4,
    LaneMismatch = 5,
    SessionRevoked = 6,
    TxAmountMismatch = 7,
}

impl DelegationBreachKind {
    #[inline]
    pub const fn to_u8(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_u8(b: u8) -> Option<Self> {
        match b {
            1 => Some(Self::SpendCapExceeded),
            2 => Some(Self::EpochExpired),
            3 => Some(Self::ShardMismatch),
            4 => Some(Self::SeqLimitExceeded),
            5 => Some(Self::LaneMismatch),
            6 => Some(Self::SessionRevoked),
            7 => Some(Self::TxAmountMismatch),
            _ => None,
        }
    }
}

/// Strict C-11 parser and policy validator for canonical `20 B` [`CompactFastTx`] or `138 B`
/// [`UnsignedTx`] session spend payloads.
///
/// For `138 B` `UnsignedTx`, enforces:
/// 1. `decoded.chain_id == header.chain_id`
/// 2. `decoded.sender == header.owner_address`
/// 3. Strict `decoded.domain` <-> `header.allowed_lane` mapping (forbidding `KeyRotate`,
///    `ValidatorConsensus`, `PopCommitment`, `RegisterLegacy`, `BalanceChallenge`, `P2pTx`, etc.)
/// 4. `effective_spend = decoded.amount.checked_add(decoded.fee)` (fee is counted inside spend cap!)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ParsedSessionTx {
    Valid { effective_spend: u64, seq: u64 },
    NonCanonicalOrMalformed,
    ChainIdMismatch { observed: u64, expected: u64 },
    SenderMismatch,
    DomainNotAllowed { domain_u8: u8, allowed_lane_u8: u8 },
    /// C-15: `UnsignedTx::shielded` hardcodes `amount == 0`, hiding the true blinded spend.
    /// Rejected fail-closed inside `SessionCapTracker` unless backed by an MPC spend-cap proof.
    UnprovedShieldedSpend,
    /// HIGH-04: Non-Express lanes (`ItStreamChannel`, `AgentCapability`, `ShardTeleport`) use
    /// lane-specific payloads rather than `CompactFastTx` / Express `UnsignedTx`. Exempted
    /// non-slashably from Express payload parsing so third parties can NEVER falsely slash
    /// honest spends on those lanes via `LaneMismatch` or `TxAmountMismatch`.
    UnsupportedLanePayload { lane: SessionLane },
    FeeOverflow,
}

fn parse_and_validate_session_tx(
    header: &SessionDelegationHeader,
    tx_bytes: &[u8],
) -> ParsedSessionTx {
    // HIGH-04: Do not interpret `ItStreamChannel`, `AgentCapability`, or `ShardTeleport`
    // payloads as Express `CompactFastTx` / `UnsignedTx` (which previously allowed any third
    // party to mint false `LaneMismatch` / `TxAmountMismatch` slashing proofs from honest spends).
    if matches!(
        header.allowed_lane,
        SessionLane::ItStreamChannel | SessionLane::AgentCapability | SessionLane::ShardTeleport
    ) {
        return ParsedSessionTx::UnsupportedLanePayload {
            lane: header.allowed_lane,
        };
    }
    if tx_bytes.len() == COMPACT_FAST_TX_BYTES {
        // H-13: Restrict 20-byte CompactFastTx strictly to Express lane, canonical flags == 0,
        // and explicit owner_account_idx sender binding!
        if header.allowed_lane != SessionLane::Express {
            return ParsedSessionTx::DomainNotAllowed {
                domain_u8: SessionLane::Express.to_u8(),
                allowed_lane_u8: header.allowed_lane.to_u8(),
            };
        }
        let Ok(arr): Result<[u8; COMPACT_FAST_TX_BYTES], _> = tx_bytes.try_into() else {
            return ParsedSessionTx::NonCanonicalOrMalformed;
        };
        let decoded = CompactFastTx::from_bytes(&arr);
        if decoded.flags != 0 {
            return ParsedSessionTx::NonCanonicalOrMalformed;
        }
        match header.owner_account_idx {
            Some(expected_idx) if decoded.sender_idx == expected_idx => {}
            _ => return ParsedSessionTx::SenderMismatch,
        }
        ParsedSessionTx::Valid {
            effective_spend: decoded.amount,
            seq: decoded.nonce as u64,
        }
    } else if tx_bytes.len() == UNSIGNED_TX_SIGNING_BYTES {
        let Ok(decoded) = UnsignedTx::from_signing_bytes(tx_bytes) else {
            return ParsedSessionTx::NonCanonicalOrMalformed;
        };
        if decoded.chain_id != header.chain_id {
            return ParsedSessionTx::ChainIdMismatch {
                observed: decoded.chain_id,
                expected: header.chain_id,
            };
        }
        if !ct_eq_32(decoded.sender.as_bytes(), header.owner_address.as_bytes()) {
            return ParsedSessionTx::SenderMismatch;
        }
        // C-15: Never allow unproved `UnsignedTx::shielded` (`amount == 0`) to pass spend-cap
        // accounting on `SessionLane::Shielded`; fail closed!
        if header.allowed_lane == SessionLane::Shielded && decoded.domain == TxDomain::Shielded {
            return ParsedSessionTx::UnprovedShieldedSpend;
        }
        let domain_ok = matches!(
            (header.allowed_lane, decoded.domain),
            (SessionLane::Express, TxDomain::Express)
        );
        if !domain_ok {
            return ParsedSessionTx::DomainNotAllowed {
                domain_u8: decoded.domain.to_u8(),
                allowed_lane_u8: header.allowed_lane.to_u8(),
            };
        }
        let Some(effective_spend) = decoded.amount.checked_add(decoded.fee) else {
            return ParsedSessionTx::FeeOverflow;
        };
        ParsedSessionTx::Valid {
            effective_spend,
            seq: decoded.nonce,
        }
    } else {
        ParsedSessionTx::NonCanonicalOrMalformed
    }
}

/// Error returned by [`SessionCapTracker::check_and_record_spend`]: distinguishes unauthenticated
/// or non-malicious delivery conditions (rejected without slashing) from cryptographically
/// authenticated delegation breaches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionSpendError {
    /// Hot-session signature failed verification against `header.session_key_root` (non-slashable).
    InvalidSessionSignature,
    /// Hot-session WOTS+ leaf was already spent and cannot be replayed/reused (C-10).
    HotLeafReused { leaf_index: u16 },
    /// Non-contiguous / out-of-order sequence number (`1 <= seq <= max_seq` and `seq != last_seq + 1`),
    /// rejected without emitting a slashable breach proof (`H-11`).
    OutOfOrderSeq { seq: u64, expected_seq: u64 },
    /// Spend arrived after revocation but is NOT provably post-revocation (`epoch <= revocation_epoch`),
    /// rejected without emitting a slashable breach proof (`H-11`).
    PreRevocationSpend { spend_epoch: u64, revocation_epoch: u64 },
    /// `UnsignedTx::shielded` hides its real transfer amount (`amount == 0`) and cannot satisfy
    /// `max_spend_cap` accounting without an MPC spend-cap proof (`C-15`, fail-closed).
    UnprovedShieldedSpend,
    /// Lane (`ItStreamChannel`, `AgentCapability`, `ShardTeleport`) uses a lane-specific payload
    /// format without an inline Express spend-cap parser (`HIGH-04`, rejected fail-closed without
    /// emitting a slashable breach proof).
    UnsupportedLanePayload { lane: SessionLane },
    /// Authenticated policy breach carrying a self-consistent [`DelegationCapBreachProof`].
    Breach(Box<DelegationCapBreachProof>),
}

impl SessionSpendError {
    pub fn into_breach(self) -> Option<DelegationCapBreachProof> {
        match self {
            Self::Breach(b) => Some(*b),
            Self::InvalidSessionSignature
            | Self::HotLeafReused { .. }
            | Self::OutOfOrderSeq { .. }
            | Self::PreRevocationSpend { .. }
            | Self::UnprovedShieldedSpend
            | Self::UnsupportedLanePayload { .. } => None,
        }
    }
}

impl fmt::Display for SessionSpendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for SessionSpendError {}

/// Compact, self-verifying fraud proof (`<= 3.5 KB`) emitted whenever a hot session violates its
/// offline-signed [`SessionDelegationHeader`]. Embeds BOTH:
/// 1. The owner's offline WOTS+ signature (`owner_pubkey` + `owner_sig`) over `header` (C-19), AND
/// 2. The hot session's 128-bit WOTS+ Merkle signature (`session_sig`) over
///    `(cert_id, claimed_lane, claimed_shard_id, claimed_epoch, claimed_amount, claimed_seq,
///    offending_tx_bytes)` anchored to `header.session_key_root` (closing H-03!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DelegationCapBreachProof {
    pub header: SessionDelegationHeader,
    pub cert_id: [u8; 32],
    pub owner_pubkey: OtsPublicKey,
    pub owner_sig: OtsSignature,
    pub breach_kind: DelegationBreachKind,
    pub observed_value: u64,
    pub limit_value: u64,
    pub prior_cumulative_spent: u64,
    pub prior_last_seq: u64,
    pub claimed_lane: SessionLane,
    pub claimed_shard_id: u16,
    pub claimed_epoch: u64,
    pub claimed_amount: u64,
    pub claimed_seq: u64,
    pub offending_tx_bytes: Vec<u8>,
    pub session_sig: HotSessionSpendSig,
}

impl DelegationCapBreachProof {
    /// Verify cryptographic authenticity of BOTH `owner_sig` (over `header`) AND `session_sig`
    /// (over the offending spend parameters & `offending_tx_bytes` under `header.session_key_root`).
    fn verify_signatures(&self) -> Result<(), SessionError> {
        if !ct_eq_32(&self.cert_id, &self.header.cert_id()) {
            return Err(SessionError::InvalidEncoding("cert_id mismatch".into()));
        }
        if !ct_eq_32(
            self.owner_pubkey.address().as_bytes(),
            self.header.owner_address.as_bytes(),
        ) {
            return Err(SessionError::Ots(OtsError::AddressMismatch.to_string()));
        }
        verify_ots_signature(
            &self.owner_pubkey,
            TxDomain::KeyRotate,
            self.header.chain_id,
            &self.header.signing_bytes(),
            &self.owner_sig,
        )?;
        // C-01 / H-03: Enforce bounded canonical/witness offending_tx_bytes (`20 B`, `44 B DX40`,
        // or `138 B`) and verify `session_sig` directly over the length-bound 32-byte tx digest!
        let (orig_tx_len, tx_digest) = extract_breach_tx_digest(&self.offending_tx_bytes)?;
        if !self.session_sig.verify_with_tx_digest(
            &self.header.session_key_root,
            &self.cert_id,
            self.claimed_lane,
            self.claimed_shard_id,
            self.claimed_epoch,
            self.claimed_amount,
            self.claimed_seq,
            orig_tx_len,
            &tx_digest,
        ) {
            return Err(SessionError::InvalidSessionSignature);
        }
        Ok(())
    }

    /// Independently and cryptographically verify a stateless breach proof (closing C-11, C-19, H-03).
    ///
    /// - Strictly requires valid `owner_sig` over `header` AND valid `session_sig` under
    ///   `header.session_key_root`.
    /// - Strictly rejects stateful breach claims (`SpendCapExceeded` requiring prior spend `> 0`,
    ///   `SeqLimitExceeded` requiring `prior_last_seq`, and `SessionRevoked`) unless authenticated
    ///   via [`Self::verify_with_state_commitment`], so an attacker cannot fabricate prior state!
    pub fn verify(&self) -> Result<(), SessionError> {
        self.verify_signatures()?;
        let violated = match self.breach_kind {
            DelegationBreachKind::SpendCapExceeded => {
                // Statelessly provable ONLY when this single signed spend by itself exceeds
                // `max_spend_cap` (with `prior_cumulative_spent == 0`). Stateful cumulative
                // breaches MUST use `verify_with_state_commitment`.
                if self.prior_cumulative_spent != 0 {
                    return Err(SessionError::UnauthenticatedStateWitness);
                }
                match parse_and_validate_session_tx(&self.header, &self.offending_tx_bytes) {
                    ParsedSessionTx::Valid {
                        effective_spend, ..
                    } => {
                        if effective_spend != self.claimed_amount {
                            return Err(SessionError::InvalidParameters(
                                "canonical tx effective spend mismatches claimed_amount",
                            ));
                        }
                        self.limit_value == self.header.max_spend_cap
                            && self.observed_value == effective_spend
                            && effective_spend > self.header.max_spend_cap
                    }
                    ParsedSessionTx::FeeOverflow => {
                        self.limit_value == self.header.max_spend_cap
                            && self.observed_value == u64::MAX
                    }
                    _ => {
                        return Err(SessionError::InvalidParameters(
                            "offending_tx_bytes must be valid 20B CompactFastTx or 138B UnsignedTx",
                        ));
                    }
                }
            }
            DelegationBreachKind::EpochExpired => {
                self.observed_value == self.claimed_epoch
                    && self.limit_value == self.header.epoch_end
                    && (self.claimed_epoch < self.header.epoch_start
                        || self.claimed_epoch > self.header.epoch_end)
            }
            DelegationBreachKind::ShardMismatch => {
                self.observed_value == self.claimed_shard_id as u64
                    && self.limit_value == self.header.shard_id as u64
                    && self.claimed_shard_id != self.header.shard_id
            }
            DelegationBreachKind::LaneMismatch => {
                let outer_lane_mismatch = self.observed_value == self.claimed_lane.to_u8() as u64
                    && self.limit_value == self.header.allowed_lane.to_u8() as u64
                    && self.claimed_lane != self.header.allowed_lane;
                let inner_domain_mismatch = matches!(
                    parse_and_validate_session_tx(&self.header, &self.offending_tx_bytes),
                    ParsedSessionTx::DomainNotAllowed {
                        domain_u8,
                        allowed_lane_u8,
                    } if self.observed_value == domain_u8 as u64
                        && self.limit_value == allowed_lane_u8 as u64
                );
                outer_lane_mismatch || inner_domain_mismatch
            }
            DelegationBreachKind::SeqLimitExceeded => {
                if self.claimed_seq == 0 || self.claimed_seq > self.header.max_seq {
                    self.observed_value == self.claimed_seq
                        && self.limit_value == self.header.max_seq
                } else {
                    // Non-monotonic replay (`1 <= seq <= prior_last_seq`) depends on ledger state!
                    return Err(SessionError::UnauthenticatedStateWitness);
                }
            }
            DelegationBreachKind::TxAmountMismatch => {
                // C-10 / C-11: Accepts canonical 20B CompactFastTx / 138B UnsignedTx effective-spend,
                // seq, chain_id, or sender mismatches, AND non-canonical tx payload lengths (`DX32`).
                match parse_and_validate_session_tx(&self.header, &self.offending_tx_bytes) {
                    ParsedSessionTx::Valid {
                        effective_spend,
                        seq: decoded_seq,
                    } => {
                        (effective_spend != self.claimed_amount
                            && self.observed_value == self.claimed_amount
                            && self.limit_value == effective_spend)
                            || (decoded_seq != self.claimed_seq
                                && self.observed_value == self.claimed_seq
                                && self.limit_value == decoded_seq)
                    }
                    ParsedSessionTx::ChainIdMismatch { observed, expected } => {
                        self.observed_value == observed && self.limit_value == expected
                    }
                    ParsedSessionTx::SenderMismatch => {
                        self.observed_value == u64::MAX && self.limit_value == self.header.chain_id
                    }
                    ParsedSessionTx::NonCanonicalOrMalformed => {
                        self.observed_value == self.claimed_amount && self.limit_value == u64::MAX
                    }
                    ParsedSessionTx::DomainNotAllowed { .. }
                    | ParsedSessionTx::FeeOverflow
                    | ParsedSessionTx::UnprovedShieldedSpend
                    | ParsedSessionTx::UnsupportedLanePayload { .. } => false,
                }
            }
            DelegationBreachKind::SessionRevoked => {
                return Err(SessionError::UnauthenticatedStateWitness);
            }
        };
        if !violated {
            return Err(SessionError::InvalidParameters(
                "claimed delegation breach does not hold",
            ));
        }
        Ok(())
    }

    /// Cryptographically verify ANY breach proof (both stateless and stateful: cumulative
    /// `SpendCapExceeded`, `SeqLimitExceeded` replay, or `SessionRevoked`) against a
    /// consensus-authenticated [`SessionStateCommitment`] bound to the exact rejected request!
    pub fn verify_with_state_commitment(
        &self,
        commitment: &SessionStateCommitment,
        state_auth_key: &[u8; 32],
    ) -> Result<(), SessionError> {
        self.verify_signatures()?;
        let (_orig_tx_len, tx_digest) = extract_breach_tx_digest(&self.offending_tx_bytes)?;
        if !commitment.verify(state_auth_key)
            || commitment.chain_id != self.header.chain_id
            || !ct_eq_32(&commitment.cert_id, &self.cert_id)
            || commitment.rejected_leaf_index != self.session_sig.leaf_index
            || !ct_eq_32(&commitment.rejected_tx_digest, &tx_digest)
        {
            return Err(SessionError::UnauthenticatedStateWitness);
        }
        let violated = match self.breach_kind {
            DelegationBreachKind::SpendCapExceeded => {
                // H-04: A stateless single-tx cap breach (prior_cumulative_spent == 0) is
                // independently provable regardless of commitment.cumulative_spent >= 0.
                if self.prior_cumulative_spent == 0 {
                    return self.verify();
                }
                if commitment.cumulative_spent != self.prior_cumulative_spent {
                    return Err(SessionError::UnauthenticatedStateWitness);
                }
                match parse_and_validate_session_tx(&self.header, &self.offending_tx_bytes) {
                    ParsedSessionTx::Valid {
                        effective_spend, ..
                    } => {
                        if effective_spend != self.claimed_amount {
                            return Err(SessionError::InvalidParameters(
                                "canonical tx effective spend mismatches claimed_amount",
                            ));
                        }
                        let sum_exceeds =
                            match commitment.cumulative_spent.checked_add(effective_spend) {
                                Some(sum) => {
                                    sum == self.observed_value && sum > self.header.max_spend_cap
                                }
                                None => self.observed_value == u64::MAX,
                            };
                        self.limit_value == self.header.max_spend_cap && sum_exceeds
                    }
                    ParsedSessionTx::FeeOverflow => {
                        self.limit_value == self.header.max_spend_cap
                            && self.observed_value == u64::MAX
                    }
                    _ => {
                        return Err(SessionError::InvalidParameters(
                            "offending_tx_bytes must be valid 20B CompactFastTx or 138B UnsignedTx",
                        ));
                    }
                }
            }
            DelegationBreachKind::SeqLimitExceeded => {
                // H-11: Only explicit header-bound violations (`seq == 0 || seq > max_seq`) are
                // slashable without a two-signature equivocation proof; out-of-order delivery is non-slashable.
                self.observed_value == self.claimed_seq
                    && self.limit_value == self.header.max_seq
                    && (self.claimed_seq == 0 || self.claimed_seq > self.header.max_seq)
            }
            DelegationBreachKind::SessionRevoked => {
                // H-11: Strictly require `claimed_epoch > revocation_epoch` so withheld pre-revocation
                // spends can NEVER falsely slash an honest signer.
                commitment.revoked
                    && matches!(
                        commitment.revocation_epoch,
                        Some(rev_ep) if self.claimed_epoch > rev_ep
                            && self.observed_value == self.claimed_epoch
                            && self.limit_value == rev_ep
                    )
            }
            _ => return self.verify(),
        };
        if !violated {
            return Err(SessionError::InvalidParameters(
                "claimed stateful delegation breach does not hold",
            ));
        }
        Ok(())
    }

    /// Serialize to compact binary format strictly bounded by `<= 3,500` bytes for `UniversalFraudCert`.
    pub fn to_compact_fraud_bytes(&self) -> Result<Vec<u8>, SessionError> {
        let sig_bytes = self.owner_sig.to_bytes();
        let mut out = Vec::with_capacity(
            8 + SESSION_HEADER_BYTES
                + 32
                + OTS_PUBKEY_BYTES
                + 2
                + sig_bytes.len()
                + 1
                + 32
                + 1
                + 2
                + 24
                + 2
                + self.offending_tx_bytes.len()
                + HOT_SESS_SIG_BYTES,
        );
        out.extend_from_slice(b"VRNMDBP3");
        out.extend_from_slice(&self.header.to_bytes());
        out.extend_from_slice(&self.cert_id);
        out.extend_from_slice(&self.owner_pubkey.to_bytes());
        let sig_len = u16::try_from(sig_bytes.len()).map_err(|_| {
            SessionError::FraudProofTooLarge {
                len: sig_bytes.len(),
                max: MAX_COMPACT_FRAUD_PROOF_BYTES,
            }
        })?;
        out.extend_from_slice(&sig_len.to_be_bytes());
        out.extend_from_slice(&sig_bytes);
        out.push(self.breach_kind.to_u8());
        out.extend_from_slice(&self.observed_value.to_be_bytes());
        out.extend_from_slice(&self.limit_value.to_be_bytes());
        out.extend_from_slice(&self.prior_cumulative_spent.to_be_bytes());
        out.extend_from_slice(&self.prior_last_seq.to_be_bytes());
        out.push(self.claimed_lane.to_u8());
        out.extend_from_slice(&self.claimed_shard_id.to_be_bytes());
        out.extend_from_slice(&self.claimed_epoch.to_be_bytes());
        out.extend_from_slice(&self.claimed_amount.to_be_bytes());
        out.extend_from_slice(&self.claimed_seq.to_be_bytes());
        let tx_len = u16::try_from(self.offending_tx_bytes.len()).map_err(|_| {
            SessionError::FraudProofTooLarge {
                len: self.offending_tx_bytes.len(),
                max: MAX_COMPACT_FRAUD_PROOF_BYTES,
            }
        })?;
        out.extend_from_slice(&tx_len.to_be_bytes());
        out.extend_from_slice(&self.offending_tx_bytes);
        self.session_sig.encode_into(&mut out);
        if out.len() > MAX_COMPACT_FRAUD_PROOF_BYTES {
            return Err(SessionError::FraudProofTooLarge {
                len: out.len(),
                max: MAX_COMPACT_FRAUD_PROOF_BYTES,
            });
        }
        Ok(out)
    }

    /// Deserialize from bytes produced by [`Self::to_compact_fraud_bytes`].
    pub fn from_compact_fraud_bytes(bytes: &[u8]) -> Result<Self, SessionError> {
        let min_fixed = 8
            + SESSION_HEADER_BYTES
            + 32
            + OTS_PUBKEY_BYTES
            + 2
            + 1
            + 32
            + 1
            + 2
            + 24
            + 2
            + HOT_SESS_SIG_BYTES;
        if bytes.len() < min_fixed || bytes.len() > MAX_COMPACT_FRAUD_PROOF_BYTES {
            return Err(SessionError::InvalidEncoding(
                "DelegationCapBreachProof invalid length".into(),
            ));
        }
        if &bytes[0..8] != b"VRNMDBP3" {
            return Err(SessionError::InvalidEncoding(
                "invalid DelegationCapBreachProof magic".into(),
            ));
        }
        let mut c = 8usize;
        let header = SessionDelegationHeader::from_bytes(&bytes[c..c + SESSION_HEADER_BYTES])?;
        c += SESSION_HEADER_BYTES;
        let mut cert_id = [0u8; 32];
        cert_id.copy_from_slice(&bytes[c..c + 32]);
        c += 32;
        let owner_pubkey = OtsPublicKey::from_bytes(&bytes[c..c + OTS_PUBKEY_BYTES])?;
        c += OTS_PUBKEY_BYTES;
        let sig_len = u16::from_be_bytes(bytes[c..c + 2].try_into().unwrap()) as usize;
        c += 2;
        if c + sig_len + 1 + 32 + 1 + 2 + 24 + 2 + HOT_SESS_SIG_BYTES > bytes.len() {
            return Err(SessionError::InvalidEncoding(
                "DelegationCapBreachProof truncated owner_sig".into(),
            ));
        }
        let owner_sig = OtsSignature::from_bytes(&bytes[c..c + sig_len])?;
        c += sig_len;
        let breach_kind = DelegationBreachKind::from_u8(bytes[c])
            .ok_or_else(|| SessionError::InvalidEncoding("invalid DelegationBreachKind".into()))?;
        c += 1;
        let observed_value = u64::from_be_bytes(bytes[c..c + 8].try_into().unwrap());
        c += 8;
        let limit_value = u64::from_be_bytes(bytes[c..c + 8].try_into().unwrap());
        c += 8;
        let prior_cumulative_spent = u64::from_be_bytes(bytes[c..c + 8].try_into().unwrap());
        c += 8;
        let prior_last_seq = u64::from_be_bytes(bytes[c..c + 8].try_into().unwrap());
        c += 8;
        let claimed_lane = SessionLane::from_u8(bytes[c])
            .ok_or_else(|| SessionError::InvalidEncoding("invalid claimed_lane".into()))?;
        c += 1;
        let claimed_shard_id = u16::from_be_bytes(bytes[c..c + 2].try_into().unwrap());
        c += 2;
        let claimed_epoch = u64::from_be_bytes(bytes[c..c + 8].try_into().unwrap());
        c += 8;
        let claimed_amount = u64::from_be_bytes(bytes[c..c + 8].try_into().unwrap());
        c += 8;
        let claimed_seq = u64::from_be_bytes(bytes[c..c + 8].try_into().unwrap());
        c += 8;
        let tx_len = u16::from_be_bytes(bytes[c..c + 2].try_into().unwrap()) as usize;
        c += 2;
        if bytes.len() != c + tx_len + HOT_SESS_SIG_BYTES {
            return Err(SessionError::InvalidEncoding(
                "DelegationCapBreachProof trailing/truncated tx or session_sig bytes".into(),
            ));
        }
        let offending_tx_bytes = bytes[c..c + tx_len].to_vec();
        // H-03: Reject non-canonical bloated offending_tx_bytes on deserialization too.
        extract_breach_tx_digest(&offending_tx_bytes)?;
        c += tx_len;
        let session_sig = HotSessionSpendSig::decode_from(&bytes[c..]).ok_or_else(|| {
            SessionError::InvalidEncoding("malformed HotSessionSpendSig".into())
        })?;
        Ok(Self {
            header,
            cert_id,
            owner_pubkey,
            owner_sig,
            breach_kind,
            observed_value,
            limit_value,
            prior_cumulative_spent,
            prior_last_seq,
            claimed_lane,
            claimed_shard_id,
            claimed_epoch,
            claimed_amount,
            claimed_seq,
            offending_tx_bytes,
            session_sig,
        })
    }
}

/// Per-session spend-cap, epoch-window, lane, revocation, and shard tracker that authenticates
/// hot-session spend signatures and emits self-consistent [`DelegationCapBreachProof`]s (H-03).
#[derive(Debug, Clone)]
pub struct SessionCapTracker {
    pub header: SessionDelegationHeader,
    owner_pubkey: OtsPublicKey,
    owner_sig: OtsSignature,
    pub cumulative_spent: u64,
    pub last_seq: u64,
    pub revoked: bool,
    pub revocation_epoch: Option<u64>,
    spent_hot_leaves: BTreeSet<u16>,
}

impl SessionCapTracker {
    pub fn from_verified_cert(cert: &SessionDelegationCert) -> Self {
        Self {
            header: cert.header,
            owner_pubkey: cert.owner_pubkey,
            owner_sig: cert.owner_sig.clone(),
            cumulative_spent: 0,
            last_seq: 0,
            revoked: false,
            revocation_epoch: None,
            spent_hot_leaves: BTreeSet::new(),
        }
    }

    /// Stateful constructor (`M-22`, `H-28`): verifies `cert`, enforces `SpentLeafRegistry` AND
    /// `UssVerifierKeyStore` tier pins, deduplicates `cert_id`, and burns the owner's OTS leaf
    /// before creating the tracker.
    pub fn from_verified_cert_stateful(
        cert: &SessionDelegationCert,
        expected_chain_id: u64,
        current_epoch: u64,
        leaf_registry: &mut crate::ots_sig::SpentLeafRegistry,
        uss_store: Option<&crate::uss_it::UssVerifierKeyStore>,
        seen_certs: &mut BTreeSet<[u8; 32]>,
    ) -> Result<Self, SessionError> {
        cert.verify_and_burn_stateful(
            expected_chain_id,
            current_epoch,
            leaf_registry,
            uss_store,
            seen_certs,
        )?;
        Ok(Self::from_verified_cert(cert))
    }

    /// Validator-path strict stateful constructor requiring a mandatory [`UssVerifierKeyStore`] (`H-28`).
    pub fn from_verified_cert_stateful_validator(
        cert: &SessionDelegationCert,
        expected_chain_id: u64,
        current_epoch: u64,
        leaf_registry: &mut crate::ots_sig::SpentLeafRegistry,
        uss_store: &crate::uss_it::UssVerifierKeyStore,
        seen_certs: &mut BTreeSet<[u8; 32]>,
    ) -> Result<Self, SessionError> {
        cert.verify_and_burn_stateful_validator(
            expected_chain_id,
            current_epoch,
            leaf_registry,
            uss_store,
            seen_certs,
        )?;
        Ok(Self::from_verified_cert(cert))
    }

    /// Permanently revoke this hot session certificate at `revocation_epoch` (`H-11`).
    /// Spends with `current_epoch <= revocation_epoch` are rejected non-slashably as potential
    /// pre-revocation in-flight transactions; only spends with `current_epoch > revocation_epoch`
    /// emit slashable `SessionRevoked` breach proofs.
    pub fn revoke_at_epoch(&mut self, revocation_epoch: u64) {
        self.revoked = true;
        self.revocation_epoch = Some(match self.revocation_epoch {
            Some(prev) => prev.min(revocation_epoch),
            None => revocation_epoch,
        });
    }

    /// Permanently revoke this hot session certificate without an epoch anchor.
    /// Rejects all subsequent spends non-slashably (`PreRevocationSpend`) so pre-revocation
    /// withheld transactions can never falsely slash an honest signer (`H-11`).
    pub fn revoke(&mut self) {
        self.revoked = true;
    }

    /// Returns `true` if this hot session certificate has been revoked.
    #[inline]
    pub fn is_revoked(&self) -> bool {
        self.revoked
    }

    /// Produce a consensus-authenticated [`SessionStateCommitment`] bound to a specific rejected
    /// breach proof so stateful breaches (`SpendCapExceeded` with prior spend, post-revocation
    /// `SessionRevoked`) verify non-repudiably without double-counting settled leaves or falsely
    /// slashing non-malicious out-of-order / pre-revocation deliveries (`H-11`).
    pub fn sign_state_commitment_for_breach(
        &self,
        breach: &DelegationCapBreachProof,
        state_auth_key: &[u8; 32],
    ) -> Option<SessionStateCommitment> {
        // Never sign a commitment for a leaf that was ALREADY settled honestly!
        if self.spent_hot_leaves.contains(&breach.session_sig.leaf_index) {
            return None;
        }
        // H-11: Refuse to sign state commitments for non-slashable SeqLimitExceeded or
        // pre-revocation SessionRevoked claims!
        if breach.breach_kind == DelegationBreachKind::SeqLimitExceeded
            && breach.claimed_seq >= 1
            && breach.claimed_seq <= self.header.max_seq
        {
            return None;
        }
        if breach.breach_kind == DelegationBreachKind::SessionRevoked {
            let rev_ep = self.revocation_epoch?;
            if breach.claimed_epoch <= rev_ep {
                return None;
            }
        }
        let cert_id = self.header.cert_id();
        if !ct_eq_32(&cert_id, &breach.cert_id) {
            return None;
        }
        let (_orig_len, rejected_tx_digest) =
            extract_breach_tx_digest(&breach.offending_tx_bytes).ok()?;
        let auth_mac = SessionStateCommitment::compute_mac(
            self.header.chain_id,
            &cert_id,
            self.revoked,
            self.revocation_epoch,
            self.cumulative_spent,
            self.last_seq,
            breach.session_sig.leaf_index,
            &rejected_tx_digest,
            state_auth_key,
        );
        Some(SessionStateCommitment {
            chain_id: self.header.chain_id,
            cert_id,
            revoked: self.revoked,
            revocation_epoch: self.revocation_epoch,
            cumulative_spent: self.cumulative_spent,
            last_seq: self.last_seq,
            rejected_leaf_index: breach.session_sig.leaf_index,
            rejected_tx_digest,
            auth_mac,
        })
    }

    /// Record an authenticated fast-path spend, verifying `session_sig` against
    /// `header.session_key_root` FIRST (so unauthenticated callers cannot trigger false breaches),
    /// and emitting a self-consistent [`DelegationCapBreachProof`] on any policy violation.
    #[allow(clippy::too_many_arguments)]
    pub fn check_and_record_spend(
        &mut self,
        shard_id: u16,
        current_epoch: u64,
        amount: u64,
        seq: u64,
        tx_bytes: &[u8],
        session_sig: &HotSessionSpendSig,
    ) -> Result<(), SessionSpendError> {
        self.check_and_record_spend_with_lane(
            self.header.allowed_lane,
            shard_id,
            current_epoch,
            amount,
            seq,
            tx_bytes,
            session_sig,
        )
    }

    /// Lane-enforced authenticated fast-path spend validation (closing H-03 & L-07).
    #[allow(clippy::too_many_arguments)]
    pub fn check_and_record_spend_with_lane(
        &mut self,
        lane: SessionLane,
        shard_id: u16,
        current_epoch: u64,
        amount: u64,
        seq: u64,
        tx_bytes: &[u8],
        session_sig: &HotSessionSpendSig,
    ) -> Result<(), SessionSpendError> {
        let cert_id = self.header.cert_id();
        // H-03: Authenticate `session_sig` against `header.session_key_root` FIRST!
        // Unauthenticated requests are rejected without emitting a slashable breach proof.
        if !session_sig.verify(
            &self.header.session_key_root,
            &cert_id,
            lane,
            shard_id,
            current_epoch,
            amount,
            seq,
            tx_bytes,
        ) {
            return Err(SessionSpendError::InvalidSessionSignature);
        }

        // C-10: Enforce single-use hot WOTS+ leaf anti-replay BEFORE acceptance or breach checks!
        if self.spent_hot_leaves.contains(&session_sig.leaf_index) {
            return Err(SessionSpendError::HotLeafReused {
                leaf_index: session_sig.leaf_index,
            });
        }

        let breach_tx_witness = encode_breach_tx_witness(tx_bytes);
        let build_proof = |breach_kind, observed_value, limit_value, prior, prior_seq| {
            SessionSpendError::Breach(Box::new(DelegationCapBreachProof {
                header: self.header,
                cert_id,
                owner_pubkey: self.owner_pubkey,
                owner_sig: self.owner_sig.clone(),
                breach_kind,
                observed_value,
                limit_value,
                prior_cumulative_spent: prior,
                prior_last_seq: prior_seq,
                claimed_lane: lane,
                claimed_shard_id: shard_id,
                claimed_epoch: current_epoch,
                claimed_amount: amount,
                claimed_seq: seq,
                offending_tx_bytes: breach_tx_witness.clone(),
                session_sig: *session_sig,
            }))
        };

        // L-22: Check stateless independently-provable policy violations (lane, shard, epoch window,
        // tx payload, seq limit, single-tx cap) BEFORE non-slashable `PreRevocationSpend` so a
        // signer cannot evade slashing on blatantly illegal spends after `revoke()` without epoch.
        if lane != self.header.allowed_lane {
            return Err(build_proof(
                DelegationBreachKind::LaneMismatch,
                lane.to_u8() as u64,
                self.header.allowed_lane.to_u8() as u64,
                self.cumulative_spent,
                self.last_seq,
            ));
        }
        if shard_id != self.header.shard_id {
            return Err(build_proof(
                DelegationBreachKind::ShardMismatch,
                shard_id as u64,
                self.header.shard_id as u64,
                self.cumulative_spent,
                self.last_seq,
            ));
        }
        if current_epoch < self.header.epoch_start || current_epoch > self.header.epoch_end {
            return Err(build_proof(
                DelegationBreachKind::EpochExpired,
                current_epoch,
                self.header.epoch_end,
                self.cumulative_spent,
                self.last_seq,
            ));
        }
        if seq == 0 || seq > self.header.max_seq {
            return Err(build_proof(
                DelegationBreachKind::SeqLimitExceeded,
                seq,
                self.header.max_seq,
                self.cumulative_spent,
                self.last_seq,
            ));
        }
        if self.revoked {
            // H-11: Only emit a slashable SessionRevoked breach proof when the signed spend epoch
            // is strictly greater than `revocation_epoch`! Otherwise fall through to
            // `parse_and_validate_session_tx` and all stateless breach checks FIRST (M-19) so
            // illegal payloads (malformed bytes, wrong chain_id/sender/seq, disallowed domain,
            // fee overflow, or amount+fee > max_spend_cap) CANNOT evade slashing on revoked sessions.
            if let Some(rev_ep) = self.revocation_epoch
                && current_epoch > rev_ep
            {
                return Err(build_proof(
                    DelegationBreachKind::SessionRevoked,
                    current_epoch,
                    rev_ep,
                    self.cumulative_spent,
                    self.last_seq,
                ));
            }
        }
        // C-10 / C-11 / H-04 / M-19: Parse and validate `tx_bytes` and cross-check `effective_spend` / `seq`
        // BEFORE checking `effective_spend > max_spend_cap` OR returning non-slashable `PreRevocationSpend`!
        let (decoded_effective_spend, decoded_seq) =
            match parse_and_validate_session_tx(&self.header, tx_bytes) {
                ParsedSessionTx::Valid {
                    effective_spend,
                    seq,
                } => (effective_spend, seq),
                ParsedSessionTx::NonCanonicalOrMalformed => {
                    return Err(build_proof(
                        DelegationBreachKind::TxAmountMismatch,
                        amount,
                        u64::MAX,
                        self.cumulative_spent,
                        self.last_seq,
                    ));
                }
                ParsedSessionTx::ChainIdMismatch { observed, expected } => {
                    return Err(build_proof(
                        DelegationBreachKind::TxAmountMismatch,
                        observed,
                        expected,
                        self.cumulative_spent,
                        self.last_seq,
                    ));
                }
                ParsedSessionTx::SenderMismatch => {
                    return Err(build_proof(
                        DelegationBreachKind::TxAmountMismatch,
                        u64::MAX,
                        self.header.chain_id,
                        self.cumulative_spent,
                        self.last_seq,
                    ));
                }
                ParsedSessionTx::DomainNotAllowed {
                    domain_u8,
                    allowed_lane_u8,
                } => {
                    return Err(build_proof(
                        DelegationBreachKind::LaneMismatch,
                        domain_u8 as u64,
                        allowed_lane_u8 as u64,
                        self.cumulative_spent,
                        self.last_seq,
                    ));
                }
                ParsedSessionTx::FeeOverflow => {
                    // H-04: Fee overflow is statelessly provable with prior_cumulative_spent = 0.
                    return Err(build_proof(
                        DelegationBreachKind::SpendCapExceeded,
                        u64::MAX,
                        self.header.max_spend_cap,
                        0,
                        self.last_seq,
                    ));
                }
                ParsedSessionTx::UnprovedShieldedSpend => {
                    if self.revoked {
                        return Err(SessionSpendError::PreRevocationSpend {
                            spend_epoch: current_epoch,
                            revocation_epoch: self.revocation_epoch.unwrap_or(u64::MAX),
                        });
                    }
                    return Err(SessionSpendError::UnprovedShieldedSpend);
                }
                ParsedSessionTx::UnsupportedLanePayload { lane } => {
                    if self.revoked {
                        return Err(SessionSpendError::PreRevocationSpend {
                            spend_epoch: current_epoch,
                            revocation_epoch: self.revocation_epoch.unwrap_or(u64::MAX),
                        });
                    }
                    return Err(SessionSpendError::UnsupportedLanePayload { lane });
                }
            };
        if decoded_effective_spend != amount {
            return Err(build_proof(
                DelegationBreachKind::TxAmountMismatch,
                amount,
                decoded_effective_spend,
                self.cumulative_spent,
                self.last_seq,
            ));
        }
        if decoded_seq != seq {
            return Err(build_proof(
                DelegationBreachKind::TxAmountMismatch,
                seq,
                decoded_seq,
                self.cumulative_spent,
                self.last_seq,
            ));
        }
        if decoded_effective_spend > self.header.max_spend_cap {
            // H-04: Single-tx cap breach is statelessly provable with prior_cumulative_spent = 0
            // (verifiable via BOTH `verify()` and `verify_with_state_commitment()`).
            return Err(build_proof(
                DelegationBreachKind::SpendCapExceeded,
                decoded_effective_spend,
                self.header.max_spend_cap,
                0,
                self.last_seq,
            ));
        }
        // M-19: Only return non-slashable PreRevocationSpend AFTER all stateless payload breach
        // checks have passed on a revoked session!
        if self.revoked {
            return Err(SessionSpendError::PreRevocationSpend {
                spend_epoch: current_epoch,
                revocation_epoch: self.revocation_epoch.unwrap_or(u64::MAX),
            });
        }
        // H-11: Enforce strict contiguous delivery (`seq == last_seq + 1`), rejecting out-of-order
        // or delayed transactions non-slashably without emitting a SeqLimitExceeded breach proof.
        let expected_seq = self.last_seq.saturating_add(1);
        if seq != expected_seq {
            return Err(SessionSpendError::OutOfOrderSeq { seq, expected_seq });
        }
        let Some(new_total) = self.cumulative_spent.checked_add(decoded_effective_spend) else {
            return Err(build_proof(
                DelegationBreachKind::SpendCapExceeded,
                u64::MAX,
                self.header.max_spend_cap,
                self.cumulative_spent,
                self.last_seq,
            ));
        };
        if new_total > self.header.max_spend_cap {
            return Err(build_proof(
                DelegationBreachKind::SpendCapExceeded,
                new_total,
                self.header.max_spend_cap,
                self.cumulative_spent,
                self.last_seq,
            ));
        }
        self.spent_hot_leaves.insert(session_sig.leaf_index);
        self.cumulative_spent = new_total;
        self.last_seq = seq;
        Ok(())
    }
}

// ============================================================================
// 3. Compact Fast-Path Wire Layouts (20 B Explicit + 16 B Implicit-Seq SoA)
// ============================================================================

/// 20-byte explicit-nonce compact fast-path transaction packed injectively into 2 `F_(2^127-1)` limbs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompactFastTx {
    pub sender_idx: u32,
    pub recipient_idx: u32,
    pub amount: u64,
    pub nonce: u32,
    pub flags: u8,
}

impl CompactFastTx {
    pub fn new(
        sender_idx: u32,
        recipient_idx: u32,
        amount: u64,
        nonce: u32,
        flags: u8,
    ) -> Result<Self, SessionError> {
        if amount > MAX_COMPACT_AMOUNT {
            return Err(SessionError::InvalidParameters(
                "amount exceeds 56-bit compact fast-tx cap",
            ));
        }
        Ok(Self {
            sender_idx,
            recipient_idx,
            amount,
            nonce,
            flags,
        })
    }

    /// Checked conversion into 2 canonical `F_(2^127 - 1)` field elements rejecting
    /// `amount > MAX_COMPACT_AMOUNT` instead of silently truncating upper bits (closing L-07).
    #[inline]
    pub fn to_field_limbs_checked(&self) -> Result<(u128, u128), SessionError> {
        if self.amount > MAX_COMPACT_AMOUNT {
            return Err(SessionError::InvalidParameters(
                "amount exceeds 56-bit compact fast-tx cap",
            ));
        }
        Ok(self.to_field_limbs())
    }

    /// Pack injectively into 2 canonical `F_(2^127 - 1)` field elements `(w0, w1)`.
    /// - `w0`: `sender_idx(32) | recipient_idx(32) | amount(56)` = `120` bits `< 2^127 - 1`.
    /// - `w1`: `nonce(32) | flags(8)` = `40` bits `< 2^127 - 1`.
    #[inline]
    pub const fn to_field_limbs(&self) -> (u128, u128) {
        let w0 = (self.sender_idx as u128)
            | ((self.recipient_idx as u128) << 32)
            | (((self.amount & MAX_COMPACT_AMOUNT) as u128) << 64);
        let w1 = (self.nonce as u128) | ((self.flags as u128) << 32);
        (w0, w1)
    }

    /// Encode to exact 20-byte wire layout.
    pub fn to_bytes(&self) -> [u8; COMPACT_FAST_TX_BYTES] {
        let mut out = [0u8; COMPACT_FAST_TX_BYTES];
        out[0..4].copy_from_slice(&self.sender_idx.to_le_bytes());
        out[4..8].copy_from_slice(&self.recipient_idx.to_le_bytes());
        let amt_le = self.amount.to_le_bytes();
        out[8..15].copy_from_slice(&amt_le[0..7]);
        out[15..19].copy_from_slice(&self.nonce.to_le_bytes());
        out[19] = self.flags;
        out
    }

    /// Decode from exact 20-byte wire layout.
    pub fn from_bytes(bytes: &[u8; COMPACT_FAST_TX_BYTES]) -> Self {
        let sender_idx = u32::from_le_bytes(bytes[0..4].try_into().unwrap());
        let recipient_idx = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
        let mut amt_buf = [0u8; 8];
        amt_buf[0..7].copy_from_slice(&bytes[8..15]);
        let amount = u64::from_le_bytes(amt_buf);
        let nonce = u32::from_le_bytes(bytes[15..19].try_into().unwrap());
        let flags = bytes[19];
        Self {
            sender_idx,
            recipient_idx,
            amount,
            nonce,
            flags,
        }
    }
}

/// `auth_mode = 2` Structure-of-Arrays (SoA) batch carrying **exact 16 bytes/tx** on the wire
/// (`senders: [u32]`, `recipients: [u32]`, `amounts: [u64]`).
///
/// Verifiers supply `page_id = last_page[sender] + 1` implicitly into `w1` during verification;
/// any replay, dropped tx, or reordered tx alters `w1` and breaks batch authentication!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplicitSeqBatchSoA {
    pub chain_id: u64,
    pub shard_id: u16,
    pub epoch: u64,
    pub batch_seq: u64,
    pub senders: Vec<u32>,
    pub recipients: Vec<u32>,
    pub amounts: Vec<u64>,
}

impl ImplicitSeqBatchSoA {
    pub fn new(
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        batch_seq: u64,
        senders: Vec<u32>,
        recipients: Vec<u32>,
        amounts: Vec<u64>,
    ) -> Result<Self, SessionError> {
        if senders.is_empty()
            || senders.len() != recipients.len()
            || senders.len() != amounts.len()
        {
            return Err(SessionError::InvalidParameters(
                "SoA arrays must be non-empty and identical length",
            ));
        }
        if amounts.iter().any(|&a| a > MAX_COMPACT_AMOUNT) {
            return Err(SessionError::InvalidParameters(
                "amount exceeds 56-bit compact limit",
            ));
        }
        Ok(Self {
            chain_id,
            shard_id,
            epoch,
            batch_seq,
            senders,
            recipients,
            amounts,
        })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.senders.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.senders.is_empty()
    }

    /// Exact raw tx payload wire size (`16 * len` bytes).
    #[inline]
    pub fn payload_wire_bytes(&self) -> usize {
        self.len() * IMPLICIT_SEQ_TX_WIRE_BYTES
    }

    /// Validate that all three SoA vectors have identical non-empty lengths (L-05).
    pub fn validate_lengths(&self) -> Result<(), SessionError> {
        if self.senders.is_empty()
            || self.senders.len() != self.recipients.len()
            || self.senders.len() != self.amounts.len()
        {
            return Err(SessionError::InvalidParameters(
                "SoA arrays must be non-empty and identical length",
            ));
        }
        Ok(())
    }

    /// Checked deterministic ordered payload digest rejecting mismatched or empty SoA vectors (L-05).
    pub fn try_ordered_payload_digest(&self) -> Result<[u8; 32], SessionError> {
        self.validate_lengths()?;
        Ok(self.ordered_payload_digest())
    }

    /// Deterministic ordered payload digest committing the exact SoA arrays BEFORE deriving `gamma`.
    /// Never panics even if public `Vec` fields were mutated to mismatched lengths (L-05).
    pub fn ordered_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        if self.senders.len() == self.recipients.len() && self.senders.len() == self.amounts.len() {
            h.update(b"VRNM_SOA_PAYLOAD_V1");
            h.update(&(self.senders.len() as u64).to_be_bytes());
            for i in 0..self.senders.len() {
                h.update(&self.senders[i].to_le_bytes());
                h.update(&self.recipients[i].to_le_bytes());
                h.update(&self.amounts[i].to_le_bytes());
            }
        } else {
            h.update(b"VRNM_SOA_PAYLOAD_MISMATCH_V1");
            h.update(&(self.senders.len() as u64).to_be_bytes());
            for &s in &self.senders {
                h.update(&s.to_le_bytes());
            }
            h.update(&(self.recipients.len() as u64).to_be_bytes());
            for &r in &self.recipients {
                h.update(&r.to_le_bytes());
            }
            h.update(&(self.amounts.len() as u64).to_be_bytes());
            for &a in &self.amounts {
                h.update(&a.to_le_bytes());
            }
        }
        h.finalize()
    }

    /// Derive post-commit non-zero batch folding challenge `gamma in F_(2^127 - 1)*` (`0 -> 1`),
    /// bound to `(chain_id, shard_id, epoch, batch_seq, ordered_payload_digest)`.
    pub fn derive_post_commit_gamma(&self) -> u128 {
        derive_batch_gamma(
            self.chain_id,
            self.shard_id,
            self.epoch,
            self.batch_seq,
            &self.ordered_payload_digest(),
        )
    }

    /// Derive canonical `(w0, w1)` limbs for every tx in deterministic order using each sender's
    /// implicit monotonic `page_id = last_page[sender] + 1` (without mutating the caller's map).
    /// Returns `Err` if SoA array lengths mismatch (L-05) or any `amounts[i] > MAX_COMPACT_AMOUNT` (L-07).
    pub fn derive_implicit_limbs(
        &self,
        initial_last_pages: &BTreeMap<u32, u64>,
    ) -> Result<Vec<(u128, u128)>, SessionError> {
        if self.senders.len() != self.recipients.len() || self.senders.len() != self.amounts.len() {
            return Err(SessionError::InvalidParameters(
                "SoA arrays must have identical length",
            ));
        }
        let mut cursor = initial_last_pages.clone();
        let mut out = Vec::with_capacity(self.senders.len());
        for i in 0..self.senders.len() {
            if self.amounts[i] > MAX_COMPACT_AMOUNT {
                return Err(SessionError::InvalidParameters(
                    "amount exceeds 56-bit compact limit",
                ));
            }
            let sender = self.senders[i];
            let next_page = cursor
                .get(&sender)
                .copied()
                .unwrap_or(0)
                .checked_add(1)
                .ok_or(SessionError::InvalidParameters("implicit page_id overflow"))?;
            cursor.insert(sender, next_page);
            let w0 = (sender as u128)
                | ((self.recipients[i] as u128) << 32)
                | ((self.amounts[i] as u128) << 64);
            let w1 = next_page as u128; // < 2^64 < PRIME_P
            out.push((w0, w1));
        }
        Ok(out)
    }
}

/// Derive canonical non-zero post-commit folding challenge `gamma in F_(2^127 - 1)*` (`0 -> 1`).
pub fn derive_batch_gamma(
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
    batch_seq: u64,
    ordered_payload_digest: &[u8; 32],
) -> u128 {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_FOLD_GAMMA_V1");
    h.update(&chain_id.to_be_bytes());
    h.update(&shard_id.to_be_bytes());
    h.update(&epoch.to_be_bytes());
    h.update(&batch_seq.to_be_bytes());
    h.update(ordered_payload_digest);
    let digest = h.finalize();
    let raw = u128::from_le_bytes(digest[..16].try_into().unwrap()) & PRIME_P;
    if raw == 0 || raw == PRIME_P { 1 } else { raw }
}

// ============================================================================
// 4. Mode A - Stride-8 Poly-CW Folded Batch Auth (Zero Degree Blowup, Pure-IT)
// ============================================================================

/// Evaluate length-bound universal polynomial hash over `limbs` using an 8-lane Stride-8 Horner loop:
/// `(limbs.len() as u128 + 1) * r^{n+1} + sum_{k=0}^{n-1} limbs[k] * r^{k+1} mod P`.
///
/// The non-zero highest-degree length terminator `(n + 1) * r^{n+1}` eliminates trailing-zero
/// transaction injection malleability (H-11).
pub fn poly_cw_stride8_eval(limbs: &[u128], r: u128) -> u128 {
    let n = limbs.len();
    // Precompute r^1 .. r^8 (mod PRIME_P).
    let mut r_pows = [0u128; 8];
    r_pows[0] = r;
    for k in 1..8 {
        r_pows[k] = mul_mod(r_pows[k - 1], r);
    }
    let r8 = r_pows[7];

    // Append a non-zero length sentinel `(n + 1)` at index `n` (so virtual length is `n + 1`).
    let total_len = n + 1;
    let full_chunks = total_len / 8;
    let rem = total_len % 8;
    let get_limb = |idx: usize| -> u128 {
        if idx < n {
            limbs[idx]
        } else {
            (n as u128) + 1
        }
    };

    let mut acc = [0u128; 8];
    for j in 0..rem {
        acc[j] = get_limb(full_chunks * 8 + j);
    }
    for chunk_idx in (0..full_chunks).rev() {
        let base = chunk_idx * 8;
        for j in 0..8 {
            acc[j] = add_mod(mul_mod(acc[j], r8), get_limb(base + j));
        }
    }

    let mut total = 0u128;
    for j in 0..8 {
        if acc[j] != 0 {
            total = add_mod(total, mul_mod(acc[j], r_pows[j]));
        }
    }
    total
}

/// Strictly single-use context key preventing pad reuse across chains, shards, epochs, batches,
/// or pages (C-09).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModeAPadContext {
    pub chain_id: u64,
    pub sender_idx: u32,
    pub shard_id: u16,
    pub epoch: u64,
    pub batch_seq: u64,
    pub start_page: u64,
}

/// Move-only one-time pairwise scalar `(r_{u,h}, s_{u,batch,h})` key share for verifier `h` in
/// Mode A (`#46`/`#50`, `HIGH-11`).
///
/// Intentionally does NOT implement `Clone` or `Copy` and is consumed by value in
/// [`mode_a_sign_sender_burst`] (then volatile-zeroized on `Drop`) so a single-use `s_batch`
/// pad can NEVER be reused across two batches!
pub struct ModeAPairwiseKey {
    pub verifier_idx: usize,
    pub r: u128,
    pub s_batch: u128,
}

impl Drop for ModeAPairwiseKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s_batch);
    }
}

impl fmt::Debug for ModeAPairwiseKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ModeAPairwiseKey")
            .field("verifier_idx", &self.verifier_idx)
            .field("secrets", &"<redacted>")
            .finish()
    }
}

/// Per-sender Mode A burst authenticator tag vector (`16 * N` bytes across `N` validators).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModeASenderBurstAuth {
    pub ctx: ModeAPadContext,
    /// Per-verifier tag `t_{u,h} = s_{u,batch,h} + PolyCW(limbs_u, r_{u,h}) mod P`.
    pub verifier_tags: Vec<u128>,
}

/// Folded Mode A batch proof across ALL senders in a batch (`16 * N` bytes TOTAL, zero degree blowup!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModeAFoldedBatchProof {
    pub chain_id: u64,
    pub shard_id: u16,
    pub epoch: u64,
    pub batch_seq: u64,
    pub gamma: u128,
    /// `folded_tags[h] = sum_u gamma^u * t_{u,h} mod P` (`16 * N` bytes total!).
    pub folded_tags: Vec<u128>,
}

impl ModeAFoldedBatchProof {
    /// Exact wire byte size of the folded batch proof (`16 * N` bytes for the verifier vector).
    #[inline]
    pub fn vector_wire_bytes(&self) -> usize {
        self.folded_tags.len() * 16
    }
}

/// Deterministic ordered payload digest committing the exact Mode A sender bursts BEFORE
/// deriving post-commit `gamma` (closing H-01: never trust an unverified caller-supplied digest!).
pub fn mode_a_bursts_payload_digest(
    ordered_sender_bursts: &[(ModeAPadContext, Vec<(u128, u128)>)],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_MODE_A_BURSTS_V2");
    h.update(&(ordered_sender_bursts.len() as u64).to_be_bytes());
    for (ctx, tx_limbs) in ordered_sender_bursts {
        h.update(&ctx.chain_id.to_be_bytes());
        h.update(&ctx.sender_idx.to_be_bytes());
        h.update(&ctx.shard_id.to_be_bytes());
        h.update(&ctx.epoch.to_be_bytes());
        h.update(&ctx.batch_seq.to_be_bytes());
        h.update(&ctx.start_page.to_be_bytes());
        h.update(&(tx_limbs.len() as u64).to_be_bytes());
        for &(w0, w1) in tx_limbs {
            h.update(&w0.to_le_bytes());
            h.update(&w1.to_le_bytes());
        }
    }
    h.finalize()
}

/// Sign one sender's burst of `(w0, w1)` limbs for `N` verifiers using Mode A Stride-8 Poly-CW,
/// enforcing `sender_idx` and `start_page` continuity on every limb (closing H-01), consuming
/// `verifier_keys` by value so single-use `s_batch` pads are zeroized on exit (`HIGH-11`), and
/// rejecting degenerate/non-canonical `(r, s_batch)` or misordered `verifier_idx` (`MED-7`).
pub fn mode_a_sign_sender_burst(
    ctx: ModeAPadContext,
    tx_limbs: &[(u128, u128)],
    verifier_keys: Vec<ModeAPairwiseKey>,
) -> Result<ModeASenderBurstAuth, SessionError> {
    if verifier_keys.is_empty() || tx_limbs.is_empty() {
        return Err(SessionError::InvalidParameters(
            "mode_a_sign_sender_burst requires non-empty txs and verifier_keys",
        ));
    }
    let mut flat = Vec::with_capacity(tx_limbs.len() * 2);
    for (offset, &(w0, w1)) in tx_limbs.iter().enumerate() {
        if w0 >= PRIME_P || w1 >= PRIME_P {
            return Err(SessionError::InvalidParameters(
                "non-canonical Mode A tx limb >= PRIME_P",
            ));
        }
        let limb_sender = (w0 & 0xFFFF_FFFF) as u32;
        if limb_sender != ctx.sender_idx {
            return Err(SessionError::InvalidParameters(
                "Mode A limb sender_idx does not match ModeAPadContext.sender_idx",
            ));
        }
        let expected_page = ctx
            .start_page
            .checked_add(offset as u64)
            .ok_or(SessionError::InvalidParameters("Mode A start_page overflow"))?;
        if w1 != expected_page as u128 {
            return Err(SessionError::ImplicitSeqMismatch {
                sender: ctx.sender_idx,
                expected: expected_page,
                got: w1 as u64,
            });
        }
        flat.push(w0);
        flat.push(w1);
    }
    // MED-7: Validate every verifier key BEFORE evaluating tags: contiguous unique
    // `verifier_idx == idx`, non-zero canonical `0 < r < PRIME_P`, and canonical `s_batch < PRIME_P`.
    for (idx, vk) in verifier_keys.iter().enumerate() {
        if vk.verifier_idx != idx {
            return Err(SessionError::InvalidParameters(
                "MED-7: ModeAPairwiseKey verifier_idx must be contiguous 0..N without duplicates or reordering",
            ));
        }
        if vk.r == 0 || vk.r >= PRIME_P {
            return Err(SessionError::InvalidParameters(
                "MED-7: ModeAPairwiseKey r must satisfy 0 < r < PRIME_P",
            ));
        }
        if vk.s_batch >= PRIME_P {
            return Err(SessionError::InvalidParameters(
                "MED-7: ModeAPairwiseKey s_batch must satisfy s_batch < PRIME_P",
            ));
        }
    }
    let mut verifier_tags = Vec::with_capacity(verifier_keys.len());
    for vk in verifier_keys {
        let poly = poly_cw_stride8_eval(&flat, vk.r);
        verifier_tags.push(add_mod(poly, vk.s_batch));
        // `vk` drops immediately here, volatile-zeroizing `r` and `s_batch` (HIGH-11).
    }
    Ok(ModeASenderBurstAuth { ctx, verifier_tags })
}

/// Fold `M` sender burst authenticators under post-commit `gamma` into ONE `16 * N` byte vector
/// `[T_0 .. T_{N-1}]` (`T_h = sum_{u=0}^{M-1} gamma^u * t_{u,h} mod P`).
pub fn mode_a_fold_batch(
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
    batch_seq: u64,
    gamma: u128,
    sender_bursts: &[ModeASenderBurstAuth],
) -> Result<ModeAFoldedBatchProof, SessionError> {
    if sender_bursts.is_empty() || gamma == 0 || gamma >= PRIME_P {
        return Err(SessionError::InvalidParameters(
            "invalid sender_bursts or non-canonical gamma",
        ));
    }
    let n = sender_bursts[0].verifier_tags.len();
    if n == 0 || sender_bursts.iter().any(|b| b.verifier_tags.len() != n) {
        return Err(SessionError::InvalidParameters(
            "mismatched verifier tag vector lengths",
        ));
    }
    let mut folded_tags = vec![0u128; n];
    // H-12: Align Mode A folding powers to `gamma^1 .. gamma^n` matching Mode B and bisection.
    let mut g_pow = gamma;
    for burst in sender_bursts {
        for h in 0..n {
            folded_tags[h] = add_mod(folded_tags[h], mul_mod(g_pow, burst.verifier_tags[h]));
        }
        g_pow = mul_mod(g_pow, gamma);
    }
    Ok(ModeAFoldedBatchProof {
        chain_id,
        shard_id,
        epoch,
        batch_seq,
        gamma,
        folded_tags,
    })
}

/// Honest verifier `h`'s local Mode A store holding ONLY its own pairwise `(r_{u,h}, s_{u,batch,h})`
/// keys with strictly single-use pad burning.
#[derive(Debug)]
pub struct ModeAVerifierState {
    pub verifier_idx: usize,
    active_keys: BTreeMap<ModeAPadContext, (u128, u128)>,
    burned_contexts: BTreeSet<ModeAPadContext>,
}

impl Drop for ModeAVerifierState {
    fn drop(&mut self) {
        for (r, s) in self.active_keys.values_mut() {
            zeroize_u128(r);
            zeroize_u128(s);
        }
        self.active_keys.clear();
    }
}

impl ModeAVerifierState {
    pub fn new(verifier_idx: usize) -> Self {
        Self {
            verifier_idx,
            active_keys: BTreeMap::new(),
            burned_contexts: BTreeSet::new(),
        }
    }

    pub fn install_key(
        &mut self,
        ctx: ModeAPadContext,
        r: u128,
        s_batch: u128,
    ) -> Result<(), SessionError> {
        if r == 0 || r >= PRIME_P || s_batch >= PRIME_P {
            return Err(SessionError::InvalidParameters(
                "Mode A key must satisfy 0 < r < PRIME_P and s_batch < PRIME_P",
            ));
        }
        // H-01: Reject BOTH burned contexts AND duplicate unburned keys so active pads can never
        // be silently overwritten.
        if self.burned_contexts.contains(&ctx) || self.active_keys.contains_key(&ctx) {
            return Err(SessionError::PadAlreadyBurned);
        }
        self.active_keys.insert(ctx, (r, s_batch));
        Ok(())
    }

    /// Private inner verifier called strictly through [`Self::verify_and_burn_folded_bound`] so
    /// untrusted caller-supplied `gamma` is NEVER trusted (closing C-09).
    ///
    /// Enforces `chain_id`, `sender_idx` uniqueness per folded batch (eliminating same-sender
    /// linear cancellation forgery), `start_page` sequence continuity, canonical limbs/tags, and
    /// atomic burning of every consumed one-time `s_{u,batch,h}` pad.
    fn verify_and_burn_folded_inner(
        &mut self,
        proof: &ModeAFoldedBatchProof,
        ordered_sender_bursts: &[(ModeAPadContext, Vec<(u128, u128)>)],
    ) -> Result<(), SessionError> {
        if proof.gamma == 0 || proof.gamma >= PRIME_P {
            return Err(SessionError::InvalidParameters(
                "Mode A proof.gamma must satisfy 1 <= gamma < PRIME_P",
            ));
        }
        if self.verifier_idx >= proof.folded_tags.len() || ordered_sender_bursts.is_empty() {
            return Err(SessionError::InvalidParameters(
                "verifier_idx out of bounds or empty bursts",
            ));
        }
        if proof.folded_tags[self.verifier_idx] >= PRIME_P {
            return Err(SessionError::InvalidParameters(
                "non-canonical folded tag >= PRIME_P",
            ));
        }
        let mut expected = 0u128;
        // H-12: Match Mode A `gamma^1 .. gamma^n` folding weights.
        let mut g_pow = proof.gamma;
        let mut seen = BTreeSet::new();
        let mut seen_senders = BTreeSet::new();

        for (ctx, tx_limbs) in ordered_sender_bursts {
            if tx_limbs.is_empty() {
                return Err(SessionError::InvalidParameters(
                    "Mode A sender burst cannot be empty",
                ));
            }
            if !seen.insert(*ctx) || self.burned_contexts.contains(ctx) {
                return Err(SessionError::PadAlreadyBurned);
            }
            // C-09: Strictly at most ONE burst per `sender_idx` per folded batch so an untrusted
            // proposer can NEVER cancel `+Delta` and `-gamma^-1 * Delta` under the same `r_{u,h}`!
            if !seen_senders.insert(ctx.sender_idx) {
                return Err(SessionError::InvalidParameters(
                    "duplicate sender_idx in Mode A folded batch (linear cancellation blocked)",
                ));
            }
            if ctx.chain_id != proof.chain_id {
                return Err(SessionError::ChainIdMismatch {
                    expected: proof.chain_id,
                    got: ctx.chain_id,
                });
            }
            if ctx.shard_id != proof.shard_id
                || ctx.epoch != proof.epoch
                || ctx.batch_seq != proof.batch_seq
            {
                return Err(SessionError::ShardMismatch {
                    expected: proof.shard_id,
                    got: ctx.shard_id,
                });
            }
            let &(r, s_batch) = self
                .active_keys
                .get(ctx)
                .ok_or(SessionError::MissingVerifierKey)?;
            let mut flat = Vec::with_capacity(tx_limbs.len() * 2);
            for (offset, &(w0, w1)) in tx_limbs.iter().enumerate() {
                if w0 >= PRIME_P || w1 >= PRIME_P {
                    return Err(SessionError::InvalidParameters(
                        "non-canonical Mode A tx limb >= PRIME_P",
                    ));
                }
                // H-01: Bind `sender_idx` (low 32 bits of w0) strictly to `ctx.sender_idx`
                // to prevent cross-sender impersonation!
                let limb_sender = (w0 & 0xFFFF_FFFF) as u32;
                if limb_sender != ctx.sender_idx {
                    return Err(SessionError::InvalidParameters(
                        "Mode A limb sender_idx does not match ModeAPadContext.sender_idx",
                    ));
                }
                // H-01: Bind `w1` strictly to monotonic `ctx.start_page + offset`!
                let expected_page = ctx
                    .start_page
                    .checked_add(offset as u64)
                    .ok_or(SessionError::InvalidParameters("Mode A start_page overflow"))?;
                if w1 != expected_page as u128 {
                    return Err(SessionError::ImplicitSeqMismatch {
                        sender: ctx.sender_idx,
                        expected: expected_page,
                        got: w1 as u64,
                    });
                }
                flat.push(w0);
                flat.push(w1);
            }
            let poly = poly_cw_stride8_eval(&flat, r);
            let tag_u = add_mod(poly, s_batch);
            expected = add_mod(expected, mul_mod(g_pow, tag_u));
            g_pow = mul_mod(g_pow, proof.gamma);
        }

        if !ct_eq_u128(expected, proof.folded_tags[self.verifier_idx]) {
            return Err(SessionError::BatchAuthFailed {
                verifier_idx: self.verifier_idx,
            });
        }

        // Verified! Permanently burn & zeroize every consumed one-time batch pad.
        for (ctx, _) in ordered_sender_bursts {
            if let Some((mut r, mut s)) = self.active_keys.remove(ctx) {
                zeroize_u128(&mut r);
                zeroize_u128(&mut s);
            }
            self.burned_contexts.insert(*ctx);
        }
        Ok(())
    }

    /// Verify a folded Mode A batch proof while enforcing `chain_id`, unique `sender_idx` per
    /// batch, and exact post-commit Fiat-Shamir `gamma == derive_batch_gamma(...)` derived DIRECTLY
    /// from `ordered_sender_bursts` (closing C-09, C-16 & H-01).
    pub fn verify_and_burn_folded_bound(
        &mut self,
        expected_chain_id: u64,
        proof: &ModeAFoldedBatchProof,
        ordered_sender_bursts: &[(ModeAPadContext, Vec<(u128, u128)>)],
    ) -> Result<(), SessionError> {
        if proof.chain_id != expected_chain_id {
            return Err(SessionError::ChainIdMismatch {
                expected: expected_chain_id,
                got: proof.chain_id,
            });
        }
        let derived_digest = mode_a_bursts_payload_digest(ordered_sender_bursts);
        let expected_gamma = derive_batch_gamma(
            proof.chain_id,
            proof.shard_id,
            proof.epoch,
            proof.batch_seq,
            &derived_digest,
        );
        if !ct_eq_u128(proof.gamma, expected_gamma) {
            return Err(SessionError::InvalidParameters(
                "Mode A proof.gamma does not match committed batch payload digest",
            ));
        }
        self.verify_and_burn_folded_inner(proof, ordered_sender_bursts)
    }
}

// ============================================================================
// 5. Mode B - Transferable Linear Folded Multireceiver USS (Exact Degree N-1)
// ============================================================================

/// Evaluate polynomial `coeffs[0] + coeffs[1]*x + ... + coeffs[d]*x^d (mod PRIME_P)` via Horner.
#[inline]
pub fn eval_poly_f127(coeffs: &[u128], x: u128) -> u128 {
    let mut acc = 0u128;
    for &c in coeffs.iter().rev() {
        acc = add_mod(mul_mod(acc, x), c);
    }
    acc
}

/// Strictly injective Pure-IT encoding of Mode B execution context `(chain_id, shard_id, epoch)`
/// into two canonical `F_(2^127 - 1)` field limbs (`M-02`, zero computational hashing, P=NP-proof):
/// - `w_ctx0 = chain_id | (shard_id << 64)` (`80` bits `< 2^120 < PRIME_P`)
/// - `w_ctx1 = epoch` (`64` bits `< 2^120 < PRIME_P`)
#[inline]
pub const fn encode_mode_b_context_limbs(
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
) -> (u128, u128) {
    let w_ctx0 = (chain_id as u128) | ((shard_id as u128) << 64);
    let w_ctx1 = epoch as u128;
    (w_ctx0, w_ctx1)
}

/// Strictly linear, move-only single-use degree-`(N - 1)` multireceiver USS signing slot for one
/// fast-path tx (`A_0(X)..A_4(X)` over `F_(2^127 - 1)`).
///
/// Omits `Clone`/`Copy` so Rust ownership statically prevents two-time slot reuse (C-16),
/// and injectively binds `(chain_id, shard_id)` via `A_3(X)` and `epoch` via `A_4(X)` into every
/// individual signature with zero hashing (`M-02`). Survives `N - 1` of `N` colluding validators
/// even if `P = NP`!
pub struct LinearUssSlot {
    pub slot_id: u64,
    pub num_verifiers: usize,
    a0: Vec<u128>,
    a1: Vec<u128>,
    a2: Vec<u128>,
    a3: Vec<u128>,
    a4: Vec<u128>,
}

impl Drop for LinearUssSlot {
    fn drop(&mut self) {
        for c in self
            .a0
            .iter_mut()
            .chain(self.a1.iter_mut())
            .chain(self.a2.iter_mut())
            .chain(self.a3.iter_mut())
            .chain(self.a4.iter_mut())
        {
            zeroize_u128(c);
        }
    }
}

impl fmt::Debug for LinearUssSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LinearUssSlot")
            .field("slot_id", &self.slot_id)
            .field("num_verifiers", &self.num_verifiers)
            .field("polynomials", &"<redacted>")
            .finish()
    }
}

/// Honest verifier `h`'s private scalar evaluation tuple
/// `(A_0(v_h), A_1(v_h), A_2(v_h), A_3(v_h), A_4(v_h))` at `v_h = (h + 1) as u128` for one
/// [`LinearUssSlot`], explicitly bound to `sender_idx` and injective context limbs `A_3, A_4` (`M-02`).
#[derive(Clone)]
pub struct LinearUssVerifierEval {
    pub sender_idx: u32,
    pub slot_id: u64,
    pub verifier_x: u64,
    pub a0_eval: u128,
    pub a1_eval: u128,
    pub a2_eval: u128,
    pub a3_eval: u128,
    pub a4_eval: u128,
}

impl Drop for LinearUssVerifierEval {
    fn drop(&mut self) {
        zeroize_u128(&mut self.a0_eval);
        zeroize_u128(&mut self.a1_eval);
        zeroize_u128(&mut self.a2_eval);
        zeroize_u128(&mut self.a3_eval);
        zeroize_u128(&mut self.a4_eval);
    }
}

impl fmt::Debug for LinearUssVerifierEval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LinearUssVerifierEval")
            .field("sender_idx", &self.sender_idx)
            .field("slot_id", &self.slot_id)
            .field("verifier_x", &self.verifier_x)
            .field("evals", &"<redacted>")
            .finish()
    }
}

impl LinearUssSlot {
    /// Generate a fresh random degree-`(num_verifiers - 1)` linear USS slot (`N >= 2`).
    pub fn generate(slot_id: u64, num_verifiers: usize) -> Result<Self, SessionError> {
        if num_verifiers < 2 {
            return Err(SessionError::InvalidParameters(
                "LinearUssSlot requires num_verifiers >= 2",
            ));
        }
        let rand_poly = |len: usize| -> Vec<u128> {
            let mut p = Vec::with_capacity(len);
            for i in 0..len {
                let c = if i + 1 == len {
                    random_nonzero_field_elem()
                } else {
                    random_field_elem()
                };
                p.push(c);
            }
            p
        };
        Ok(Self {
            slot_id,
            num_verifiers,
            a0: rand_poly(num_verifiers),
            a1: rand_poly(num_verifiers),
            a2: rand_poly(num_verifiers),
            a3: rand_poly(num_verifiers),
            a4: rand_poly(num_verifiers),
        })
    }

    /// Derive verifier `verifier_idx`'s independent evaluation tuple at `x = verifier_idx + 1`,
    /// bound to `sender_idx` (closing M-05 / H-02 / M-02).
    pub fn derive_verifier_eval_for_sender(
        &self,
        verifier_idx: usize,
        sender_idx: u32,
    ) -> Result<LinearUssVerifierEval, SessionError> {
        if verifier_idx >= self.num_verifiers {
            return Err(SessionError::InvalidParameters("verifier_idx out of bounds"));
        }
        let vx = (verifier_idx as u64) + 1;
        let x = vx as u128;
        Ok(LinearUssVerifierEval {
            sender_idx,
            slot_id: self.slot_id,
            verifier_x: vx,
            a0_eval: eval_poly_f127(&self.a0, x),
            a1_eval: eval_poly_f127(&self.a1, x),
            a2_eval: eval_poly_f127(&self.a2, x),
            a3_eval: eval_poly_f127(&self.a3, x),
            a4_eval: eval_poly_f127(&self.a4, x),
        })
    }

    /// Derive verifier `verifier_idx`'s evaluation tuple for `sender_idx = 0`.
    pub fn derive_verifier_eval(
        &self,
        verifier_idx: usize,
    ) -> Result<LinearUssVerifierEval, SessionError> {
        self.derive_verifier_eval_for_sender(verifier_idx, 0)
    }

    /// Compute the exact degree-`(N - 1)` context-bound linear signature polynomial
    /// `sigma(X) = A_0(X) + w0 * A_1(X) + w1 * A_2(X) + w_ctx0 * A_3(X) + w_ctx1 * A_4(X) mod P`
    /// where `(w_ctx0, w_ctx1) = encode_mode_b_context_limbs(chain_id, shard_id, epoch)` and
    /// consume this one-time slot (`M-02` zero-hash Pure-IT binding).
    pub fn sign_and_consume(
        self,
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        w0: u128,
        w1: u128,
    ) -> Result<Vec<u128>, SessionError> {
        if w0 >= PRIME_P || w1 >= PRIME_P {
            return Err(SessionError::InvalidParameters("non-canonical limb >= PRIME_P"));
        }
        let (w_ctx0, w_ctx1) = encode_mode_b_context_limbs(chain_id, shard_id, epoch);
        let mut sig = Vec::with_capacity(self.num_verifiers);
        for d in 0..self.num_verifiers {
            let term0 = add_mod(
                add_mod(self.a0[d], mul_mod(w0, self.a1[d])),
                add_mod(mul_mod(w1, self.a2[d]), mul_mod(w_ctx0, self.a3[d])),
            );
            let term = add_mod(term0, mul_mod(w_ctx1, self.a4[d]));
            sig.push(term);
        }
        Ok(sig)
    }
}

/// Mode B folded batch USS polynomial `Sigma_batch(X) = sum_{i=0}^{B-1} gamma^(i+1) * sigma_i(X) mod P`
/// with exact degree `N - 1` (`16 * N` bytes TOTAL for an entire batch of `16,384` txs!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModeBFoldedUssProof {
    pub num_verifiers: usize,
    pub batch_len: usize,
    pub gamma: u128,
    /// Exact `num_verifiers` polynomial coefficients (`16 * N` bytes total!).
    pub sigma_batch_coeffs: Vec<u128>,
}

impl ModeBFoldedUssProof {
    /// Exact wire byte size of the folded degree-`(N - 1)` batch polynomial (`16 * N` bytes).
    #[inline]
    pub fn poly_wire_bytes(&self) -> usize {
        self.sigma_batch_coeffs.len() * 16
    }

    /// Fold `B` individual degree-`(N - 1)` USS signatures into ONE degree-`(N - 1)` polynomial,
    /// starting the challenge weight at `gamma^1` (`sum_{i=0}^{B-1} gamma^{i+1} * sigma_i(X)`)
    /// so even a 1-tx batch (`B = 1`) cryptographically binds `gamma` (closing H-02).
    pub fn fold_signatures(
        num_verifiers: usize,
        gamma: u128,
        individual_sigs: &[Vec<u128>],
    ) -> Result<Self, SessionError> {
        if individual_sigs.is_empty() || num_verifiers < 2 || gamma == 0 || gamma >= PRIME_P {
            return Err(SessionError::InvalidParameters(
                "invalid Mode B fold parameters",
            ));
        }
        let mut coeffs = vec![0u128; num_verifiers];
        let mut g_pow = gamma;
        for sig in individual_sigs {
            if sig.len() != num_verifiers {
                return Err(SessionError::InvalidParameters(
                    "individual USS signature degree mismatch",
                ));
            }
            for d in 0..num_verifiers {
                coeffs[d] = add_mod(coeffs[d], mul_mod(g_pow, sig[d]));
            }
            g_pow = mul_mod(g_pow, gamma);
        }
        Ok(Self {
            num_verifiers,
            batch_len: individual_sigs.len(),
            gamma,
            sigma_batch_coeffs: coeffs,
        })
    }

    /// H-02: Compute the canonical post-commit Mode B batch folding challenge `gamma in F_p*`
    /// cryptographically binding `(chain_id, shard_id, epoch, batch_seq)` and the ordered batch
    /// transactions `(sender_idx, slot_id, w0, w1)`. Prevents batch-reordering (`gamma' = gamma^-1`)
    /// forgeries by untrusted proposers!
    pub fn compute_bound_batch_gamma(
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        batch_seq: u64,
        tx_limbs: &[(u128, u128)],
        slot_bindings: &[(u32, u64)],
    ) -> Result<u128, SessionError> {
        if tx_limbs.is_empty() || tx_limbs.len() != slot_bindings.len() {
            return Err(SessionError::InvalidParameters(
                "Mode B batch gamma requires non-empty aligned tx_limbs and slot_bindings",
            ));
        }
        let mut h = Sha3_256::new();
        h.update(b"VRNM_MODE_B_BATCH_GAMMA_V2");
        h.update(&chain_id.to_be_bytes());
        h.update(&shard_id.to_be_bytes());
        h.update(&epoch.to_be_bytes());
        h.update(&batch_seq.to_be_bytes());
        h.update(&(tx_limbs.len() as u64).to_be_bytes());
        for (&(w0, w1), &(sender_idx, slot_id)) in tx_limbs.iter().zip(slot_bindings.iter()) {
            h.update(&sender_idx.to_be_bytes());
            h.update(&slot_id.to_be_bytes());
            h.update(&w0.to_be_bytes());
            h.update(&w1.to_be_bytes());
        }
        let digest = h.finalize();
        Ok(derive_batch_gamma(chain_id, shard_id, epoch, batch_seq, &digest))
    }

    /// Internal verifier evaluation check (private, H-02: callers MUST go through
    /// [`Self::verify_on_verifier_context_bound`] so both `gamma` AND per-tx
    /// `(chain_id, shard_id, epoch)` context limbs are enforced!).
    #[allow(clippy::too_many_arguments)]
    fn verify_on_verifier(
        &self,
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        verifier_x: u64,
        tx_limbs: &[(u128, u128)],
        verifier_evals: &[LinearUssVerifierEval],
    ) -> Result<(), SessionError> {
        if self.gamma == 0 || self.gamma >= PRIME_P {
            return Err(SessionError::InvalidParameters(
                "Mode B gamma must satisfy 1 <= gamma < PRIME_P",
            ));
        }
        if self.batch_len == 0
            || self.num_verifiers < 2
            || self.sigma_batch_coeffs.len() != self.num_verifiers
        {
            return Err(SessionError::InvalidParameters(
                "Mode B batch_len or polynomial degree invalid",
            ));
        }
        if verifier_x == 0
            || (verifier_x as usize) > self.num_verifiers
            || tx_limbs.len() != self.batch_len
            || verifier_evals.len() != self.batch_len
        {
            return Err(SessionError::InvalidParameters(
                "Mode B verifier input length or verifier_x out of bounds",
            ));
        }
        for &c in &self.sigma_batch_coeffs {
            if c >= PRIME_P {
                return Err(SessionError::InvalidParameters(
                    "non-canonical Mode B sigma_batch coefficient >= PRIME_P",
                ));
            }
        }
        let (w_ctx0, w_ctx1) = encode_mode_b_context_limbs(chain_id, shard_id, epoch);
        let lhs = eval_poly_f127(&self.sigma_batch_coeffs, verifier_x as u128);
        let mut rhs = 0u128;
        let mut g_pow = self.gamma;
        // M-05: Key seen slots by `(sender_idx, slot_id)` and bind `w0` sender to `ev.sender_idx`.
        let mut seen_slots: BTreeSet<(u32, u64)> = BTreeSet::new();
        for i in 0..self.batch_len {
            let ev = &verifier_evals[i];
            if ev.verifier_x != verifier_x {
                return Err(SessionError::InvalidParameters(
                    "verifier_x mismatch in LinearUssVerifierEval",
                ));
            }
            let (w0, w1) = tx_limbs[i];
            if w0 >= PRIME_P || w1 >= PRIME_P {
                return Err(SessionError::InvalidParameters(
                    "non-canonical Mode B tx limb >= PRIME_P",
                ));
            }
            if (w0 & 0xFFFF_FFFF) as u32 != ev.sender_idx {
                return Err(SessionError::InvalidParameters(
                    "tx limb sender_idx does not match LinearUssVerifierEval.sender_idx",
                ));
            }
            if !seen_slots.insert((ev.sender_idx, ev.slot_id)) {
                return Err(SessionError::PadAlreadyBurned);
            }
            if ev.a0_eval >= PRIME_P
                || ev.a1_eval >= PRIME_P
                || ev.a2_eval >= PRIME_P
                || ev.a3_eval >= PRIME_P
                || ev.a4_eval >= PRIME_P
            {
                return Err(SessionError::InvalidParameters(
                    "non-canonical Mode B verifier evaluation >= PRIME_P",
                ));
            }
            let expected_0 = add_mod(
                add_mod(ev.a0_eval, mul_mod(w0, ev.a1_eval)),
                add_mod(mul_mod(w1, ev.a2_eval), mul_mod(w_ctx0, ev.a3_eval)),
            );
            let expected_i = add_mod(expected_0, mul_mod(w_ctx1, ev.a4_eval));
            rhs = add_mod(rhs, mul_mod(g_pow, expected_i));
            g_pow = mul_mod(g_pow, self.gamma);
        }
        if !ct_eq_u128(lhs, rhs) {
            return Err(SessionError::BatchAuthFailed {
                verifier_idx: (verifier_x - 1) as usize,
            });
        }
        Ok(())
    }

    /// Private bound verifier enforcing exact post-commit Fiat-Shamir `gamma` binding (H-02).
    #[allow(clippy::too_many_arguments)]
    fn verify_on_verifier_bound(
        &self,
        expected_gamma: u128,
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        verifier_x: u64,
        tx_limbs: &[(u128, u128)],
        verifier_evals: &[LinearUssVerifierEval],
    ) -> Result<(), SessionError> {
        if expected_gamma == 0 || expected_gamma >= PRIME_P || !ct_eq_u128(self.gamma, expected_gamma) {
            return Err(SessionError::InvalidParameters(
                "Mode B proof.gamma does not match committed batch challenge",
            ));
        }
        self.verify_on_verifier(chain_id, shard_id, epoch, verifier_x, tx_limbs, verifier_evals)
    }

    /// H-02: Verify Mode B folded proof while independently recomputing `expected_gamma` directly
    /// from `(chain_id, shard_id, epoch, batch_seq, tx_limbs, verifier_evals)` AND verifying
    /// every individual signature's `(chain_id, shard_id, epoch)` context limb `A_3(X)`.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_on_verifier_context_bound(
        &self,
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        batch_seq: u64,
        verifier_x: u64,
        tx_limbs: &[(u128, u128)],
        verifier_evals: &[LinearUssVerifierEval],
    ) -> Result<(), SessionError> {
        let slot_bindings: Vec<(u32, u64)> = verifier_evals
            .iter()
            .map(|ev| (ev.sender_idx, ev.slot_id))
            .collect();
        let expected_gamma = Self::compute_bound_batch_gamma(
            chain_id,
            shard_id,
            epoch,
            batch_seq,
            tx_limbs,
            &slot_bindings,
        )?;
        self.verify_on_verifier_bound(
            expected_gamma,
            chain_id,
            shard_id,
            epoch,
            verifier_x,
            tx_limbs,
            verifier_evals,
        )
    }
}

/// Stateful Mode B verifier tracking permanently burned `(sender_idx, slot_id)` pairs so
/// verified USS slots can never be replayed across batches or burned cross-sender (C-16 / H-02).
///
/// **Consensus Safety Note (H-02):** Because degree-`(N - 1)` Mode B USS has zero algebraic
/// redundancy against a dishonest signer splitting verifiers, consensus nodes MUST gate slot
/// burning behind a BFT quorum or `AuthTier::HybridDual` verification.
#[derive(Debug)]
pub struct ModeBVerifierState {
    pub verifier_x: u64,
    burned_slots: BTreeSet<(u32, u64)>,
}

impl ModeBVerifierState {
    pub fn new(verifier_x: u64) -> Result<Self, SessionError> {
        if verifier_x == 0 {
            return Err(SessionError::InvalidParameters("verifier_x must be >= 1"));
        }
        Ok(Self {
            verifier_x,
            burned_slots: BTreeSet::new(),
        })
    }

    /// H-02: Verify `proof` by recomputing the exact context-bound `gamma` from
    /// `(chain_id, shard_id, epoch, batch_seq, tx_limbs, verifier_evals)` and verifying per-tx
    /// `(chain_id, shard_id, epoch)` context limbs, burning `(sender_idx, slot_id)` atomically
    /// on acceptance. Unbound `verify_and_burn` is removed so all callers must bind full context.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_and_burn_bound(
        &mut self,
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        batch_seq: u64,
        proof: &ModeBFoldedUssProof,
        tx_limbs: &[(u128, u128)],
        verifier_evals: &[LinearUssVerifierEval],
    ) -> Result<(), SessionError> {
        for ev in verifier_evals {
            if self.burned_slots.contains(&(ev.sender_idx, ev.slot_id)) {
                return Err(SessionError::PadAlreadyBurned);
            }
        }
        proof.verify_on_verifier_context_bound(
            chain_id,
            shard_id,
            epoch,
            batch_seq,
            self.verifier_x,
            tx_limbs,
            verifier_evals,
        )?;
        for ev in verifier_evals {
            self.burned_slots.insert((ev.sender_idx, ev.slot_id));
        }
        Ok(())
    }

    #[inline]
    pub fn is_burned_for_sender(&self, sender_idx: u32, slot_id: u64) -> bool {
        self.burned_slots.contains(&(sender_idx, slot_id))
    }
}

// ============================================================================
// 6. O(log B) Bisection Fraud-Blame Verifier
// ============================================================================

/// Result of running `O(log B)` bisection on a failed folded batch proof.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BisectionOutcome {
    /// Pinpointed the exact invalid transaction index `tx_index` in `steps <= ceil(log2(B))`.
    InvalidTxBlamed { tx_index: usize, steps: usize },
    /// The proposer's claimed half-sums do not sum to the parent claim -> slash the proposer!
    ProposerEquivocatedHalves { lo: usize, hi: usize, steps: usize },
    /// No discrepancy found (the batch actually matches expected evaluations).
    AllValid,
}

/// Anchored `O(log B)` bisection verifier against the proposer's ORIGINAL committed folded batch
/// claim `committed_folded_claim` (`T_h` / `Sigma_batch(v_h)`), closing H-10 so a cheating
/// proposer cannot supply honest `proposer_claimed_per_tx` during bisection to evade slashing!
pub fn bisect_invalid_tx_anchored(
    committed_folded_claim: u128,
    expected_per_tx: &[u128],
    proposer_claimed_per_tx: &[u128],
    gamma: u128,
) -> Result<BisectionOutcome, SessionError> {
    let n = expected_per_tx.len();
    if n == 0
        || proposer_claimed_per_tx.len() != n
        || gamma == 0
        || gamma >= PRIME_P
        || committed_folded_claim >= PRIME_P
        || expected_per_tx.iter().any(|&v| v >= PRIME_P)
        || proposer_claimed_per_tx.iter().any(|&v| v >= PRIME_P)
    {
        return Err(SessionError::InvalidParameters(
            "L-21: invalid or non-canonical (>= PRIME_P) bisection input slices, committed claim, or gamma",
        ));
    }

    // H-12: Precompute powers `gamma^1 .. gamma^n` matching Mode A and Mode B folded proofs!
    let mut g_pows = Vec::with_capacity(n);
    let mut cur = gamma;
    for _ in 0..n {
        g_pows.push(cur);
        cur = mul_mod(cur, gamma);
    }

    let range_fold = |slice: &[u128], lo: usize, hi: usize| -> u128 {
        let mut acc = 0u128;
        for i in lo..hi {
            acc = add_mod(acc, mul_mod(g_pows[i], slice[i]));
        }
        acc
    };

    let full_exp = range_fold(expected_per_tx, 0, n);
    if ct_eq_u128(full_exp, committed_folded_claim) {
        return Ok(BisectionOutcome::AllValid);
    }

    let mut lo = 0usize;
    let mut hi = n;
    let mut parent_claim = committed_folded_claim;
    let mut steps = 0usize;

    if n == 1 {
        let weighted_claim = mul_mod(g_pows[0], proposer_claimed_per_tx[0]);
        if !ct_eq_u128(weighted_claim, parent_claim) {
            return Ok(BisectionOutcome::ProposerEquivocatedHalves { lo: 0, hi: 1, steps: 1 });
        }
        return Ok(BisectionOutcome::InvalidTxBlamed { tx_index: 0, steps: 1 });
    }

    while hi - lo > 1 {
        steps += 1;
        let mid = lo + (hi - lo) / 2;
        let left_claim = range_fold(proposer_claimed_per_tx, lo, mid);
        let right_claim = range_fold(proposer_claimed_per_tx, mid, hi);
        if !ct_eq_u128(add_mod(left_claim, right_claim), parent_claim) {
            return Ok(BisectionOutcome::ProposerEquivocatedHalves { lo, hi, steps });
        }
        let left_exp = range_fold(expected_per_tx, lo, mid);
        if !ct_eq_u128(left_exp, left_claim) {
            hi = mid;
            parent_claim = left_claim;
        } else {
            lo = mid;
            parent_claim = right_claim;
        }
    }

    Ok(BisectionOutcome::InvalidTxBlamed {
        tx_index: lo,
        steps,
    })
}

/// Pinpoint the exact offending transaction index inside a failed folded batch in `O(log B)` steps.
///
/// Prefer [`bisect_invalid_tx_anchored`] whenever verifying against an untrusted proposer's
/// previously committed batch claim `T_h` / `Sigma_batch(v_h)`.
pub fn bisect_invalid_tx(
    expected_per_tx: &[u128],
    proposer_claimed_per_tx: &[u128],
    gamma: u128,
) -> Result<BisectionOutcome, SessionError> {
    let n = expected_per_tx.len();
    if n == 0
        || proposer_claimed_per_tx.len() != n
        || gamma == 0
        || gamma >= PRIME_P
        || expected_per_tx.iter().any(|&v| v >= PRIME_P)
        || proposer_claimed_per_tx.iter().any(|&v| v >= PRIME_P)
    {
        return Err(SessionError::InvalidParameters(
            "L-21: invalid or non-canonical (>= PRIME_P) bisection input slices or gamma",
        ));
    }
    let mut committed = 0u128;
    let mut cur = gamma;
    for &c in proposer_claimed_per_tx {
        committed = add_mod(committed, mul_mod(cur, c));
        cur = mul_mod(cur, gamma);
    }
    bisect_invalid_tx_anchored(committed, expected_per_tx, proposer_claimed_per_tx, gamma)
}

/// Helper to compute `sub_mod` difference between two batch evaluations for diagnostics.
#[inline]
pub fn batch_discrepancy_delta(expected: u128, observed: u128) -> u128 {
    sub_mod(observed, expected)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::address::Network;
    use crate::ots_sig::OtsSecretSeed;
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    static SESS_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_dir(label: &str) -> PathBuf {
        let seq = SESS_SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "vernam_ots_sess_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&p);
        p
    }

    #[test]
    fn test_offline_ots_session_delegation_spend_cap_and_epoch_breach_proof_under_3500b() {
        let dir = temp_dir("delegation");
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &dir,
            OtsSecretSeed::from_master_seed(&[0x41u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let owner = ks.address();
        let mut hot_signer = HotSessionOtsTree::from_seed([0xABu8; 32]);
        let header = SessionDelegationHeader::new(
            Network::Mainnet.chain_id(),
            7, // shard 7
            10,
            20,
            100_000, // strict 100k vern spend cap
            1_000,
            SessionLane::Express,
            owner,
            hot_signer.session_key_root(),
        )
        .unwrap()
        .with_owner_account_idx(1);

        // L-01 regression: signing a header for wrong chain_id (Testnet on Mainnet keystore) MUST fail!
        let mut wrong_chain_hdr = header;
        wrong_chain_hdr.chain_id = Network::Testnet.chain_id();
        assert!(matches!(
            SessionDelegationCert::sign_offline(&mut ks, wrong_chain_hdr, None),
            Err(SessionError::ChainIdMismatch { .. })
        ));

        let cert = SessionDelegationCert::sign_offline(&mut ks, header, None).unwrap();
        let cert_id = cert.cert_id();
        // Offline verification passes inside epoch window [10, 20], fails outside!
        cert.verify_offline(Network::Mainnet.chain_id(), 15).unwrap();
        assert!(matches!(
            cert.verify_offline(Network::Mainnet.chain_id(), 21),
            Err(SessionError::EpochOutOfWindow { .. })
        ));
        // Binary roundtrip exact.
        let rt = SessionDelegationCert::from_bytes(&cert.to_bytes()).unwrap();
        assert_eq!(rt, cert);

        // Spend-cap & epoch-expiry tracking + compact <= 3.5 KB DelegationCapBreachProof!
        let mut tracker = SessionCapTracker::from_verified_cert(&cert);
        let state_auth_key = [0x5Au8; 32];

        // Stateless single-tx spend cap breach (120_000 > 100_000 with prior == 0): verifies statelessly!
        let tx_huge = CompactFastTx::new(1, 2, 120_000, 1, 0).unwrap();
        let huge_bytes = tx_huge.to_bytes();
        let huge_sig = hot_signer
            .sign_spend(&cert_id, SessionLane::Express, 7, 15, tx_huge.amount, 1, &huge_bytes)
            .unwrap();
        let huge_proof = tracker
            .check_and_record_spend(7, 15, tx_huge.amount, 1, &huge_bytes, &huge_sig)
            .expect_err("single-tx spend cap breach must emit DelegationCapBreachProof")
            .into_breach()
            .unwrap();
        assert_eq!(huge_proof.breach_kind, DelegationBreachKind::SpendCapExceeded);
        huge_proof.verify().unwrap();
        let compact = huge_proof.to_compact_fraud_bytes().unwrap();
        assert!(
            compact.len() <= MAX_COMPACT_FRAUD_PROOF_BYTES,
            "fraud proof {} B > 3500 B cap",
            compact.len()
        );
        assert_eq!(
            DelegationCapBreachProof::from_compact_fraud_bytes(&compact).unwrap(),
            huge_proof
        );

        // H-03 exploit regression: forging a breach proof without the hot session key MUST FAIL!
        let mut forged = huge_proof.clone();
        forged.session_sig.wots_sig[0][0] ^= 1;
        assert_eq!(forged.verify(), Err(SessionError::InvalidSessionSignature));

        // Honest spend of 60,000 succeeds.
        let tx1 = CompactFastTx::new(1, 2, 60_000, 1, 0).unwrap();
        let tx1_bytes = tx1.to_bytes();
        let tx1_sig = hot_signer
            .sign_spend(&cert_id, SessionLane::Express, 7, 15, tx1.amount, 1, &tx1_bytes)
            .unwrap();
        tracker
            .check_and_record_spend(7, 15, tx1.amount, 1, &tx1_bytes, &tx1_sig)
            .unwrap();
        assert_eq!(tracker.cumulative_spent, 60_000);

        // Cumulative spend cap breach (60,000 + 50,000 > 100,000): stateless verify() MUST reject
        // (cannot trust unauthenticated prior_cumulative_spent!), while verify_with_state_commitment PASSES!
        let tx_over = CompactFastTx::new(1, 2, 50_000, 2, 0).unwrap();
        let over_bytes = tx_over.to_bytes();
        let over_sig = hot_signer
            .sign_spend(&cert_id, SessionLane::Express, 7, 15, tx_over.amount, 2, &over_bytes)
            .unwrap();
        let cap_proof = tracker
            .check_and_record_spend(7, 15, tx_over.amount, 2, &over_bytes, &over_sig)
            .expect_err("cumulative spend cap breach must emit DelegationCapBreachProof")
            .into_breach()
            .unwrap();
        assert_eq!(cap_proof.breach_kind, DelegationBreachKind::SpendCapExceeded);
        assert_eq!(cap_proof.verify(), Err(SessionError::UnauthenticatedStateWitness));
        let state_commit = tracker
            .sign_state_commitment_for_breach(&cap_proof, &state_auth_key)
            .unwrap();
        cap_proof
            .verify_with_state_commitment(&state_commit, &state_auth_key)
            .unwrap();

        // Epoch expiry breach -> stateless verify() succeeds!
        let exp_sig = hot_signer
            .sign_spend(&cert_id, SessionLane::Express, 7, 25, 1_000, 2, &tx1_bytes)
            .unwrap();
        let exp_proof = tracker
            .check_and_record_spend(7, 25, 1_000, 2, &tx1_bytes, &exp_sig)
            .expect_err("expired epoch must emit DelegationCapBreachProof")
            .into_breach()
            .unwrap();
        assert_eq!(exp_proof.breach_kind, DelegationBreachKind::EpochExpired);
        exp_proof.verify().unwrap();
        assert!(exp_proof.to_compact_fraud_bytes().unwrap().len() <= MAX_COMPACT_FRAUD_PROOF_BYTES);

        // H-03 consistency regressions: LaneMismatch, TxAmountMismatch, and SessionRevoked
        // ALL emit distinct, self-consistent breach proofs that verify cleanly!
        let lane_sig = hot_signer
            .sign_spend(&cert_id, SessionLane::Shielded, 7, 15, tx1.amount, 2, &tx1_bytes)
            .unwrap();
        let lane_proof = tracker
            .check_and_record_spend_with_lane(
                SessionLane::Shielded,
                7,
                15,
                tx1.amount,
                2,
                &tx1_bytes,
                &lane_sig,
            )
            .expect_err("lane escape must emit LaneMismatch")
            .into_breach()
            .unwrap();
        assert_eq!(lane_proof.breach_kind, DelegationBreachKind::LaneMismatch);
        lane_proof.verify().unwrap();

        let amt_mismatch_sig = hot_signer
            .sign_spend(&cert_id, SessionLane::Express, 7, 15, 1_000, 2, &tx1_bytes)
            .unwrap();
        let amt_proof = tracker
            .check_and_record_spend(7, 15, 1_000, 2, &tx1_bytes, &amt_mismatch_sig)
            .expect_err("amount mismatch must emit TxAmountMismatch")
            .into_breach()
            .unwrap();
        assert_eq!(amt_proof.breach_kind, DelegationBreachKind::TxAmountMismatch);
        amt_proof.verify().unwrap();

        // H-11 revocation check: revoke_at_epoch(14) rejects pre-revocation (epoch <= 14)
        // non-slashably (for an otherwise honest payload!) and emits slashable SessionRevoked ONLY when epoch > 14!
        tracker.revoke_at_epoch(14);
        let tx_pre_rev = CompactFastTx::new(1, 2, tx1.amount, 2, 0).unwrap();
        let tx_pre_rev_bytes = tx_pre_rev.to_bytes();
        let pre_rev_sig = hot_signer
            .sign_spend(&cert_id, SessionLane::Express, 7, 14, tx_pre_rev.amount, 2, &tx_pre_rev_bytes)
            .unwrap();
        assert_eq!(
            tracker.check_and_record_spend(7, 14, tx_pre_rev.amount, 2, &tx_pre_rev_bytes, &pre_rev_sig),
            Err(SessionSpendError::PreRevocationSpend {
                spend_epoch: 14,
                revocation_epoch: 14,
            })
        );
        let rev_sig = hot_signer
            .sign_spend(&cert_id, SessionLane::Express, 7, 15, tx1.amount, 2, &tx1_bytes)
            .unwrap();
        let rev_proof = tracker
            .check_and_record_spend(7, 15, tx1.amount, 2, &tx1_bytes, &rev_sig)
            .expect_err("post-revocation spend must emit SessionRevoked")
            .into_breach()
            .unwrap();
        assert_eq!(rev_proof.breach_kind, DelegationBreachKind::SessionRevoked);
        assert_eq!(rev_proof.verify(), Err(SessionError::UnauthenticatedStateWitness));
        let rev_commit = tracker
            .sign_state_commitment_for_breach(&rev_proof, &state_auth_key)
            .unwrap();
        rev_proof
            .verify_with_state_commitment(&rev_commit, &state_auth_key)
            .unwrap();

        // State untouched after rejected breaches!
        assert_eq!(tracker.cumulative_spent, 60_000);
        assert_eq!(tracker.last_seq, 1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_mode_a_16384_tx_stride8_fold_1bit_tamper_implicit_seq_and_bisection() {
        const BATCH_LEN: usize = 16_384;
        const NUM_VERIFIERS: usize = 4;

        // Build 16,384-tx auth_mode=2 ImplicitSeqBatchSoA (16 B/tx raw payload).
        let senders: Vec<u32> = (0..BATCH_LEN).map(|i| (i % 16) as u32).collect();
        let recipients: Vec<u32> = (0..BATCH_LEN).map(|i| ((i + 1) % 16) as u32).collect();
        let amounts: Vec<u64> = (0..BATCH_LEN).map(|i| 100 + (i as u64)).collect();
        let soa = ImplicitSeqBatchSoA::new(1, 3, 5, 42, senders, recipients, amounts).unwrap();
        assert_eq!(soa.payload_wire_bytes(), BATCH_LEN * 16);

        let initial_pages = BTreeMap::new();
        let limbs = soa.derive_implicit_limbs(&initial_pages).unwrap();
        let gamma = soa.derive_post_commit_gamma();

        // Group into 16 per-sender bursts (1,024 txs per sender), sign with Mode A Stride-8 Poly-CW.
        let mut per_sender_limbs: BTreeMap<u32, Vec<(u128, u128)>> = BTreeMap::new();
        for (i, &s) in soa.senders.iter().enumerate() {
            per_sender_limbs.entry(s).or_default().push(limbs[i]);
        }

        let mut verifiers: Vec<ModeAVerifierState> =
            (0..NUM_VERIFIERS).map(ModeAVerifierState::new).collect();
        let mut sender_bursts = Vec::new();
        let mut ordered_inputs = Vec::new();

        for (sender_idx, s_limbs) in per_sender_limbs {
            let ctx = ModeAPadContext {
                chain_id: 1,
                sender_idx,
                shard_id: 3,
                epoch: 5,
                batch_seq: 42,
                start_page: 1,
            };
            let mut vkeys = Vec::with_capacity(NUM_VERIFIERS);
            for (h, v) in verifiers.iter_mut().enumerate() {
                let r = random_nonzero_field_elem();
                let s_pad = random_field_elem();
                v.install_key(ctx, r, s_pad).unwrap();
                vkeys.push(ModeAPairwiseKey {
                    verifier_idx: h,
                    r,
                    s_batch: s_pad,
                });
            }
            let auth = mode_a_sign_sender_burst(ctx, &s_limbs, vkeys).unwrap();
            sender_bursts.push(auth);
            ordered_inputs.push((ctx, s_limbs));
        }

        let bound_digest = mode_a_bursts_payload_digest(&ordered_inputs);
        let bound_gamma = derive_batch_gamma(1, 3, 5, 42, &bound_digest);
        let bound_folded = mode_a_fold_batch(1, 3, 5, 42, bound_gamma, &sender_bursts).unwrap();
        // Exact 16 * N = 64 bytes total across ALL 16,384 transactions!
        assert_eq!(bound_folded.vector_wire_bytes(), NUM_VERIFIERS * 16);

        // 1. Tampering 1 bit in tx #9,999 amount (bit 64) MUST FAIL MAC verification!
        let mut tampered_inputs = ordered_inputs.clone();
        tampered_inputs[7].1[500].0 ^= 1u128 << 64;
        let tam_digest = mode_a_bursts_payload_digest(&tampered_inputs);
        let tam_gamma = derive_batch_gamma(1, 3, 5, 42, &tam_digest);
        let tam_folded = mode_a_fold_batch(1, 3, 5, 42, tam_gamma, &sender_bursts).unwrap();
        assert!(matches!(
            verifiers[0].verify_and_burn_folded_bound(1, &tam_folded, &tampered_inputs),
            Err(SessionError::BatchAuthFailed { verifier_idx: 0 })
        ));

        // 1b. H-01 regression: cross-sender impersonation (limb sender_idx != ctx.sender_idx)
        // MUST be rejected even if the malicious sender signs with their own valid Mode A key!
        let mut imp_inputs = ordered_inputs.clone();
        imp_inputs[0].1[0].0 ^= 1; // changes low-32-bit sender_idx from 0 to 1
        let imp_digest = mode_a_bursts_payload_digest(&imp_inputs);
        let imp_gamma = derive_batch_gamma(1, 3, 5, 42, &imp_digest);
        let imp_folded = mode_a_fold_batch(1, 3, 5, 42, imp_gamma, &sender_bursts).unwrap();
        assert!(matches!(
            verifiers[0].verify_and_burn_folded_bound(1, &imp_folded, &imp_inputs),
            Err(SessionError::InvalidParameters(_))
        ));
        // Duplicate install_key for an active unburned context MUST also be rejected (H-01)!
        assert!(matches!(
            verifiers[0].install_key(ordered_inputs[0].0, 1, 2),
            Err(SessionError::PadAlreadyBurned)
        ));

        // 2. Reordering two txs of the same sender alters implicit w1 page_ids -> MUST FAIL!
        let mut reordered_inputs = ordered_inputs.clone();
        reordered_inputs[0].1.swap(10, 11);
        let re_digest = mode_a_bursts_payload_digest(&reordered_inputs);
        let re_gamma = derive_batch_gamma(1, 3, 5, 42, &re_digest);
        let re_folded = mode_a_fold_batch(1, 3, 5, 42, re_gamma, &sender_bursts).unwrap();
        assert!(matches!(
            verifiers[0].verify_and_burn_folded_bound(1, &re_folded, &reordered_inputs),
            Err(SessionError::ImplicitSeqMismatch { .. })
        ));

        // 3. Honest bound verification derives payload digest directly from ordered_inputs
        // (C-09 + H-01: never trusts caller-supplied gamma!) and burns pads permanently!
        for v in &mut verifiers {
            v.verify_and_burn_folded_bound(1, &bound_folded, &ordered_inputs)
                .unwrap();
        }
        // Replay of the exact same batch MUST fail with PadAlreadyBurned!
        assert!(matches!(
            verifiers[0].verify_and_burn_folded_bound(1, &bound_folded, &ordered_inputs),
            Err(SessionError::PadAlreadyBurned)
        ));

        // 4. O(log B) bisection over 16,384 txs pinpoints exact offending tx #12,345 in <= 14 steps!
        let expected: Vec<u128> = (0..BATCH_LEN).map(|i| (i as u128) + 10).collect();
        let mut claimed = expected.clone();
        claimed[12_345] = add_mod(claimed[12_345], 1);
        let outcome = bisect_invalid_tx(&expected, &claimed, gamma).unwrap();
        match outcome {
            BisectionOutcome::InvalidTxBlamed { tx_index, steps } => {
                assert_eq!(tx_index, 12_345);
                assert!(steps <= 14, "expected <= 14 steps for 16384 txs, got {steps}");
            }
            other => panic!("expected InvalidTxBlamed, got {other:?}"),
        }
    }

    #[test]
    fn test_mode_b_linear_uss_99_of_100_colluding_validators_forgery_resistance() {
        const N: usize = 100; // 99 colluding validators, 1 honest verifier #99!
        const BATCH_LEN: usize = 64;

        let mut tx_limbs = Vec::with_capacity(BATCH_LEN);
        let mut individual_sigs = Vec::with_capacity(BATCH_LEN);
        let mut honest_v99_evals = Vec::with_capacity(BATCH_LEN);

        let mut slot_bindings = Vec::with_capacity(BATCH_LEN);
        for i in 0..BATCH_LEN {
            let tx = CompactFastTx::new(i as u32, (i + 1) as u32, 500 + i as u64, i as u32, 0)
                .unwrap();
            let (w0, w1) = tx.to_field_limbs();
            let slot = LinearUssSlot::generate(i as u64, N).unwrap();
            // Honest verifier #99 receives ONLY its own private evaluation at x = 100.
            // Even if verifiers 0..99 (99 of 100!) pool all their shares, degree-99 poly has
            // 1 full uniformly random degree of freedom left at x = 100!
            honest_v99_evals.push(slot.derive_verifier_eval_for_sender(N - 1, i as u32).unwrap());
            individual_sigs.push(slot.sign_and_consume(1, 0, 1, w0, w1).unwrap());
            tx_limbs.push((w0, w1));
            slot_bindings.push((i as u32, i as u64));
        }

        let gamma = ModeBFoldedUssProof::compute_bound_batch_gamma(
            1,
            0,
            1,
            1,
            &tx_limbs,
            &slot_bindings,
        )
        .unwrap();
        let folded = ModeBFoldedUssProof::fold_signatures(N, gamma, &individual_sigs).unwrap();
        // Exact degree N-1 -> exact 16 * N bytes total across the ENTIRE batch!
        assert_eq!(folded.poly_wire_bytes(), N * 16);

        // Honest verifier #99 accepts authentic folded batch!
        folded
            .verify_on_verifier_context_bound(1, 0, 1, 1, N as u64, &tx_limbs, &honest_v99_evals)
            .unwrap();

        // 1-vern forgery on tx #37 amount (bit 64) fails polynomial auth at honest verifier #99!
        let mut forged_limbs = tx_limbs.clone();
        forged_limbs[37].0 = add_mod(forged_limbs[37].0, 1u128 << 64);
        assert!(matches!(
            folded.verify_on_verifier(1, 0, 1, N as u64, &forged_limbs, &honest_v99_evals),
            Err(SessionError::BatchAuthFailed { verifier_idx: 99 })
        ));
        // M-05 regression: tampering sender_idx (low 32 bits) fails sender binding immediately!
        let mut wrong_sender = tx_limbs.clone();
        wrong_sender[37].0 = add_mod(wrong_sender[37].0, 1);
        assert!(matches!(
            folded.verify_on_verifier(1, 0, 1, N as u64, &wrong_sender, &honest_v99_evals),
            Err(SessionError::InvalidParameters(_))
        ));

        // 1-bit tamper in Sigma_batch(X) coefficient fails at honest verifier #99!
        let mut bad_poly = folded.clone();
        bad_poly.sigma_batch_coeffs[42] = add_mod(bad_poly.sigma_batch_coeffs[42], 1);
        assert!(matches!(
            bad_poly.verify_on_verifier(1, 0, 1, N as u64, &tx_limbs, &honest_v99_evals),
            Err(SessionError::BatchAuthFailed { verifier_idx: 99 })
        ));

        // C-16 regression: gamma == 0 / PRIME_P, excess degree, empty batch, and slot replay MUST fail!
        let mut zero_g = folded.clone();
        zero_g.gamma = 0;
        assert!(zero_g
            .verify_on_verifier(1, 0, 1, N as u64, &tx_limbs, &honest_v99_evals)
            .is_err());
        let mut high_deg = folded.clone();
        high_deg.sigma_batch_coeffs.push(1);
        assert!(high_deg
            .verify_on_verifier(1, 0, 1, N as u64, &tx_limbs, &honest_v99_evals)
            .is_err());

        // Stateful Mode B verifier burns slot_ids on accept and rejects replay!
        let mut mode_b_state = ModeBVerifierState::new(N as u64).unwrap();
        mode_b_state
            .verify_and_burn_bound(1, 0, 1, 1, &folded, &tx_limbs, &honest_v99_evals)
            .unwrap();
        assert!(matches!(
            mode_b_state.verify_and_burn_bound(1, 0, 1, 1, &folded, &tx_limbs, &honest_v99_evals),
            Err(SessionError::PadAlreadyBurned)
        ));

        // H-11 regression: appending trailing zero limbs changes poly_cw_stride8_eval!
        let r = random_nonzero_field_elem();
        assert_ne!(
            poly_cw_stride8_eval(&[10, 20], r),
            poly_cw_stride8_eval(&[10, 20, 0, 0], r)
        );

        // H-10 / H-12 regression: anchored bisection uses gamma^1..gamma^n matching Mode B and
        // catches a cheating proposer who substitutes honest claims after committing a bad root!
        let exp = vec![10u128, 20, 30, 40];
        let mut committed_bad = 0u128;
        let mut gp = gamma;
        for (i, &v) in exp.iter().enumerate() {
            let c = if i == 2 { add_mod(v, 99) } else { v };
            committed_bad = add_mod(committed_bad, mul_mod(gp, c));
            gp = mul_mod(gp, gamma);
        }
        let outcome = bisect_invalid_tx_anchored(committed_bad, &exp, &exp, gamma).unwrap();
        assert!(matches!(
            outcome,
            BisectionOutcome::ProposerEquivocatedHalves { lo: 0, hi: 4, steps: 1 }
        ));
        // H-12 regression: honest proposer supplying truthful per-tx claims matching Mode B's
        // gamma^1..gamma^n fold pinpoints exact tx_index=2 instead of false ProposerEquivocatedHalves!
        let mut truthful_claims = exp.clone();
        truthful_claims[2] = add_mod(truthful_claims[2], 99);
        let honest_outcome =
            bisect_invalid_tx_anchored(committed_bad, &exp, &truthful_claims, gamma).unwrap();
        assert!(matches!(
            honest_outcome,
            BisectionOutcome::InvalidTxBlamed { tx_index: 2, steps: 2 }
        ));
    }

    #[test]
    fn test_c09_c10_h20_h22_regressions_mode_a_cap_tracker_and_hot_wal() {
        // C-09: Same-sender duplicate burst linear cancellation attack MUST be rejected!
        let ctx0 = ModeAPadContext {
            chain_id: 1,
            sender_idx: 7,
            shard_id: 2,
            epoch: 10,
            batch_seq: 1,
            start_page: 1,
        };
        let ctx1 = ModeAPadContext {
            chain_id: 1,
            sender_idx: 7, // same sender_idx!
            shard_id: 2,
            epoch: 10,
            batch_seq: 1,
            start_page: 2,
        };
        let r = random_nonzero_field_elem();
        let s0 = random_field_elem();
        let s1 = random_field_elem();
        let mut v0 = ModeAVerifierState::new(0);
        v0.install_key(ctx0, r, s0).unwrap();
        v0.install_key(ctx1, r, s1).unwrap();
        let w0_a: u128 = 7u128 | (1u128 << 32) | (100u128 << 64);
        let w0_b: u128 = 7u128 | (2u128 << 32) | (200u128 << 64);
        let auth0 = mode_a_sign_sender_burst(
            ctx0,
            &[(w0_a, 1)],
            vec![ModeAPairwiseKey { verifier_idx: 0, r, s_batch: s0 }],
        )
        .unwrap();
        let auth1 = mode_a_sign_sender_burst(
            ctx1,
            &[(w0_b, 2)],
            vec![ModeAPairwiseKey { verifier_idx: 0, r, s_batch: s1 }],
        )
        .unwrap();
        let dup_inputs = vec![(ctx0, vec![(w0_a, 1)]), (ctx1, vec![(w0_b, 2)])];
        let dup_digest = mode_a_bursts_payload_digest(&dup_inputs);
        let dup_gamma = derive_batch_gamma(1, 2, 10, 1, &dup_digest);
        let dup_folded = mode_a_fold_batch(1, 2, 10, 1, dup_gamma, &[auth0, auth1]).unwrap();
        assert!(matches!(
            v0.verify_and_burn_folded_bound(1, &dup_folded, &dup_inputs),
            Err(SessionError::InvalidParameters(_))
        ));

        // H-20: Persistent crash-safe WAL for HotSessionOtsTree preserves next_leaf across reopen,
        // and randomized pub_seed / sig_rand yields distinct signatures on identical inputs!
        let dir = temp_dir("c10_h20_h22");
        let wal_path = dir.join("hot_sess.wal");
        let mut hot = HotSessionOtsTree::create_persistent(&wal_path).unwrap();
        let root = hot.session_key_root();

        // Cold wallet with tree height H = 4 for fast keygen + explicit H = 12 / H = 16 size
        // roundtrip verification below (tests C-10 fraud proof <= 3950 B cap!).
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &dir.join("cold_h4"),
            OtsSecretSeed::from_master_seed(&[0x55u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let owner = ks.address();
        let header = SessionDelegationHeader::new(
            Network::Mainnet.chain_id(),
            3,
            10,
            20,
            100_000,
            1_000,
            SessionLane::Express,
            owner,
            root,
        )
        .unwrap()
        .with_owner_account_idx(1);
        // H-22: min_onchain_leaf guard advances delegation signing leaf!
        let cert = SessionDelegationCert::sign_offline(&mut ks, header, Some(5)).unwrap();
        assert_eq!(cert.owner_sig.leaf_index, 5);
        let cert_id = cert.cert_id();

        let mut tracker = SessionCapTracker::from_verified_cert(&cert);

        // C-10 #1: 138-byte UnsignedTx spending 10_000_000 with declared amount=0 MUST be caught
        // as TxAmountMismatch, AND its H=12 + 138B fraud proof fits <= 3950 B!
        let big_utx = UnsignedTx::express(
            Network::Mainnet,
            owner,
            VernamAddress::from_bytes([0x99u8; 32]),
            10_000_000,
            10,
            1,
            500,
        );
        let big_utx_bytes = big_utx.canonical_signing_bytes();
        let sig_utx = hot
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 0, 1, &big_utx_bytes)
            .unwrap();
        let proof_utx = tracker
            .check_and_record_spend(3, 15, 0, 1, &big_utx_bytes, &sig_utx)
            .expect_err("138B UnsignedTx amount bypass must emit TxAmountMismatch")
            .into_breach()
            .unwrap();
        assert_eq!(proof_utx.breach_kind, DelegationBreachKind::TxAmountMismatch);
        proof_utx.verify().unwrap();
        let compact_h4 = proof_utx.to_compact_fraud_bytes().unwrap();
        assert!(compact_h4.len() <= MAX_COMPACT_FRAUD_PROOF_BYTES);
        assert_eq!(
            DelegationCapBreachProof::from_compact_fraud_bytes(&compact_h4).unwrap(),
            proof_utx
        );
        // Also verify H = 12 and H = 16 tree-height proofs with 138B UnsignedTx fit <= 3,950 B!
        for target_h in [12usize, 16usize] {
            let mut tall = proof_utx.clone();
            tall.owner_pubkey.tree_height = target_h as u8;
            tall.owner_sig.tree_height = target_h as u8;
            tall.owner_sig.auth_path = vec![[0x33u8; 32]; target_h];
            let tall_bytes = tall.to_compact_fraud_bytes().unwrap();
            assert!(
                tall_bytes.len() <= MAX_COMPACT_FRAUD_PROOF_BYTES,
                "H={target_h} + 138B tx fraud proof {} B > {MAX_COMPACT_FRAUD_PROOF_BYTES}",
                tall_bytes.len()
            );
            assert_eq!(
                DelegationCapBreachProof::from_compact_fraud_bytes(&tall_bytes).unwrap(),
                tall
            );
        }

        // C-10 #2: Non-canonical 21-byte payload MUST be caught as TxAmountMismatch!
        let padded_21 = [0xAAu8; 21];
        let sig_pad = hot
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 1, 1, &padded_21)
            .unwrap();
        let proof_pad = tracker
            .check_and_record_spend(3, 15, 1, 1, &padded_21, &sig_pad)
            .expect_err("21B non-canonical payload must fail closed")
            .into_breach()
            .unwrap();
        assert_eq!(proof_pad.breach_kind, DelegationBreachKind::TxAmountMismatch);
        proof_pad.verify().unwrap();

        // C-10 #3: Replaying an already-accepted hot WOTS+ leaf MUST be rejected with HotLeafReused!
        let ok_tx = CompactFastTx::new(1, 2, 10_000, 1, 0).unwrap();
        let ok_bytes = ok_tx.to_bytes();
        let ok_sig = hot
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 10_000, 1, &ok_bytes)
            .unwrap();
        tracker
            .check_and_record_spend(3, 15, 10_000, 1, &ok_bytes, &ok_sig)
            .unwrap();
        assert_eq!(
            tracker.check_and_record_spend(3, 15, 10_000, 1, &ok_bytes, &ok_sig),
            Err(SessionSpendError::HotLeafReused {
                leaf_index: ok_sig.leaf_index,
            })
        );

        // H-20: Crash-reopen HotSessionOtsTree from WAL -> next_leaf == 3 (NEVER resets to 0!).
        assert_eq!(hot.next_leaf(), 3);
        drop(hot);
        let mut reopened = HotSessionOtsTree::open_persistent(&wal_path).unwrap();
        assert_eq!(reopened.session_key_root(), root);
        assert_eq!(reopened.next_leaf(), 3);
        let ok_tx2 = CompactFastTx::new(1, 2, 5_000, 2, 0).unwrap();
        let ok_bytes2 = ok_tx2.to_bytes();
        let sig_after_reopen = reopened
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 5_000, 2, &ok_bytes2)
            .unwrap();
        assert_eq!(sig_after_reopen.leaf_index, 3);
        tracker
            .check_and_record_spend(3, 15, 5_000, 2, &ok_bytes2, &sig_after_reopen)
            .unwrap();

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r5_c11_h01_h02_h03_session_cap_wal_mode_b_and_compact_witness() {
        let dir = temp_dir("r5_c11_h01_h02_h03");
        let wal_path = dir.join("hot_sess_enc.wal");

        // H-01 #1: Passphrase-encrypted persistent HotSessionOtsTree + exclusive flock!
        let mut hot = HotSessionOtsTree::create_persistent_encrypted(&wal_path, Some(b"secret-pw"))
            .unwrap();
        // Concurrent open of the same locked WAL MUST fail closed via File::try_lock!
        assert!(
            HotSessionOtsTree::open_persistent_encrypted(&wal_path, Some(b"secret-pw")).is_err(),
            "H-01: concurrent open must be rejected by exclusive flock"
        );
        let root = hot.session_key_root();

        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &dir.join("cold_h4"),
            OtsSecretSeed::from_master_seed(&[0x77u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let owner = ks.address();
        let header = SessionDelegationHeader::new(
            Network::Mainnet.chain_id(),
            3,
            10,
            20,
            100_000,
            1_000,
            SessionLane::Express,
            owner,
            root,
        )
        .unwrap();
        let cert = SessionDelegationCert::sign_offline(&mut ks, header, None).unwrap();
        let cert_id = cert.cert_id();
        let mut tracker = SessionCapTracker::from_verified_cert(&cert);

        // C-11 #1: Fee bypass (`amount = 1, fee = 200_000 > max_spend_cap`) MUST be caught!
        let fee_drain_utx = UnsignedTx::express(
            Network::Mainnet,
            owner,
            VernamAddress::from_bytes([0x88u8; 32]),
            1,
            200_000,
            1,
            500,
        );
        let fee_bytes = fee_drain_utx.canonical_signing_bytes();
        let sig_fee = hot
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 1, 1, &fee_bytes)
            .unwrap();
        let proof_fee = tracker
            .check_and_record_spend(3, 15, 1, 1, &fee_bytes, &sig_fee)
            .expect_err("C-11: fee bypass must be caught as TxAmountMismatch")
            .into_breach()
            .unwrap();
        assert_eq!(proof_fee.breach_kind, DelegationBreachKind::TxAmountMismatch);
        proof_fee.verify().unwrap();

        // Even if the hot key declares `amount + fee = 200_001`, it breaches `max_spend_cap = 100_000`!
        let sig_fee2 = hot
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 200_001, 1, &fee_bytes)
            .unwrap();
        let proof_fee2 = tracker
            .check_and_record_spend(3, 15, 200_001, 1, &fee_bytes, &sig_fee2)
            .expect_err("C-11: amount + fee > max_spend_cap must emit SpendCapExceeded")
            .into_breach()
            .unwrap();
        assert_eq!(proof_fee2.breach_kind, DelegationBreachKind::SpendCapExceeded);
        proof_fee2.verify().unwrap();

        // C-11 #2: Scope escalation (`TxDomain::KeyRotate` inside Express session) MUST be caught!
        let key_rot = UnsignedTx {
            version: 1,
            domain: TxDomain::KeyRotate,
            chain_id: Network::Mainnet.chain_id(),
            sender: owner,
            recipient: VernamAddress::from_bytes([0x11u8; 32]),
            amount: 0,
            fee: 0,
            nonce: 1,
            expiry_height: 500,
            payload_hash: [0x22u8; 32],
        };
        let kr_bytes = key_rot.canonical_signing_bytes();
        let sig_kr = hot
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 0, 1, &kr_bytes)
            .unwrap();
        let proof_kr = tracker
            .check_and_record_spend(3, 15, 0, 1, &kr_bytes, &sig_kr)
            .expect_err("C-11: KeyRotate in Express session must be caught as LaneMismatch")
            .into_breach()
            .unwrap();
        assert_eq!(proof_kr.breach_kind, DelegationBreachKind::LaneMismatch);
        proof_kr.verify().unwrap();

        // C-11 #3: Wrong sender and wrong chain_id in 138B UnsignedTx MUST be caught!
        let wrong_sender_utx = UnsignedTx::express(
            Network::Mainnet,
            VernamAddress::from_bytes([0xAAu8; 32]),
            VernamAddress::from_bytes([0xBBu8; 32]),
            10,
            0,
            1,
            500,
        );
        let ws_bytes = wrong_sender_utx.canonical_signing_bytes();
        let sig_ws = hot
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 10, 1, &ws_bytes)
            .unwrap();
        let proof_ws = tracker
            .check_and_record_spend(3, 15, 10, 1, &ws_bytes, &sig_ws)
            .expect_err("C-11: wrong sender must be rejected")
            .into_breach()
            .unwrap();
        proof_ws.verify().unwrap();

        let wrong_chain_utx = UnsignedTx::express(
            Network::Testnet,
            owner,
            VernamAddress::from_bytes([0xBBu8; 32]),
            10,
            0,
            1,
            500,
        );
        let wc_bytes = wrong_chain_utx.canonical_signing_bytes();
        let sig_wc = hot
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 10, 1, &wc_bytes)
            .unwrap();
        let proof_wc = tracker
            .check_and_record_spend(3, 15, 10, 1, &wc_bytes, &sig_wc)
            .expect_err("C-11: wrong chain_id must be rejected")
            .into_breach()
            .unwrap();
        proof_wc.verify().unwrap();

        // H-03: Oversized 4 KiB padded offending tx_bytes compresses to 36B DX32 witness, verifies,
        // and fits strictly <= MAX_COMPACT_FRAUD_PROOF_BYTES even at H = 20!
        let giant_tx = vec![0xEEu8; 4096];
        let sig_giant = hot
            .sign_spend(&cert_id, SessionLane::Express, 3, 999, 10, 1, &giant_tx)
            .unwrap();
        let mut proof_giant = tracker
            .check_and_record_spend(3, 999, 10, 1, &giant_tx, &sig_giant)
            .expect_err("H-03: oversized expired spend must emit compact breach proof")
            .into_breach()
            .unwrap();
        assert_eq!(proof_giant.offending_tx_bytes.len(), NON_CANONICAL_TX_WITNESS_LEN);
        proof_giant.verify().unwrap();
        proof_giant.owner_pubkey.tree_height = 20;
        proof_giant.owner_sig.tree_height = 20;
        proof_giant.owner_sig.auth_path = vec![[0x44u8; 32]; 20];
        let compact_h20 = proof_giant.to_compact_fraud_bytes().unwrap();
        assert!(compact_h20.len() <= MAX_COMPACT_FRAUD_PROOF_BYTES);
        assert_eq!(
            DelegationCapBreachProof::from_compact_fraud_bytes(&compact_h20).unwrap(),
            proof_giant
        );

        // H-01 #2: Simulate torn trailing EOF write (17 garbage bytes) and verify clean recovery
        // plus wrong-passphrase rejection!
        let burned_before_drop = hot.next_leaf();
        drop(hot);
        {
            let mut f = OpenOptions::new().append(true).open(&wal_path).unwrap();
            f.write_all(&[0xDEu8; 17]).unwrap();
            f.sync_all().unwrap();
        }
        assert!(
            HotSessionOtsTree::open_persistent_encrypted(&wal_path, Some(b"wrong-pw")).is_err(),
            "H-01: wrong passphrase must fail closed"
        );
        let mut reopened =
            HotSessionOtsTree::open_persistent_encrypted(&wal_path, Some(b"secret-pw")).unwrap();
        assert_eq!(reopened.next_leaf(), burned_before_drop);
        assert_eq!(reopened.session_key_root(), root);

        // C-01 regression: a passive observer MUST NOT be able to turn an honest canonical
        // HotSessionSpendSig into a forged TxAmountMismatch breach via a DX40 witness!
        let honest_tx = CompactFastTx::new(1, 2, 10, 1, 0).unwrap();
        let honest_tx_bytes = honest_tx.to_bytes();
        let honest_sig = reopened
            .sign_spend(&cert_id, SessionLane::Express, 3, 15, 10, 1, &honest_tx_bytes)
            .unwrap();
        drop(reopened);
        let honest_digest = sha3_256_domain(b"VRNM_HOTSESS_TX_V1", &honest_tx_bytes);
        // Attempt 1: DX40 witness claiming canonical length 20 -> rejected as canonical length.
        let mut forged_dx40_canon = Vec::with_capacity(NON_CANONICAL_TX_WITNESS_LEN);
        forged_dx40_canon.extend_from_slice(NON_CANONICAL_TX_WITNESS_MAGIC);
        forged_dx40_canon.extend_from_slice(&(honest_tx_bytes.len() as u64).to_le_bytes());
        forged_dx40_canon.extend_from_slice(&honest_digest);
        let forged_proof_canon = DelegationCapBreachProof {
            cert_id,
            header: cert.header.clone(),
            owner_pubkey: cert.owner_pubkey.clone(),
            owner_sig: cert.owner_sig.clone(),
            breach_kind: DelegationBreachKind::TxAmountMismatch,
            observed_value: 10,
            limit_value: u64::MAX,
            prior_cumulative_spent: 0,
            prior_last_seq: 0,
            claimed_lane: SessionLane::Express,
            claimed_shard_id: 3,
            claimed_epoch: 15,
            claimed_amount: 10,
            claimed_seq: 1,
            offending_tx_bytes: forged_dx40_canon,
            session_sig: honest_sig,
        };
        assert!(
            forged_proof_canon.verify().is_err(),
            "C-01: DX40 witness with canonical orig_tx_len=20 must fail closed"
        );
        // Attempt 2: DX40 witness lying about length (e.g., 999) -> fails session_sig verification!
        let mut forged_dx40_fake_len = Vec::with_capacity(NON_CANONICAL_TX_WITNESS_LEN);
        forged_dx40_fake_len.extend_from_slice(NON_CANONICAL_TX_WITNESS_MAGIC);
        forged_dx40_fake_len.extend_from_slice(&999u64.to_le_bytes());
        forged_dx40_fake_len.extend_from_slice(&honest_digest);
        let mut forged_proof_fake_len = forged_proof_canon;
        forged_proof_fake_len.offending_tx_bytes = forged_dx40_fake_len;
        assert!(
            forged_proof_fake_len.verify().is_err(),
            "C-01: DX40 witness with fake length must fail session_sig digest check"
        );

        // H-02: Mode B batch-reordering forgery (`gamma' = gamma^-1`, reversed batch) AND
        // single-tx cross-chain/shard/epoch replay MUST be rejected!
        let n = 4usize;
        let tx0 = CompactFastTx::new(0, 1, 100, 1, 0).unwrap();
        let tx1 = CompactFastTx::new(1, 2, 200, 1, 0).unwrap();
        let l0 = tx0.to_field_limbs();
        let l1 = tx1.to_field_limbs();
        let s0 = LinearUssSlot::generate(10, n).unwrap();
        let s1 = LinearUssSlot::generate(10, n).unwrap(); // same slot_id=10, distinct senders 0 and 1!
        let e0 = s0.derive_verifier_eval_for_sender(0, 0).unwrap();
        let e1 = s1.derive_verifier_eval_for_sender(0, 1).unwrap();
        let sig0 = s0.sign_and_consume(1, 0, 5, l0.0, l0.1).unwrap();
        let sig1 = s1.sign_and_consume(1, 0, 5, l1.0, l1.1).unwrap();
        let limbs = vec![l0, l1];
        let evals = vec![e0.clone(), e1.clone()];
        let bindings = vec![(0u32, 10u64), (1u32, 10u64)];
        let g = ModeBFoldedUssProof::compute_bound_batch_gamma(1, 0, 5, 1, &limbs, &bindings)
            .unwrap();
        let folded = ModeBFoldedUssProof::fold_signatures(n, g, &[sig0.clone(), sig1]).unwrap();
        let mut vstate = ModeBVerifierState::new(1).unwrap();
        // Attempt single-tx cross-chain replay by mutating proof.gamma (H-02 regression):
        let g1_orig = ModeBFoldedUssProof::compute_bound_batch_gamma(
            1,
            0,
            5,
            1,
            &[l0],
            &[(0u32, 10u64)],
        )
        .unwrap();
        let single_folded = ModeBFoldedUssProof::fold_signatures(n, g1_orig, &[sig0.clone()]).unwrap();
        let g1_other = ModeBFoldedUssProof::compute_bound_batch_gamma(
            999,
            7,
            42,
            1,
            &[l0],
            &[(0u32, 10u64)],
        )
        .unwrap();
        let mut single_replayed = single_folded.clone();
        single_replayed.gamma = g1_other;
        assert!(
            vstate
                .verify_and_burn_bound(999, 7, 42, 1, &single_replayed, &[l0], &[e0.clone()])
                .is_err(),
            "H-02: single-tx gamma replacement cross-chain replay must fail"
        );
        // Even re-folding the raw individual sig0 under g1_other fails because A_3 binds context!
        let single_refolded = ModeBFoldedUssProof::fold_signatures(n, g1_other, &[sig0]).unwrap();
        assert!(
            vstate
                .verify_and_burn_bound(999, 7, 42, 1, &single_refolded, &[l0], &[e0.clone()])
                .is_err(),
            "H-02: re-folding raw individual sigma under another chain/shard/epoch must fail"
        );
        // Attempt reversed-batch forgery with gamma' = gamma^-1:
        let g_inv = crate::field::try_inv_mod(g).unwrap();
        let forged_reversed = ModeBFoldedUssProof {
            num_verifiers: n,
            batch_len: 2,
            gamma: g_inv,
            sigma_batch_coeffs: folded
                .sigma_batch_coeffs
                .iter()
                .map(|&c| mul_mod(c, g_inv))
                .collect(),
        };
        let rev_limbs = vec![l1, l0];
        let rev_evals = vec![e1, e0];
        assert!(
            vstate
                .verify_and_burn_bound(1, 0, 5, 1, &forged_reversed, &rev_limbs, &rev_evals)
                .is_err(),
            "H-02: reversed batch with gamma^-1 forgery must be rejected"
        );
        // Honest ordered batch succeeds and burns `(0, 10)` and `(1, 10)` per-sender!
        vstate
            .verify_and_burn_bound(1, 0, 5, 1, &folded, &limbs, &evals)
            .unwrap();
        assert!(vstate.is_burned_for_sender(0, 10));
        assert!(vstate.is_burned_for_sender(1, 10));
        assert!(!vstate.is_burned_for_sender(2, 10));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r7_c15_h11_h13_m02_shielded_cap_bypass_out_of_order_compact_tx_and_mode_b_limbs() {
        let dir = temp_dir("r7_sess");
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &dir,
            OtsSecretSeed::from_master_seed(&[0x91u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let owner = ks.address();
        let mut hot = HotSessionOtsTree::from_seed([0x92u8; 32]);

        // C-15 regression: SessionLane::Shielded with UnsignedTx::shielded (amount == 0) MUST fail closed!
        let sh_hdr = SessionDelegationHeader::new(
            Network::Mainnet.chain_id(),
            1,
            1,
            100,
            1_000,
            100,
            SessionLane::Shielded,
            owner,
            hot.session_key_root(),
        )
        .unwrap();
        let sh_cert = SessionDelegationCert::sign_offline(&mut ks, sh_hdr, None).unwrap();
        let mut sh_tracker = SessionCapTracker::from_verified_cert(&sh_cert);
        let sh_utx = UnsignedTx::shielded(Network::Mainnet, owner, [0x44u8; 32], 0, 1, 999);
        let sh_bytes = sh_utx.canonical_signing_bytes();
        let sh_sig = hot
            .sign_spend(&sh_cert.cert_id(), SessionLane::Shielded, 1, 5, 0, 1, &sh_bytes)
            .unwrap();
        assert_eq!(
            sh_tracker.check_and_record_spend(1, 5, 0, 1, &sh_bytes, &sh_sig),
            Err(SessionSpendError::UnprovedShieldedSpend)
        );
        // H-13 regression: CompactFastTx MUST be rejected on non-Express lane!
        let cft = CompactFastTx::new(7, 8, 50, 1, 0).unwrap().to_bytes();
        let cft_sig = hot
            .sign_spend(&sh_cert.cert_id(), SessionLane::Shielded, 1, 5, 50, 1, &cft)
            .unwrap();
        let lane_breach = sh_tracker
            .check_and_record_spend(1, 5, 50, 1, &cft, &cft_sig)
            .expect_err("CompactFastTx on Shielded lane must fail closed")
            .into_breach()
            .unwrap();
        assert_eq!(lane_breach.breach_kind, DelegationBreachKind::LaneMismatch);

        // H-13 + H-11 regressions on Express lane with owner_account_idx = Some(7):
        let ex_hdr = SessionDelegationHeader::new(
            Network::Mainnet.chain_id(),
            1,
            1,
            100,
            10_000,
            100,
            SessionLane::Express,
            owner,
            hot.session_key_root(),
        )
        .unwrap()
        .with_owner_account_idx(7);
        let ex_cert = SessionDelegationCert::sign_offline(&mut ks, ex_hdr, None).unwrap();
        let mut ex_tracker = SessionCapTracker::from_verified_cert(&ex_cert);

        // Wrong sender_idx (8 != 7) rejected as TxAmountMismatch (SenderMismatch).
        let wrong_sender_cft = CompactFastTx::new(8, 9, 50, 1, 0).unwrap().to_bytes();
        let ws_sig = hot
            .sign_spend(&ex_cert.cert_id(), SessionLane::Express, 1, 5, 50, 1, &wrong_sender_cft)
            .unwrap();
        assert!(matches!(
            ex_tracker.check_and_record_spend(1, 5, 50, 1, &wrong_sender_cft, &ws_sig),
            Err(SessionSpendError::Breach(_))
        ));
        // Non-zero flags (flags = 1) rejected.
        let bad_flags_cft = CompactFastTx::new(7, 9, 50, 1, 1).unwrap().to_bytes();
        let bf_sig = hot
            .sign_spend(&ex_cert.cert_id(), SessionLane::Express, 1, 5, 50, 1, &bad_flags_cft)
            .unwrap();
        assert!(matches!(
            ex_tracker.check_and_record_spend(1, 5, 50, 1, &bad_flags_cft, &bf_sig),
            Err(SessionSpendError::Breach(_))
        ));
        // H-11 regression: Out-of-order seq=2 arriving before seq=1 returns non-slashable OutOfOrderSeq!
        let tx_seq2 = CompactFastTx::new(7, 9, 50, 2, 0).unwrap().to_bytes();
        let sig_seq2 = hot
            .sign_spend(&ex_cert.cert_id(), SessionLane::Express, 1, 5, 50, 2, &tx_seq2)
            .unwrap();
        assert_eq!(
            ex_tracker.check_and_record_spend(1, 5, 50, 2, &tx_seq2, &sig_seq2),
            Err(SessionSpendError::OutOfOrderSeq {
                seq: 2,
                expected_seq: 1,
            })
        );
        // Contiguous seq=1 then seq=2 succeeds cleanly.
        let tx_seq1 = CompactFastTx::new(7, 9, 50, 1, 0).unwrap().to_bytes();
        let sig_seq1 = hot
            .sign_spend(&ex_cert.cert_id(), SessionLane::Express, 1, 5, 50, 1, &tx_seq1)
            .unwrap();
        ex_tracker
            .check_and_record_spend(1, 5, 50, 1, &tx_seq1, &sig_seq1)
            .unwrap();
        ex_tracker
            .check_and_record_spend(1, 5, 50, 2, &tx_seq2, &sig_seq2)
            .unwrap();

        // M-02 regression: encode_mode_b_context_limbs is strictly injective with zero hashing.
        let (a0, a1) = encode_mode_b_context_limbs(1, 2, 3);
        let (b0, b1) = encode_mode_b_context_limbs(1, 3, 3);
        let (c0, c1) = encode_mode_b_context_limbs(1, 2, 4);
        assert!(a0 < PRIME_P && a1 < PRIME_P);
        assert_ne!((a0, a1), (b0, b1));
        assert_ne!((a0, a1), (c0, c1));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r8_high15_low05_hot_session_hwm_rollback_and_page_overflow() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_r8_high15_hotsess_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let wal_path = dir.join("hot.wal");
        let hwm_path = hot_sess_hwm_path(&wal_path);
        let cert_id = [0x33u8; 32];
        let tx_bytes = CompactFastTx::new(1, 2, 10, 1, 0).unwrap().to_bytes();

        let header_only_len;
        {
            let mut hot = HotSessionOtsTree::create_persistent(&wal_path).unwrap();
            assert!(hwm_path.exists(), "HIGH-15: companion .hwm anchor must be created");
            header_only_len = fs::metadata(&wal_path).unwrap().len() as usize;
            let _ = hot
                .sign_spend(&cert_id, SessionLane::Express, 0, 1, 10, 1, &tx_bytes)
                .unwrap();
            let _ = hot
                .sign_spend(&cert_id, SessionLane::Express, 0, 1, 10, 2, &tx_bytes)
                .unwrap();
        }
        let orig_wal = fs::read(&wal_path).unwrap();
        let orig_hwm = fs::read(&hwm_path).unwrap();

        // HIGH-15: Truncating WAL back to header only MUST fail closed against .hwm!
        fs::write(&wal_path, &orig_wal[..header_only_len]).unwrap();
        assert!(
            HotSessionOtsTree::open_persistent(&wal_path).is_err(),
            "HIGH-15: truncated hot session WAL must fail closed against companion HWM anchor"
        );
        fs::write(&wal_path, &orig_wal).unwrap();

        // HIGH-15: Deleting companion .hwm anchor MUST fail closed!
        fs::remove_file(&hwm_path).unwrap();
        assert!(
            HotSessionOtsTree::open_persistent(&wal_path).is_err(),
            "HIGH-15: missing companion .hwm anchor must fail closed"
        );
        fs::write(&hwm_path, &orig_hwm).unwrap();
        let ok = HotSessionOtsTree::open_persistent(&wal_path).unwrap();
        assert_eq!(ok.next_leaf(), 2);
        drop(ok);

        // LOW-05: derive_implicit_limbs MUST reject u64::MAX page wrap instead of saturating!
        let batch = ImplicitSeqBatchSoA::new(1, 0, 1, 0, vec![1], vec![2], vec![10]).unwrap();
        let mut pages = BTreeMap::new();
        pages.insert(1u32, u64::MAX);
        assert!(
            batch.derive_implicit_limbs(&pages).is_err(),
            "LOW-05: u64::MAX page_id overflow must return Err"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r9_high04_no_third_party_false_slashing_on_non_express_lanes() {
        let dir = temp_dir("r9_high04_lanes");
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &dir,
            OtsSecretSeed::from_master_seed(&[0xB4u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let owner = ks.address();

        for (idx, lane) in [
            SessionLane::ItStreamChannel,
            SessionLane::AgentCapability,
            SessionLane::ShardTeleport,
        ]
        .iter()
        .copied()
        .enumerate()
        {
            let mut hot = HotSessionOtsTree::from_seed([0xC0u8 + idx as u8; 32]);
            let hdr = SessionDelegationHeader::new(
                Network::Mainnet.chain_id(),
                2,
                1,
                100,
                10_000,
                100,
                lane,
                owner,
                hot.session_key_root(),
            )
            .unwrap();
            let cert = SessionDelegationCert::sign_offline(&mut ks, hdr, None).unwrap();
            let mut tracker = SessionCapTracker::from_verified_cert(&cert);

            // Honest payloads of 20 B, 64 B (DX40 witness), and 138 B MUST NOT be slashable!
            let payloads: [Vec<u8>; 3] = [vec![0x11u8; 20], vec![0x22u8; 64], vec![0x33u8; 138]];
            for (seq_i, payload) in payloads.iter().enumerate() {
                let seq = (seq_i + 1) as u64;
                let sig = hot
                    .sign_spend(&cert.cert_id(), lane, 2, 10, 50, seq, payload)
                    .unwrap();
                let res = tracker.check_and_record_spend(2, 10, 50, seq, payload, &sig);
                assert_eq!(res, Err(SessionSpendError::UnsupportedLanePayload { lane }));

                // Third-party attacker attempts to frame the honest spend as LaneMismatch or TxAmountMismatch:
                let witness = encode_breach_tx_witness(payload);
                let fake_lane_proof = DelegationCapBreachProof {
                    header: hdr,
                    cert_id: cert.cert_id(),
                    owner_pubkey: cert.owner_pubkey,
                    owner_sig: cert.owner_sig.clone(),
                    breach_kind: DelegationBreachKind::LaneMismatch,
                    observed_value: SessionLane::Express.to_u8() as u64,
                    limit_value: lane.to_u8() as u64,
                    prior_cumulative_spent: 0,
                    prior_last_seq: 0,
                    claimed_lane: lane,
                    claimed_shard_id: 2,
                    claimed_epoch: 10,
                    claimed_amount: 50,
                    claimed_seq: seq,
                    offending_tx_bytes: witness.clone(),
                    session_sig: sig,
                };
                assert!(
                    fake_lane_proof.verify().is_err(),
                    "HIGH-04: third party must NOT forge LaneMismatch on honest {lane:?} spend (len={})",
                    payload.len()
                );

                let fake_amt_proof = DelegationCapBreachProof {
                    breach_kind: DelegationBreachKind::TxAmountMismatch,
                    observed_value: 50,
                    limit_value: u64::MAX,
                    ..fake_lane_proof
                };
                assert!(
                    fake_amt_proof.verify().is_err(),
                    "HIGH-04: third party must NOT forge TxAmountMismatch on honest {lane:?} spend (len={})",
                    payload.len()
                );
            }

            // Genuine outer lane escape (signing Express under a non-Express cert) MUST still slash!
            let bad_payload = vec![0x99u8; 64];
            let bad_sig = hot
                .sign_spend(
                    &cert.cert_id(),
                    SessionLane::Express,
                    2,
                    10,
                    50,
                    10,
                    &bad_payload,
                )
                .unwrap();
            let genuine = tracker
                .check_and_record_spend_with_lane(
                    SessionLane::Express,
                    2,
                    10,
                    50,
                    10,
                    &bad_payload,
                    &bad_sig,
                )
                .expect_err("genuine outer lane escape must slash")
                .into_breach()
                .expect("must emit DelegationCapBreachProof");
            assert_eq!(genuine.breach_kind, DelegationBreachKind::LaneMismatch);
            genuine.verify().expect("genuine outer lane escape proof must verify");
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r11_m22_l20_l21_l22_l23_ots_session_regressions() {
        let dir = temp_dir("r11_ots_session");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let seed = OtsSecretSeed::generate_offline();
        let cold_dir = dir.join("cold");
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &cold_dir,
            seed,
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let chain_id = Network::Mainnet.chain_id();

        // L-20: Empty passphrase Some(b"") MUST fail closed on create & open!
        let wal_path = dir.join("hot.wal");
        assert!(HotSessionOtsTree::create_persistent_encrypted(&wal_path, Some(b"")).is_err());

        // L-20: Create valid hot WAL, verify concurrent in-process reopen fails, and reject world-readable mode.
        let mut hot = HotSessionOtsTree::create_persistent_encrypted(&wal_path, Some(b"pw123"))
            .expect("create encrypted hot WAL");
        assert!(
            HotSessionOtsTree::open_persistent_encrypted(&wal_path, Some(b"pw123")).is_err(),
            "L-20: concurrent in-process open must fail closed"
        );
        let session_root = hot.session_key_root();

        let header = SessionDelegationHeader::new(
            chain_id,
            1,
            10,
            20,
            1_000,
            5,
            SessionLane::Express,
            ks.address(),
            session_root,
        )
        .unwrap()
        .with_owner_account_idx(42);
        let cert = SessionDelegationCert::sign_offline(&mut ks, header, None)
            .expect("sign delegation cert");

        // L-23: In-memory tampering of header.version or header.max_seq == 0 MUST fail verify_offline!
        let mut bad_ver = cert.clone();
        bad_ver.header.version = 99;
        assert!(bad_ver.verify_offline(chain_id, 15).is_err());
        let mut bad_seq = cert.clone();
        bad_seq.header.max_seq = 0;
        assert!(bad_seq.verify_offline(chain_id, 15).is_err());

        // M-22 / H-28: Stateful cert activation burns owner leaf + cert_id (rejecting replay) and
        // enforces HybridDual pins across BOTH SpentLeafRegistry and UssVerifierKeyStore!
        let mut leaf_reg = crate::ots_sig::SpentLeafRegistry::default();
        let mut seen_certs = BTreeSet::new();
        let mut tracker = SessionCapTracker::from_verified_cert_stateful(
            &cert,
            chain_id,
            15,
            &mut leaf_reg,
            None,
            &mut seen_certs,
        )
        .expect("first stateful activation succeeds");
        assert!(
            SessionCapTracker::from_verified_cert_stateful(
                &cert,
                chain_id,
                15,
                &mut leaf_reg,
                None,
                &mut seen_certs,
            )
            .is_err(),
            "M-22: replaying delegation cert into a fresh tracker must fail closed"
        );
        let mut pinned_reg = crate::ots_sig::SpentLeafRegistry::default();
        pinned_reg
            .set_required_auth_tier(cert.header.owner_address, crate::ots_sig::AuthTier::HybridDual)
            .unwrap();
        let mut seen2 = BTreeSet::new();
        assert!(
            cert.verify_and_burn_stateful(chain_id, 15, &mut pinned_reg, None, &mut seen2)
                .is_err(),
            "M-22: HybridDual-pinned account must reject OTS-only delegation cert"
        );

        // L-22: After revoke() without epoch, an independently provable stateless violation (wrong shard)
        // MUST still emit a slashable Breach instead of non-slashable PreRevocationSpend!
        tracker.revoke();
        let tx = CompactFastTx {
            sender_idx: 42,
            recipient_idx: 99,
            amount: 50,
            nonce: 1,
            flags: 0,
        }
        .to_bytes();
        let bad_shard_sig = hot
            .sign_spend(&cert.cert_id(), SessionLane::Express, 9, 15, 50, 1, &tx)
            .unwrap();
        let err = tracker
            .check_and_record_spend_with_lane(
                SessionLane::Express,
                9,
                15,
                50,
                1,
                &tx,
                &bad_shard_sig,
            )
            .expect_err("wrong shard after revoke() must fail");
        let breach = err
            .into_breach()
            .expect("L-22: stateless shard mismatch after revoke() must still emit slashable Breach");
        assert_eq!(breach.breach_kind, DelegationBreachKind::ShardMismatch);
        breach.verify().expect("L-22 breach proof must verify");

        // L-21: Non-canonical field elements (>= PRIME_P) MUST be rejected by bisection helpers!
        assert!(bisect_invalid_tx(&[PRIME_P], &[0], 7).is_err());
        assert!(bisect_invalid_tx(&[0], &[PRIME_P], 7).is_err());
        assert!(bisect_invalid_tx_anchored(0, &[PRIME_P], &[0], 7).is_err());
        assert!(bisect_invalid_tx_anchored(0, &[0], &[PRIME_P], 7).is_err());

        drop(hot);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&wal_path, fs::Permissions::from_mode(0o644)).unwrap();
            assert!(
                HotSessionOtsTree::open_persistent_encrypted(&wal_path, Some(b"pw123")).is_err(),
                "L-20: world-readable hot WAL must fail closed"
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r12_h04_h06_l05_session_regressions() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_r12_h04_h06_l05_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let ks_dir = dir.join("cold_ks");
        let wal_path = dir.join("hot_sess.wal");
        let mut ks = OtsKeystoreWal::create_offline(
            &ks_dir,
            Network::Mainnet,
            4,
            Some(b"r12-cold-pw"),
        )
        .unwrap();
        let mut hot = HotSessionOtsTree::create_persistent_encrypted(&wal_path, Some(b"r12-hot-pw"))
            .unwrap();

        // H-06: On mainnet builds, plaintext create_persistent / open_persistent / None passphrase
        // MUST fail closed.
        #[cfg(feature = "mainnet")]
        {
            let plain_wal = dir.join("plain_hot.wal");
            assert!(
                HotSessionOtsTree::create_persistent(&plain_wal).is_err(),
                "H-06: mainnet must reject plaintext create_persistent"
            );
            assert!(
                HotSessionOtsTree::create_persistent_encrypted(&plain_wal, None).is_err(),
                "H-06: mainnet must reject None passphrase in create_persistent_encrypted"
            );
            assert!(
                HotSessionOtsTree::open_persistent(&wal_path).is_err(),
                "H-06: mainnet must reject plaintext open_persistent"
            );
        }

        let chain_id = Network::Mainnet.chain_id();
        let header = SessionDelegationHeader::new(
            chain_id,
            3,
            10,
            20,
            100_000,
            16,
            SessionLane::Express,
            ks.address(),
            hot.session_key_root(),
        )
        .unwrap()
        .with_owner_account_idx(7);
        let cert = SessionDelegationCert::sign_offline(&mut ks, header, None).unwrap();
        let mut tracker = SessionCapTracker::from_verified_cert(&cert);
        let state_auth_key = [0xA5u8; 32];

        // Establish prior cumulative spend > 0 (seq=1, amount=25_000).
        let tx1 = CompactFastTx::new(7, 8, 25_000, 1, 0).unwrap().to_bytes();
        let sig1 = hot
            .sign_spend(&cert.cert_id(), SessionLane::Express, 3, 12, 25_000, 1, &tx1)
            .unwrap();
        tracker
            .check_and_record_spend_with_lane(SessionLane::Express, 3, 12, 25_000, 1, &tx1, &sig1)
            .expect("first valid spend must succeed");
        assert_eq!(tracker.cumulative_spent, 25_000);

        // H-04 Path 1: After prior spend > 0, a single tx exceeding max_spend_cap (150_000 > 100_000)
        // MUST emit a SpendCapExceeded proof that verifies BOTH statelessly (`verify()`) AND
        // statefully (`verify_with_state_commitment()`).
        let tx_big = CompactFastTx::new(7, 8, 150_000, 2, 0).unwrap().to_bytes();
        let sig_big = hot
            .sign_spend(&cert.cert_id(), SessionLane::Express, 3, 12, 150_000, 2, &tx_big)
            .unwrap();
        let big_breach = tracker
            .check_and_record_spend_with_lane(
                SessionLane::Express,
                3,
                12,
                150_000,
                2,
                &tx_big,
                &sig_big,
            )
            .expect_err("single-tx cap breach must fail")
            .into_breach()
            .expect("must emit slashable breach");
        assert_eq!(big_breach.breach_kind, DelegationBreachKind::SpendCapExceeded);
        assert_eq!(big_breach.prior_cumulative_spent, 0);
        big_breach
            .verify()
            .expect("H-04: single-tx SpendCapExceeded after prior spend must verify statelessly");
        let comm_big = tracker
            .sign_state_commitment_for_breach(&big_breach, &state_auth_key)
            .expect("state commitment for single-tx breach");
        big_breach
            .verify_with_state_commitment(&comm_big, &state_auth_key)
            .expect("H-04: single-tx SpendCapExceeded must also verify with state commitment");

        // H-04 Path 2: Malformed tx_bytes with claimed_amount > max_spend_cap MUST emit verifiable
        // TxAmountMismatch (never an unverifiable SpendCapExceeded).
        let bad_payload = [0xFFu8; 7];
        let sig_malformed = hot
            .sign_spend(&cert.cert_id(), SessionLane::Express, 3, 12, 500_000, 2, &bad_payload)
            .unwrap();
        let mal_breach = tracker
            .check_and_record_spend_with_lane(
                SessionLane::Express,
                3,
                12,
                500_000,
                2,
                &bad_payload,
                &sig_malformed,
            )
            .expect_err("malformed payload with huge claimed_amount must fail")
            .into_breach()
            .expect("must emit slashable breach");
        assert_eq!(mal_breach.breach_kind, DelegationBreachKind::TxAmountMismatch);
        mal_breach
            .verify()
            .expect("H-04: malformed tx_bytes with claimed_amount > cap must verify as TxAmountMismatch");

        // H-04 Path 3: Valid CompactFastTx with inner amount (1_000) != claimed_amount (500_000 > cap)
        // MUST emit verifiable TxAmountMismatch.
        let tx_small = CompactFastTx::new(7, 8, 1_000, 2, 0).unwrap().to_bytes();
        let sig_mismatch = hot
            .sign_spend(&cert.cert_id(), SessionLane::Express, 3, 12, 500_000, 2, &tx_small)
            .unwrap();
        let mis_breach = tracker
            .check_and_record_spend_with_lane(
                SessionLane::Express,
                3,
                12,
                500_000,
                2,
                &tx_small,
                &sig_mismatch,
            )
            .expect_err("mismatched claimed_amount > cap must fail")
            .into_breach()
            .expect("must emit slashable breach");
        assert_eq!(mis_breach.breach_kind, DelegationBreachKind::TxAmountMismatch);
        mis_breach
            .verify()
            .expect("H-04: inner amount mismatch with claimed_amount > cap must verify as TxAmountMismatch");

        // H-04 Path 4: Cumulative cap breach (single tx <= cap, but 25_000 + 80_000 > 100_000)
        // MUST emit stateful SpendCapExceeded rejected by verify() and accepted by verify_with_state_commitment().
        let tx_cum = CompactFastTx::new(7, 8, 80_000, 2, 0).unwrap().to_bytes();
        let sig_cum = hot
            .sign_spend(&cert.cert_id(), SessionLane::Express, 3, 12, 80_000, 2, &tx_cum)
            .unwrap();
        let cum_breach = tracker
            .check_and_record_spend_with_lane(
                SessionLane::Express,
                3,
                12,
                80_000,
                2,
                &tx_cum,
                &sig_cum,
            )
            .expect_err("cumulative cap breach must fail")
            .into_breach()
            .expect("must emit slashable breach");
        assert_eq!(cum_breach.breach_kind, DelegationBreachKind::SpendCapExceeded);
        assert_eq!(cum_breach.prior_cumulative_spent, 25_000);
        assert_eq!(cum_breach.observed_value, 105_000);
        assert!(cum_breach.verify().is_err());
        let comm_cum = tracker
            .sign_state_commitment_for_breach(&cum_breach, &state_auth_key)
            .expect("state commitment for cumulative breach");
        cum_breach
            .verify_with_state_commitment(&comm_cum, &state_auth_key)
            .expect("H-04: cumulative SpendCapExceeded must verify with state commitment");

        // L-05: Mutating public Vec fields on ImplicitSeqBatchSoA to mismatched lengths MUST NOT
        // panic in ordered_payload_digest / derive_post_commit_gamma and MUST return Err in
        // derive_implicit_limbs / try_ordered_payload_digest.
        let mut soa = ImplicitSeqBatchSoA::new(1, 0, 1, 0, vec![1, 2], vec![3, 4], vec![10, 20])
            .unwrap();
        let valid_digest = soa.ordered_payload_digest();
        soa.recipients.pop();
        let bad_digest = soa.ordered_payload_digest();
        assert_ne!(valid_digest, bad_digest);
        let _ = soa.derive_post_commit_gamma();
        assert!(soa.try_ordered_payload_digest().is_err());
        assert!(soa.derive_implicit_limbs(&BTreeMap::new()).is_err());

        drop(hot);
        drop(ks);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r14_h28_m18_m19_session_downgrade_fsync_and_revoked_breach_regressions() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_r14_h28_m18_m19_{}_{:016x}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        fs::create_dir_all(&dir).unwrap();
        let chain_id = Network::Testnet.chain_id();
        let mut ks =
            OtsKeystoreWal::create_offline(&dir, Network::Testnet, 4, Some(b"r14-pw")).unwrap();
        let mut hot =
            HotSessionOtsTree::create_persistent_encrypted(dir.join("hot.wal"), Some(b"hot-pw"))
                .unwrap();
        let header = SessionDelegationHeader::new(
            chain_id,
            0,
            10,
            20,
            100_000,
            10,
            SessionLane::Express,
            ks.address(),
            hot.session_key_root(),
        )
        .unwrap()
        .with_owner_account_idx(1);
        let cert = SessionDelegationCert::sign_offline(&mut ks, header, None).unwrap();

        // H-28: Pre-first-spend HybridDual account enrolled in UssVerifierKeyStore (while
        // SpentLeafRegistry has required_auth_tier == None) MUST be rejected by
        // verify_and_burn_stateful / from_verified_cert_stateful!
        let mut uss_store = crate::uss_it::UssVerifierKeyStore::new(1).unwrap();
        let params = crate::uss_it::UssParams::full_dishonest_majority(4).unwrap();
        let hybrid_share = crate::uss_it::UssVerifierShare::from_raw_with_tier(
            0,
            1,
            params,
            [1u128; crate::uss_it::USS_NUM_POLYS],
            crate::ots_sig::AuthTier::HybridDual.to_u8(),
        )
        .unwrap();
        uss_store
            .install_share(*cert.header.owner_address.as_bytes(), hybrid_share)
            .unwrap();

        let mut fresh_leaf_reg = crate::ots_sig::SpentLeafRegistry::default();
        assert_eq!(
            fresh_leaf_reg.required_auth_tier(&cert.header.owner_address),
            None
        );
        let mut seen = BTreeSet::new();
        assert!(
            SessionCapTracker::from_verified_cert_stateful_validator(
                &cert,
                chain_id,
                15,
                &mut fresh_leaf_reg,
                &uss_store,
                &mut seen,
            )
            .is_err(),
            "H-28: pre-first-spend HybridDual account in UssVerifierKeyStore must reject OTS-only delegation"
        );
        assert!(
            seen.is_empty(),
            "H-28: rejected delegation cert must not be inserted into seen_certs"
        );

        // M-18: Bare relative path (whose .parent() is empty "") must still sync "." cleanly on Unix.
        #[cfg(unix)]
        {
            sync_parent_dir_session(Path::new("bare_relative_hot_session.wal"))
                .expect("M-18: bare relative path must fsync current directory '.'");
        }

        // M-19: On a revoked session, a dishonest hot signer submitting a malformed payload or
        // mismatched inner tx amount with outer claimed amount <= max_spend_cap MUST STILL emit
        // a slashable DelegationCapBreachProof (NOT non-slashable PreRevocationSpend)!
        let mut tracker = SessionCapTracker::from_verified_cert(&cert);
        tracker.revoke_at_epoch(15);
        let bad_payload = b"not-a-valid-canonical-express-tx";
        let bad_sig = hot
            .sign_spend(&cert.cert_id(), SessionLane::Express, 0, 15, 50, 1, bad_payload)
            .unwrap();
        let err = tracker
            .check_and_record_spend_with_lane(
                SessionLane::Express,
                0,
                15,
                50,
                1,
                bad_payload,
                &bad_sig,
            )
            .expect_err("M-19: malformed payload on revoked session must fail");
        let breach = err
            .into_breach()
            .expect("M-19: malformed payload on revoked session MUST emit slashable breach proof");
        assert_eq!(breach.breach_kind, DelegationBreachKind::TxAmountMismatch);
        breach
            .verify()
            .expect("M-19: emitted stateless breach proof must verify");

        // Also test valid pre-revocation spend still returns non-slashable PreRevocationSpend!
        let valid_tx = CompactFastTx {
            sender_idx: 1,
            recipient_idx: 2,
            amount: 50,
            nonce: 2,
            flags: 0,
        }
        .to_bytes();
        let valid_sig = hot
            .sign_spend(&cert.cert_id(), SessionLane::Express, 0, 15, 50, 2, &valid_tx)
            .unwrap();
        let pre_rev = tracker
            .check_and_record_spend_with_lane(
                SessionLane::Express,
                0,
                15,
                50,
                2,
                &valid_tx,
                &valid_sig,
            )
            .expect_err("valid spend on revoked session must be rejected");
        assert!(
            matches!(pre_rev, SessionSpendError::PreRevocationSpend { .. }),
            "valid pre-revocation spend must remain non-slashable, got {pre_rev:?}"
        );

        drop(hot);
        drop(ks);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r15_high11_med7_low5_ots_session_security() {
        let ctx = ModeAPadContext {
            chain_id: 1,
            sender_idx: 9,
            shard_id: 0,
            epoch: 1,
            batch_seq: 1,
            start_page: 1,
        };
        let w0: u128 = 9u128 | (1u128 << 32) | (42u128 << 64);
        let limbs = [(w0, 1u128)];

        // MED-7: Reject r == 0, r >= PRIME_P, s_batch >= PRIME_P, and misordered/duplicate verifier_idx!
        assert!(
            mode_a_sign_sender_burst(
                ctx,
                &limbs,
                vec![ModeAPairwiseKey { verifier_idx: 0, r: 0, s_batch: 7 }]
            )
            .is_err(),
            "MED-7: r == 0 must be rejected"
        );
        assert!(
            mode_a_sign_sender_burst(
                ctx,
                &limbs,
                vec![ModeAPairwiseKey { verifier_idx: 0, r: PRIME_P, s_batch: 7 }]
            )
            .is_err(),
            "MED-7: r >= PRIME_P must be rejected"
        );
        assert!(
            mode_a_sign_sender_burst(
                ctx,
                &limbs,
                vec![ModeAPairwiseKey { verifier_idx: 0, r: 5, s_batch: PRIME_P }]
            )
            .is_err(),
            "MED-7: s_batch >= PRIME_P must be rejected"
        );
        assert!(
            mode_a_sign_sender_burst(
                ctx,
                &limbs,
                vec![
                    ModeAPairwiseKey { verifier_idx: 0, r: 5, s_batch: 7 },
                    ModeAPairwiseKey { verifier_idx: 0, r: 9, s_batch: 11 },
                ]
            )
            .is_err(),
            "MED-7: duplicate verifier_idx must be rejected"
        );
        assert!(
            mode_a_sign_sender_burst(
                ctx,
                &limbs,
                vec![
                    ModeAPairwiseKey { verifier_idx: 1, r: 5, s_batch: 7 },
                    ModeAPairwiseKey { verifier_idx: 0, r: 9, s_batch: 11 },
                ]
            )
            .is_err(),
            "MED-7: out-of-order verifier_idx must be rejected"
        );

        // HIGH-11: Valid move-only keys succeed and are consumed by value.
        let auth = mode_a_sign_sender_burst(
            ctx,
            &limbs,
            vec![
                ModeAPairwiseKey { verifier_idx: 0, r: 5, s_batch: 7 },
                ModeAPairwiseKey { verifier_idx: 1, r: 9, s_batch: 11 },
            ],
        )
        .unwrap();
        assert_eq!(auth.verifier_tags.len(), 2);

        // LOW-5: Reject symlinked parent directory when creating persistent HotSessionOtsTree.
        #[cfg(unix)]
        {
            let ts = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let base = std::env::temp_dir().join(format!("vrnm_r15_low5_{ts}"));
            let real_dir = base.join("real");
            let sym_dir = base.join("sym");
            let _ = fs::remove_dir_all(&base);
            fs::create_dir_all(&real_dir).unwrap();
            std::os::unix::fs::symlink(&real_dir, &sym_dir).unwrap();
            let res = HotSessionOtsTree::create_persistent_encrypted(
                sym_dir.join("hot.wal"),
                Some(b"r15-low5-pass"),
            );
            assert!(
                res.is_err(),
                "LOW-5: symlinked parent directory must be rejected"
            );
            let _ = fs::remove_dir_all(&base);
        }
    }
}
