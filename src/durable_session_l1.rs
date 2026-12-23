//! Session-Delegated Multi-Shard Crash-Safe `DurableKernel` L1 Engine (`SessionDelegatedDurableL1`).
//!
//! Combines three strictly layered, zero-compromise cryptographic and durability guarantees:
//! 1. **Cold Asymmetric Post-Quantum Root of Trust (`PqSignerKey` / WOTS+ Merkle)**:
//!    - Every account holds a real SHA3-256 WOTS+ Merkle keypair (`67` hash chains, zero elliptic
//!      curves, zero lattices).
//!    - Opening a high-speed session on shard `s` requires a full asymmetric WOTS+ signature over
//!      [`SessionDelegationPayload`] binding `(version, chain_id, shard_id, account_id, session_id,
//!      start_epoch, expiry_epoch, max_spend_cap_vern, nonce_floor, nonce_ceil, cw_mac_key_commitment)`.
//!    - Cold WOTS+ leaf indices are burned monotonically per account to block delegation replay.
//! 2. **Information-Theoretic Per-Tx Authentication (`F_(2^127 - 1)` Carter-Wegman MAC + AVX-512IFMA)**:
//!    - Every single transaction inside an active session is authenticated with a canonical 127-bit
//!      Carter-Wegman MAC over `F_(2^127 - 1)` using per-session keys `(r1, r2)` and a unique,
//!      strictly monotonically consumed per-`(session_id, tx_nonce)` one-time pad `s` drawn from
//!      136-pad `BLAKE3` pages (4 pads per 64-byte output block).
//!    - Verified in 8-lane AVX-512IFMA SIMD via [`crate::simd_field::verify_wc_tx_batch_8x`] with
//!      strict monotonic nonces, checked cumulative spend caps, epoch bounds, cross-shard domain
//!      separation, checked balance accounting, and exact supply conservation (`sum + burned == genesis`).
//!    - Zero state mutation on ANY verification or execution error (atomic wave staging).
//! 3. **Real Multi-Shard Parallel `vernam_persist::DurableKernel` + `fsync` + Cold Reboot Verify**:
//!    - Shards execute and commit in parallel across CPU cores via `std::thread::scope` (zero
//!      external runtime crates).
//!    - Every wave writes an immutable (`create_new`) CW-MAC-authenticated shard state snapshot
//!      (`session_state_{seq}.bin` + `sync_all`, next to the kernel's own files) and anchors its
//!      `wave_state_root` (committing the snapshot BLAKE3 digest and an AVX-512IFMA `F_(2^127 - 1)`
//!      polynomial commitment over all wave transactions) inside a real `vernam_persist::DurableKernel`
//!      commit gated by a real 3-of-4 BFT committee WOTS+ `VerifiedQuorumCert<PhaseHeaderFinality>`,
//!      atomic `MANIFEST.current`, `MANIFEST.anchor`, `sync_all()`, and read-back verification.
//!    - Cold reboot recovery drops all in-memory handles, reopens every shard's `DurableKernel` from
//!      disk via `DurableKernel::open_existing`, verifies the rotating CW-MAC and BFT-anchored
//!      `wave_state_root`, and restores exact account balances, session nonces, and spend caps.
//!
//! Zero external crate dependencies, zero `unsafe` code, zero em/en dashes.

use std::collections::BTreeSet;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use vernam_mem::{volatile_zero_bytes, volatile_zero_u128};
use vernam_persist::{
    AccountId, DurableKernel, PersistError, RotatingManifestKey, WaveProposal,
};
use vernam_primitives::bft_sm::{BftParams, compute_bft_params};
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{PRIME_P, add_mod, mul_mod, reduce};
use vernam_primitives::keccak256::{Sha3_256, ct_eq_32, sha3_256};
use vernam_primitives::proof_tokens::{
    MAX_OTS_MERKLE_DEPTH, PhaseHeaderFinality, PqSignature, PqSignerKey, QuorumVoteInput,
    VerifiedQuorumCert, compute_committee_root, derive_signer_addr, verify_pq_signature,
};
use vernam_primitives::supply::{MIN_BASE_FEE_VERN, split_fee_burn};

use crate::blake3::Domain;
use crate::field::fill_os_random;
use crate::keccak::Shake256Xof;
use crate::simd_field::{
    active_field_simd_backend, horner_stride8_batch_f127, precompute_r_pows_8,
    verify_wc_tx_batch_8x,
};
use crate::storage::detect_filesystem_type;

/// Canonical version for [`SessionDelegationPayload`].
pub const SESSION_CERT_VERSION: u16 = 1;

/// Canonical version/flags word for [`SessionTx`].
pub const SESSION_TX_VERSION: u16 = 1;

/// 14-bit injective domain constant embedded in bits `112..126` of `w0` (`< 2^14`).
const SESSION_TX_DOMAIN_14: u16 = 0x2A01;

/// Maximum per-session `tx_nonce` value (`< 2^48`, 281 trillion txs per session).
pub const MAX_SESSION_NONCE: u64 = (1u64 << 48) - 1;

/// Maximum per-tx `fee_vern` encodable in `w1` (`< 2^56`, > 34x total 21M VRNM max supply).
pub const MAX_SESSION_FEE_VERN: u64 = (1u64 << 56) - 1;

/// Number of unique 128-bit pads per page (`136 * 16 = 2,176 = 34 * 64` bytes, i.e. 34 full `BLAKE3`
/// output blocks with zero wasted bytes).
const PAD_PAGE_LEN: usize = 136;

/// Magic header for immutable CW-MAC-authenticated shard state snapshots (`session_state_{seq}.bin`).
const SHARD_STATE_MAGIC: [u8; 8] = *b"VRNMSL1S";
/// Version 2 replaced SHA3-256 with BLAKE3 in the pads, snapshot digest, and state root.
const SHARD_STATE_FORMAT_VERSION: u16 = 2;
/// Directory of the shard's `DurableKernel`, which also holds the shard state snapshots.
///
/// `DurableKernel` syncs this directory after writing its own payloads and before it renames
/// `MANIFEST.current`. That also makes the snapshot's directory entry durable before anything can
/// refer to it, so a wave needs no directory sync of its own.
const KERNEL_DIR: &str = "kernel";

/// Path of the shard state snapshot for `seq`.
fn snapshot_path(shard_dir: &Path, seq: u64) -> PathBuf {
    shard_dir
        .join(KERNEL_DIR)
        .join(format!("session_state_{seq}.bin"))
}

const SESSION_PAD_PAGE: Domain = Domain::new("Vernam durable session pad page V2");
const WAVE_POLY_CHALLENGE: Domain = Domain::new("Vernam durable wave polynomial challenge V2");
const WAVE_POLY_DIGEST: Domain = Domain::new("Vernam durable wave polynomial digest V2");
const SNAPSHOT_BODY: Domain = Domain::new("Vernam durable snapshot body V2");
const SHARD_STATE_ROOT: Domain = Domain::new("Vernam durable shard state root V2");

/// Baseline Track G numbers for honest speedup comparison in benchmark reports.
pub const TRACK_G_ORIG_TPS: f64 = 2_140.0;
pub const TRACK_G_NVME_TPS: f64 = 12_584.0;
pub const TRACK_G_TMPFS_TPS: f64 = 14_304.0;

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by [`SessionDelegatedShard`] and [`SessionDelegatedDurableL1`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DurableSessionError {
    InvalidConfig(&'static str),
    ChainIdMismatch { expected: u64, got: u64 },
    ShardIdMismatch { expected: u16, got: u16 },
    InvalidVersion { expected: u16, got: u16 },
    InvalidAccountId(u32),
    SelfTransfer(u32),
    ZeroAmount,
    FeeBelowMinimum { fee: u64, min: u64 },
    FeeOutOfRange(u64),
    NonceOutOfRange(u64),
    NonCanonicalFieldElement,
    OwnerPubkeyMismatch,
    WotsLeafAlreadyUsed { account_id: u32, leaf: u64 },
    InvalidWotsSignature,
    KeyCommitmentMismatch,
    DuplicateSessionId(u32),
    UnknownSession(u32),
    SessionOwnerMismatch { session_id: u32, expected: u32, got: u32 },
    SessionRevoked(u32),
    SessionExpired { current_epoch: u64, start_epoch: u64, expiry_epoch: u64 },
    NonceMismatch { session_id: u32, expected: u64, got: u64 },
    NonceCeilingExceeded { session_id: u32, nonce: u64, ceil: u64 },
    SpendCapExceeded { session_id: u32, attempted: u64, cap: u64 },
    InvalidCwMac { tx_index: usize },
    InsufficientBalance { account_id: u32, available: u64, required: u64 },
    ArithmeticOverflow,
    SupplyConservationViolation { expected: u64, actual: u64 },
    CorruptSnapshot(String),
    SnapshotMacVerificationFailed,
    KernelAnchorMismatch,
    Persist(String),
    Io(String),
}

impl fmt::Display for DurableSessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for DurableSessionError {}

impl From<std::io::Error> for DurableSessionError {
    fn from(err: std::io::Error) -> Self {
        Self::Io(err.to_string())
    }
}

impl From<PersistError> for DurableSessionError {
    fn from(err: PersistError) -> Self {
        Self::Persist(format!("{err:?}"))
    }
}

// ============================================================================
// Cold WOTS+ Session Delegation & Secret Key Material
// ============================================================================

/// Canonical fixed-width payload signed by an account's cold post-quantum WOTS+ keypair
/// (`PqSignerKey`) to authorize a bounded high-speed CW-MAC session on one shard.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SessionDelegationPayload {
    pub version: u16,
    pub chain_id: u64,
    pub shard_id: u16,
    pub account_id: u32,
    pub session_id: u32,
    pub start_epoch: u64,
    pub expiry_epoch: u64,
    pub max_spend_cap_vern: u64,
    pub nonce_floor: u64,
    pub nonce_ceil: u64,
    pub cw_mac_key_commitment: [u8; 32],
}

/// Exact serialized byte length of [`SessionDelegationPayload`]:
/// `2 + 8 + 2 + 4 + 4 + 8 + 8 + 8 + 8 + 8 + 32 = 92` bytes.
pub const SESSION_PAYLOAD_BYTES: usize = 92;

impl SessionDelegationPayload {
    /// Serialize canonically in little-endian fixed-width format.
    pub fn to_canonical_bytes(&self) -> [u8; SESSION_PAYLOAD_BYTES] {
        let mut out = [0u8; SESSION_PAYLOAD_BYTES];
        let mut o = 0usize;
        let mut put = |s: &[u8]| {
            out[o..o + s.len()].copy_from_slice(s);
            o += s.len();
        };
        put(&self.version.to_le_bytes());
        put(&self.chain_id.to_le_bytes());
        put(&self.shard_id.to_le_bytes());
        put(&self.account_id.to_le_bytes());
        put(&self.session_id.to_le_bytes());
        put(&self.start_epoch.to_le_bytes());
        put(&self.expiry_epoch.to_le_bytes());
        put(&self.max_spend_cap_vern.to_le_bytes());
        put(&self.nonce_floor.to_le_bytes());
        put(&self.nonce_ceil.to_le_bytes());
        put(&self.cw_mac_key_commitment);
        debug_assert_eq!(o, SESSION_PAYLOAD_BYTES);
        out
    }

    /// Deserialize from canonical 92-byte representation.
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Self, DurableSessionError> {
        if bytes.len() != SESSION_PAYLOAD_BYTES {
            return Err(DurableSessionError::CorruptSnapshot(
                "SessionDelegationPayload length mismatch".to_string(),
            ));
        }
        let version = u16::from_le_bytes(bytes[0..2].try_into().unwrap());
        let chain_id = u64::from_le_bytes(bytes[2..10].try_into().unwrap());
        let shard_id = u16::from_le_bytes(bytes[10..12].try_into().unwrap());
        let account_id = u32::from_le_bytes(bytes[12..16].try_into().unwrap());
        let session_id = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
        let start_epoch = u64::from_le_bytes(bytes[20..28].try_into().unwrap());
        let expiry_epoch = u64::from_le_bytes(bytes[28..36].try_into().unwrap());
        let max_spend_cap_vern = u64::from_le_bytes(bytes[36..44].try_into().unwrap());
        let nonce_floor = u64::from_le_bytes(bytes[44..52].try_into().unwrap());
        let nonce_ceil = u64::from_le_bytes(bytes[52..60].try_into().unwrap());
        let mut cw_mac_key_commitment = [0u8; 32];
        cw_mac_key_commitment.copy_from_slice(&bytes[60..92]);
        Ok(Self {
            version,
            chain_id,
            shard_id,
            account_id,
            session_id,
            start_epoch,
            expiry_epoch,
            max_spend_cap_vern,
            nonce_floor,
            nonce_ceil,
            cw_mac_key_commitment,
        })
    }

    /// Domain-separated SHA3-256 signing digest signed by the cold WOTS+ key.
    pub fn signing_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_DURABLE_SESS_CERT_V1");
        h.update(&self.to_canonical_bytes());
        h.finalize()
    }
}

/// Real asymmetric post-quantum WOTS+ Merkle delegation certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SessionDelegationCert {
    pub payload: SessionDelegationPayload,
    pub owner_pubkey: [u8; 32],
    pub wots_sig: PqSignature,
}

impl SessionDelegationCert {
    /// Sign a [`SessionDelegationPayload`] using the owner's real cold `PqSignerKey` at `ots_leaf`.
    pub fn sign(
        owner_signer: &PqSignerKey,
        ots_leaf: u64,
        payload: SessionDelegationPayload,
    ) -> Result<Self, DurableSessionError> {
        let digest = payload.signing_digest();
        let wots_sig = owner_signer
            .sign_digest(ots_leaf, &digest)
            .map_err(|_| DurableSessionError::InvalidWotsSignature)?;
        Ok(Self {
            payload,
            owner_pubkey: owner_signer.public_key(),
            wots_sig,
        })
    }

    /// Verify the real asymmetric 67-chain SHA3-256 WOTS+ Merkle signature against `owner_pubkey`.
    pub fn verify_wots(&self) -> Result<[u8; 32], DurableSessionError> {
        let digest = self.payload.signing_digest();
        verify_pq_signature(&self.owner_pubkey, &digest, &self.wots_sig)
            .map_err(|_| DurableSessionError::InvalidWotsSignature)?;
        Ok(digest)
    }
}

/// Secret session MAC key material `(r1, r2, pad_seed)` bound to a [`SessionDelegationCert`]
/// via `cw_mac_key_commitment`. Volatile-zeroized on `Drop`.
pub struct SessionSecretKey {
    pub r1: u128,
    pub r2: u128,
    pub pad_seed: [u8; 32],
}

impl SessionSecretKey {
    /// Construct a validated session key with non-zero canonical `r1, r2 in [1, PRIME_P)`.
    pub fn new(r1: u128, r2: u128, pad_seed: [u8; 32]) -> Result<Self, DurableSessionError> {
        if r1 == 0 || r1 >= PRIME_P || r2 == 0 || r2 >= PRIME_P {
            return Err(DurableSessionError::NonCanonicalFieldElement);
        }
        Ok(Self { r1, r2, pad_seed })
    }

    /// Deterministically derive a fresh non-zero session key from a 32-byte master entropy seed
    /// and full session context `(chain_id, shard_id, account_id, session_id)`.
    pub fn derive_from_seed(
        seed: &[u8; 32],
        chain_id: u64,
        shard_id: u16,
        account_id: u32,
        session_id: u32,
    ) -> Self {
        let mut xof = Shake256Xof::new();
        xof.update(b"VRNM_DURABLE_SESS_SECRET_DERIVE_V1");
        xof.update(seed);
        xof.update(&chain_id.to_le_bytes());
        xof.update(&shard_id.to_le_bytes());
        xof.update(&account_id.to_le_bytes());
        xof.update(&session_id.to_le_bytes());
        let mut reader = xof.finalize_xof();
        let mut buf = [0u8; 64];
        reader.squeeze(&mut buf);

        let mut r1 = reduce(u128::from_le_bytes(buf[0..16].try_into().unwrap()));
        if r1 == 0 {
            r1 = 1;
        }
        let mut r2 = reduce(u128::from_le_bytes(buf[16..32].try_into().unwrap()));
        if r2 == 0 {
            r2 = 2;
        }
        let mut pad_seed = [0u8; 32];
        pad_seed.copy_from_slice(&buf[32..64]);
        volatile_zero_bytes(&mut buf);
        Self { r1, r2, pad_seed }
    }

    /// Explicit clone for provisioning both signer and verifier sides cleanly.
    pub fn duplicate(&self) -> Self {
        Self {
            r1: self.r1,
            r2: self.r2,
            pad_seed: self.pad_seed,
        }
    }

    /// Compute the canonical SHA3-256 `cw_mac_key_commitment` bound inside
    /// [`SessionDelegationPayload`].
    #[allow(clippy::too_many_arguments)]
    pub fn compute_commitment(
        &self,
        chain_id: u64,
        shard_id: u16,
        account_id: u32,
        session_id: u32,
        start_epoch: u64,
        expiry_epoch: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_DURABLE_SESS_KEY_COMMIT_V1");
        h.update(&chain_id.to_le_bytes());
        h.update(&shard_id.to_le_bytes());
        h.update(&account_id.to_le_bytes());
        h.update(&session_id.to_le_bytes());
        h.update(&start_epoch.to_le_bytes());
        h.update(&expiry_epoch.to_le_bytes());
        h.update(&self.r1.to_le_bytes());
        h.update(&self.r2.to_le_bytes());
        h.update(&self.pad_seed);
        h.finalize()
    }

    /// Authenticate a single [`SessionTx`] with its unique per-`(session_id, tx_nonce)` pad.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_tx(
        &self,
        chain_id: u64,
        shard_id: u16,
        session_id: u32,
        from: u32,
        to: u32,
        amount_vern: u64,
        fee_vern: u64,
        tx_nonce: u64,
    ) -> Result<SessionTx, DurableSessionError> {
        if tx_nonce > MAX_SESSION_NONCE {
            return Err(DurableSessionError::NonceOutOfRange(tx_nonce));
        }
        if fee_vern > MAX_SESSION_FEE_VERN {
            return Err(DurableSessionError::FeeOutOfRange(fee_vern));
        }
        let (w0, w1) = pack_session_tx_words(shard_id, to, amount_vern, fee_vern, tx_nonce);
        let pad = derive_single_pad(chain_id, shard_id, session_id, &self.pad_seed, tx_nonce);
        let cw_mac_tag = compute_cw_tag(self.r1, self.r2, w0, w1, pad);
        Ok(SessionTx {
            session_id,
            shard_id,
            flags: SESSION_TX_VERSION,
            from,
            to,
            amount_vern,
            fee_vern,
            tx_nonce,
            cw_mac_tag,
        })
    }

    /// Authenticate a contiguous batch of transactions starting at `start_nonce` using aligned
    /// 136-pad `BLAKE3` pages (zero wasted output bytes).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_tx_batch_into(
        &self,
        chain_id: u64,
        shard_id: u16,
        session_id: u32,
        from: u32,
        recipients: &[u32],
        amounts: &[u64],
        fees: &[u64],
        start_nonce: u64,
        out: &mut Vec<SessionTx>,
    ) -> Result<(), DurableSessionError> {
        let n = recipients.len();
        if amounts.len() != n || fees.len() != n {
            return Err(DurableSessionError::InvalidConfig(
                "sign_tx_batch_into slice length mismatch",
            ));
        }
        if n == 0 {
            return Ok(());
        }
        let end_nonce = start_nonce
            .checked_add((n - 1) as u64)
            .ok_or(DurableSessionError::ArithmeticOverflow)?;
        if end_nonce > MAX_SESSION_NONCE {
            return Err(DurableSessionError::NonceOutOfRange(end_nonce));
        }
        let mut pads = Vec::with_capacity(n);
        fill_pads_for_nonce_range(
            chain_id,
            shard_id,
            session_id,
            &self.pad_seed,
            start_nonce,
            n,
            &mut pads,
        );
        out.reserve(n);
        for i in 0..n {
            let fee = fees[i];
            if fee > MAX_SESSION_FEE_VERN {
                zeroize_u128_vec(&mut pads);
                return Err(DurableSessionError::FeeOutOfRange(fee));
            }
            let nonce = start_nonce + (i as u64);
            let (w0, w1) = pack_session_tx_words(shard_id, recipients[i], amounts[i], fee, nonce);
            let tag = compute_cw_tag(self.r1, self.r2, w0, w1, pads[i]);
            out.push(SessionTx {
                session_id,
                shard_id,
                flags: SESSION_TX_VERSION,
                from,
                to: recipients[i],
                amount_vern: amounts[i],
                fee_vern: fee,
                tx_nonce: nonce,
                cw_mac_tag: tag,
            });
        }
        zeroize_u128_vec(&mut pads);
        Ok(())
    }
}

impl Drop for SessionSecretKey {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.r1);
        volatile_zero_u128(&mut self.r2);
        volatile_zero_bytes(&mut self.pad_seed);
    }
}

impl fmt::Debug for SessionSecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SessionSecretKey")
            .field("r1", &"[REDACTED]")
            .field("r2", &"[REDACTED]")
            .field("pad_seed", &"[REDACTED]")
            .finish()
    }
}

// ============================================================================
// High-Speed Session Transaction & Pad Stream Helpers
// ============================================================================

/// Compact, L1d-friendly session-authenticated transaction (`56` bytes).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SessionTx {
    pub session_id: u32,
    pub shard_id: u16,
    pub flags: u16,
    pub from: u32,
    pub to: u32,
    pub amount_vern: u64,
    pub fee_vern: u64,
    pub tx_nonce: u64,
    pub cw_mac_tag: u128,
}

/// Injective packing of `(shard_id, to, amount_vern, fee_vern, tx_nonce)` into two canonical
/// `F_(2^127 - 1)` elements `(w0 < 2^126 < PRIME_P, w1 < 2^104)` compatible with
/// [`crate::simd_field::verify_wc_tx_batch_8x`].
#[inline(always)]
pub const fn pack_session_tx_words(
    shard_id: u16,
    to: u32,
    amount_vern: u64,
    fee_vern: u64,
    tx_nonce: u64,
) -> (u128, u128) {
    let w0 = (amount_vern as u128)
        | ((to as u128) << 64)
        | ((shard_id as u128) << 96)
        | ((SESSION_TX_DOMAIN_14 as u128) << 112);
    let w1 = (tx_nonce as u128) | ((fee_vern as u128) << 48);
    (w0, w1)
}

/// Evaluate canonical 127-bit Carter-Wegman MAC tag `(w0 * r1 + w1 * r2 + pad_s) mod (2^127 - 1)`.
#[inline(always)]
pub const fn compute_cw_tag(r1: u128, r2: u128, w0: u128, w1: u128, pad_s: u128) -> u128 {
    add_mod(add_mod(mul_mod(w0, r1), mul_mod(w1, r2)), pad_s)
}

#[inline]
fn zeroize_u128_vec(v: &mut [u128]) {
    for x in v.iter_mut() {
        volatile_zero_u128(x);
    }
}

/// Derive a full aligned page of `PAD_PAGE_LEN` (`136`) unique canonical `F_(2^127 - 1)` one-time
/// pads from `34` `BLAKE3` output blocks (zero wasted bytes).
#[inline]
fn derive_pad_page_136(
    chain_id: u64,
    shard_id: u16,
    session_id: u32,
    pad_seed: &[u8; 32],
    page_idx: u64,
    out_raw: &mut [u8; PAD_PAGE_LEN * 16],
) {
    let mut input = [0u8; 54];
    input[0..8].copy_from_slice(&chain_id.to_le_bytes());
    input[8..10].copy_from_slice(&shard_id.to_le_bytes());
    input[10..14].copy_from_slice(&session_id.to_le_bytes());
    input[14..46].copy_from_slice(pad_seed);
    input[46..54].copy_from_slice(&page_idx.to_le_bytes());
    SESSION_PAD_PAGE.fill(&input, out_raw);
    volatile_zero_bytes(&mut input);
}

#[inline]
fn derive_single_pad(
    chain_id: u64,
    shard_id: u16,
    session_id: u32,
    pad_seed: &[u8; 32],
    tx_nonce: u64,
) -> u128 {
    let page_idx = tx_nonce / (PAD_PAGE_LEN as u64);
    let slot = (tx_nonce % (PAD_PAGE_LEN as u64)) as usize;
    let mut raw = [0u8; PAD_PAGE_LEN * 16];
    derive_pad_page_136(chain_id, shard_id, session_id, pad_seed, page_idx, &mut raw);
    let off = slot * 16;
    let val = reduce(u128::from_le_bytes(raw[off..off + 16].try_into().unwrap()));
    volatile_zero_bytes(&mut raw);
    val
}

/// Fill `out` with exact canonical one-time pads for contiguous nonces
/// `[start_nonce .. start_nonce + count)`.
fn fill_pads_for_nonce_range(
    chain_id: u64,
    shard_id: u16,
    session_id: u32,
    pad_seed: &[u8; 32],
    start_nonce: u64,
    count: usize,
    out: &mut Vec<u128>,
) {
    out.clear();
    if count == 0 {
        return;
    }
    out.reserve(count);
    let mut raw = [0u8; PAD_PAGE_LEN * 16];
    let mut remaining = count;
    let mut cur_nonce = start_nonce;
    while remaining > 0 {
        let page_idx = cur_nonce / (PAD_PAGE_LEN as u64);
        let slot = (cur_nonce % (PAD_PAGE_LEN as u64)) as usize;
        let take = (PAD_PAGE_LEN - slot).min(remaining);
        derive_pad_page_136(chain_id, shard_id, session_id, pad_seed, page_idx, &mut raw);
        for k in 0..take {
            let off = (slot + k) * 16;
            let raw_u128 = u128::from_le_bytes(raw[off..off + 16].try_into().unwrap());
            out.push(reduce(raw_u128));
        }
        cur_nonce += take as u64;
        remaining -= take;
    }
    volatile_zero_bytes(&mut raw);
}

// ============================================================================
// Active Session & Shard State
// ============================================================================

/// Active authorized session stored inside a shard's L1d-hot session table.
struct ActiveSession {
    payload: SessionDelegationPayload,
    owner_pubkey: [u8; 32],
    cert_digest: [u8; 32],
    secret: SessionSecretKey,
    next_nonce: u64,
    spent_vern: u64,
    revoked: bool,
}

/// Reusable scratch buffers held per shard so steady-state waves perform zero heap allocations.
struct WaveScratch {
    w0: Vec<u128>,
    w1: Vec<u128>,
    pads: Vec<u128>,
    tags: Vec<u128>,
    all_w0: Vec<u128>,
    all_w1: Vec<u128>,
    // Per-session staged `(next_nonce, spent_vern)` indexed by `session_id` during wave staging.
    staged_touched_sessions: Vec<u32>,
    staged_next_nonce: Vec<u64>,
    staged_spent_vern: Vec<u64>,
    staged_session_seen: Vec<bool>,
    // Working copy of balances for atomic rollback-safe execution.
    work_balances: Vec<u64>,
    // Reusable serialization buffer for `session_state_{seq}.bin`.
    snap_buf: Vec<u8>,
}

impl WaveScratch {
    fn new() -> Self {
        Self {
            w0: Vec::new(),
            w1: Vec::new(),
            pads: Vec::new(),
            tags: Vec::new(),
            all_w0: Vec::new(),
            all_w1: Vec::new(),
            staged_touched_sessions: Vec::new(),
            staged_next_nonce: Vec::new(),
            staged_spent_vern: Vec::new(),
            staged_session_seen: Vec::new(),
            work_balances: Vec::new(),
            snap_buf: Vec::new(),
        }
    }

    fn reserve_for_wave(&mut self, max_txs: usize, num_accounts: usize, max_sessions: usize) {
        if self.w0.capacity() < max_txs {
            self.w0.reserve(max_txs - self.w0.len());
        }
        if self.w1.capacity() < max_txs {
            self.w1.reserve(max_txs - self.w1.len());
        }
        if self.pads.capacity() < max_txs {
            self.pads.reserve(max_txs - self.pads.len());
        }
        if self.tags.capacity() < max_txs {
            self.tags.reserve(max_txs - self.tags.len());
        }
        if self.all_w0.capacity() < max_txs {
            self.all_w0.reserve(max_txs - self.all_w0.len());
        }
        if self.all_w1.capacity() < max_txs {
            self.all_w1.reserve(max_txs - self.all_w1.len());
        }
        if self.work_balances.capacity() < num_accounts {
            self.work_balances
                .reserve(num_accounts - self.work_balances.len());
        }
        if self.staged_next_nonce.len() < max_sessions {
            self.staged_next_nonce.resize(max_sessions, 0);
            self.staged_spent_vern.resize(max_sessions, 0);
            self.staged_session_seen.resize(max_sessions, false);
        }
    }
}

/// Summary returned after an atomic, `fsync`-committed shard wave.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WaveCommitSummary {
    pub shard_id: u16,
    pub height: u64,
    pub manifest_seq: u64,
    pub txs_committed: usize,
    pub fees_burned_vern: u64,
    pub validator_fees_vern: u64,
    pub wave_state_root: [u8; 32],
    pub kernel_header_hash: [u8; 32],
}

/// Shard-local 4-validator BFT committee signing real WOTS+ `VerifiedQuorumCert<PhaseHeaderFinality>`
/// headers for `DurableKernel::commit_wave`.
pub struct ShardCommittee {
    pub signers: [PqSignerKey; 4],
    pub pubkeys: [[u8; 32]; 4],
    pub committee_root: [u8; 32],
    pub bft_params: BftParams,
    next_vote_leaf: u64,
}

impl ShardCommittee {
    /// Deterministically derive a canonical sorted 4-validator WOTS+ committee for `shard_id`.
    pub fn derive_for_shard(
        chain_id: u64,
        shard_id: u16,
        tree_height: u8,
    ) -> Result<Self, DurableSessionError> {
        if (tree_height as usize) > MAX_OTS_MERKLE_DEPTH {
            return Err(DurableSessionError::InvalidConfig(
                "committee tree_height exceeds MAX_OTS_MERKLE_DEPTH",
            ));
        }
        let make_seed = |vid: u8| -> [u8; 32] {
            let mut h = Sha3_256::new();
            h.update(b"VRNM_DURABLE_SHARD_COMM_V1");
            h.update(&chain_id.to_le_bytes());
            h.update(&shard_id.to_le_bytes());
            h.update(&[vid]);
            h.finalize()
        };
        let mut signers = [
            PqSignerKey::from_seed(make_seed(0), tree_height)
                .map_err(|_| DurableSessionError::InvalidConfig("val 0 keygen failed"))?,
            PqSignerKey::from_seed(make_seed(1), tree_height)
                .map_err(|_| DurableSessionError::InvalidConfig("val 1 keygen failed"))?,
            PqSignerKey::from_seed(make_seed(2), tree_height)
                .map_err(|_| DurableSessionError::InvalidConfig("val 2 keygen failed"))?,
            PqSignerKey::from_seed(make_seed(3), tree_height)
                .map_err(|_| DurableSessionError::InvalidConfig("val 3 keygen failed"))?,
        ];
        for i in 1..4 {
            let mut j = i;
            while j > 0 && signers[j].public_key() < signers[j - 1].public_key() {
                signers.swap(j, j - 1);
                j -= 1;
            }
        }
        let pubkeys = [
            signers[0].public_key(),
            signers[1].public_key(),
            signers[2].public_key(),
            signers[3].public_key(),
        ];
        let committee_root = compute_committee_root(&pubkeys);
        let bft_params = compute_bft_params(4)
            .map_err(|_| DurableSessionError::InvalidConfig("bft params failed"))?;
        Ok(Self {
            signers,
            pubkeys,
            committee_root,
            bft_params,
            next_vote_leaf: 0,
        })
    }

    /// Sign and mint a real 3-of-4 BFT `VerifiedQuorumCert<PhaseHeaderFinality>` for a wave header.
    pub fn sign_and_mint_finality_qc(
        &mut self,
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        height: u64,
        view: u64,
        header_digest: [u8; 32],
    ) -> Result<VerifiedQuorumCert<PhaseHeaderFinality>, DurableSessionError> {
        let leaf = self.next_vote_leaf;
        let ctx = ReplayContext::new(chain_id, shard_id, epoch, 0, DomainTag::BftHeaderFinality);
        let votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: self.signers[0]
                    .sign_qc_vote(
                        leaf,
                        &ctx,
                        0,
                        height,
                        view,
                        &header_digest,
                        &self.committee_root,
                    )
                    .map_err(|_| DurableSessionError::InvalidWotsSignature)?,
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: self.signers[1]
                    .sign_qc_vote(
                        leaf,
                        &ctx,
                        1,
                        height,
                        view,
                        &header_digest,
                        &self.committee_root,
                    )
                    .map_err(|_| DurableSessionError::InvalidWotsSignature)?,
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: self.signers[2]
                    .sign_qc_vote(
                        leaf,
                        &ctx,
                        2,
                        height,
                        view,
                        &header_digest,
                        &self.committee_root,
                    )
                    .map_err(|_| DurableSessionError::InvalidWotsSignature)?,
            },
        ];
        let qc = VerifiedQuorumCert::verify_and_mint(
            ctx,
            height,
            view,
            header_digest,
            self.committee_root,
            self.bft_params,
            &self.pubkeys,
            &votes,
        )
        .map_err(|_| DurableSessionError::InvalidWotsSignature)?;
        self.next_vote_leaf = leaf + 1;
        Ok(qc)
    }
}

/// One independent crash-safe L1 shard owning a real [`vernam_persist::DurableKernel`],
/// L1d-hot flat account balances, cold-WOTS+-delegated CW-MAC sessions, and immutable
/// `fsync`-committed state snapshots anchored into `DurableKernel`'s `MANIFEST.current`.
pub struct SessionDelegatedShard {
    chain_id: u64,
    shard_id: u16,
    storage_dir: PathBuf,
    snapshot_mac_key: RotatingManifestKey,
    kernel: DurableKernel,
    committee: Option<ShardCommittee>,
    current_epoch: u64,
    fee_recipient: u32,
    genesis_supply: u64,
    total_burned: u64,
    tx_count_cumulative: u64,
    last_wave_state_root: [u8; 32],
    balances: Vec<u64>,
    account_pubkeys: Vec<[u8; 32]>,
    account_used_ots_leaves: Vec<BTreeSet<u64>>,
    sessions: Vec<Option<ActiveSession>>,
    scratch: WaveScratch,
}

impl SessionDelegatedShard {
    /// Initialize a fresh genesis shard backed by a real `DurableKernel` on disk.
    #[allow(clippy::too_many_arguments)]
    pub fn create_genesis(
        storage_dir: impl AsRef<Path>,
        chain_id: u64,
        shard_id: u16,
        committee: ShardCommittee,
        manifest_seed: [u8; 32],
        initial_epoch: u64,
        genesis_accounts: &[([u8; 32], u64)], // (owner_pubkey, balance)
    ) -> Result<Self, DurableSessionError> {
        if genesis_accounts.len() < 2 {
            return Err(DurableSessionError::InvalidConfig(
                "shard requires at least 2 accounts",
            ));
        }
        let dir = storage_dir.as_ref().to_path_buf();
        fs::create_dir_all(&dir)?;
        let kernel_dir = dir.join(KERNEL_DIR);

        let mut balances = Vec::with_capacity(genesis_accounts.len());
        let mut account_pubkeys = Vec::with_capacity(genesis_accounts.len());
        let mut kernel_genesis = Vec::with_capacity(genesis_accounts.len());
        let mut genesis_supply = 0u64;
        for &(pk, bal) in genesis_accounts {
            genesis_supply = genesis_supply
                .checked_add(bal)
                .ok_or(DurableSessionError::ArithmeticOverflow)?;
            balances.push(bal);
            account_pubkeys.push(pk);
            kernel_genesis.push((derive_signer_addr(&pk), bal));
        }

        let snapshot_seed = derive_snapshot_mac_seed(&manifest_seed, shard_id);
        let snapshot_mac_key = RotatingManifestKey::new(snapshot_seed);

        let kernel = DurableKernel::open_or_genesis_on_shard(
            &kernel_dir,
            chain_id,
            shard_id,
            committee.committee_root,
            manifest_seed,
            [0u8; 32],
            &kernel_genesis,
        )?;

        let account_used_ots_leaves = vec![BTreeSet::new(); genesis_accounts.len()];
        let mut shard = Self {
            chain_id,
            shard_id,
            storage_dir: dir,
            snapshot_mac_key,
            kernel,
            committee: Some(committee),
            current_epoch: initial_epoch,
            fee_recipient: 0,
            genesis_supply,
            total_burned: 0,
            tx_count_cumulative: 0,
            last_wave_state_root: [0u8; 32],
            balances,
            account_pubkeys,
            account_used_ots_leaves,
            sessions: Vec::new(),
            scratch: WaveScratch::new(),
        };

        // Persist immutable genesis session_state_0.bin + fsync so cold reboot at height 0 works!
        let genesis_root = compute_wave_state_root(
            chain_id,
            shard_id,
            0,
            initial_epoch,
            0,
            genesis_supply,
            0,
            &[0u8; 32],
            &[0u8; 32],
        );
        shard.last_wave_state_root = genesis_root;
        let _ = shard.write_and_fsync_snapshot(
            0,
            0,
            initial_epoch,
            0,
            0,
            0,
            genesis_root,
            &[0u8; 32],
            &shard.balances.clone(),
            None,
        )?;
        Ok(shard)
    }

    /// Cold-reboot recovery strictly from disk: reopens `DurableKernel::open_existing`, verifies
    /// `MANIFEST.current` + `MANIFEST.anchor` + payload digests, reads `session_state_{seq}.bin`,
    /// verifies its rotating salted CW-MAC and BFT-anchored `wave_state_root`, and asserts exact
    /// supply conservation.
    pub fn reopen_existing(
        storage_dir: impl AsRef<Path>,
        chain_id: u64,
        shard_id: u16,
        manifest_seed: [u8; 32],
        boot_nonce: [u8; 32],
        committee: Option<ShardCommittee>,
    ) -> Result<Self, DurableSessionError> {
        let dir = storage_dir.as_ref().to_path_buf();
        let kernel_dir = dir.join(KERNEL_DIR);
        let kernel = DurableKernel::open_existing(&kernel_dir, chain_id, manifest_seed, boot_nonce)?;
        if kernel.header().shard_id() != shard_id {
            return Err(DurableSessionError::ShardIdMismatch {
                expected: shard_id,
                got: kernel.header().shard_id(),
            });
        }

        let committed_height = kernel.header().height();
        let committed_seq = kernel.header().manifest_seq();
        let snapshot_seed = derive_snapshot_mac_seed(&manifest_seed, shard_id);
        let snapshot_mac_key = RotatingManifestKey::new(snapshot_seed);

        let raw = fs::read(snapshot_path(&dir, committed_seq))?;
        let decoded = decode_and_verify_snapshot(
            &raw,
            chain_id,
            shard_id,
            committed_seq,
            &snapshot_mac_key,
        )?;

        if decoded.height != committed_height {
            return Err(DurableSessionError::CorruptSnapshot(format!(
                "snapshot height {} != DurableKernel height {committed_height}",
                decoded.height
            )));
        }

        // For any committed wave (height > 0), verify that DurableKernel's BFT-signed
        // `state_{seq}.bin` contains THIS exact `wave_state_root`!
        if committed_height > 0 && !kernel.has_pop_nonce(&decoded.wave_state_root) {
            return Err(DurableSessionError::KernelAnchorMismatch);
        }

        // Verify exact supply conservation on reopened balances!
        let mut bal_sum = 0u64;
        for &b in &decoded.balances {
            bal_sum = bal_sum
                .checked_add(b)
                .ok_or(DurableSessionError::ArithmeticOverflow)?;
        }
        let actual_total = bal_sum
            .checked_add(decoded.total_burned)
            .ok_or(DurableSessionError::ArithmeticOverflow)?;
        if actual_total != decoded.genesis_supply {
            return Err(DurableSessionError::SupplyConservationViolation {
                expected: decoded.genesis_supply,
                actual: actual_total,
            });
        }

        // Prune any uncommitted orphan session_state_{k}.bin strictly above committed_seq.
        cleanup_orphan_session_snapshots(&kernel_dir, committed_seq)?;

        Ok(Self {
            chain_id,
            shard_id,
            storage_dir: dir,
            snapshot_mac_key,
            kernel,
            committee,
            current_epoch: decoded.epoch,
            fee_recipient: 0,
            genesis_supply: decoded.genesis_supply,
            total_burned: decoded.total_burned,
            tx_count_cumulative: decoded.tx_count_cumulative,
            last_wave_state_root: decoded.wave_state_root,
            balances: decoded.balances,
            account_pubkeys: decoded.account_pubkeys,
            account_used_ots_leaves: decoded.account_used_ots_leaves,
            sessions: decoded.sessions,
            scratch: WaveScratch::new(),
        })
    }

    #[inline(always)]
    pub const fn chain_id(&self) -> u64 {
        self.chain_id
    }

    #[inline(always)]
    pub const fn shard_id(&self) -> u16 {
        self.shard_id
    }

    #[inline(always)]
    pub const fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    #[inline(always)]
    pub fn set_epoch(&mut self, epoch: u64) {
        self.current_epoch = epoch;
    }

    #[inline(always)]
    pub fn height(&self) -> u64 {
        self.kernel.header().height()
    }

    #[inline(always)]
    pub fn manifest_seq(&self) -> u64 {
        self.kernel.header().manifest_seq()
    }

    #[inline(always)]
    pub const fn genesis_supply(&self) -> u64 {
        self.genesis_supply
    }

    #[inline(always)]
    pub const fn total_burned(&self) -> u64 {
        self.total_burned
    }

    #[inline(always)]
    pub const fn tx_count_cumulative(&self) -> u64 {
        self.tx_count_cumulative
    }

    #[inline(always)]
    pub const fn last_wave_state_root(&self) -> [u8; 32] {
        self.last_wave_state_root
    }

    #[inline(always)]
    pub fn kernel_header_hash(&self) -> [u8; 32] {
        self.kernel.header().compute_header_hash()
    }

    #[inline(always)]
    pub fn num_accounts(&self) -> usize {
        self.balances.len()
    }

    #[inline(always)]
    pub fn balance_of(&self, account_id: u32) -> Option<u64> {
        self.balances.get(account_id as usize).copied()
    }

    /// Return `(next_nonce, spent_vern, revoked)` for a registered session.
    pub fn session_status(&self, session_id: u32) -> Option<(u64, u64, bool)> {
        self.sessions
            .get(session_id as usize)
            .and_then(|s| s.as_ref())
            .map(|s| (s.next_nonce, s.spent_vern, s.revoked))
    }

    /// Verify exact supply conservation (`sum(balances) + total_burned == genesis_supply`).
    pub fn verify_supply_conservation(&self) -> Result<(), DurableSessionError> {
        let mut sum = 0u64;
        for &b in &self.balances {
            sum = sum
                .checked_add(b)
                .ok_or(DurableSessionError::ArithmeticOverflow)?;
        }
        let total = sum
            .checked_add(self.total_burned)
            .ok_or(DurableSessionError::ArithmeticOverflow)?;
        if total != self.genesis_supply {
            return Err(DurableSessionError::SupplyConservationViolation {
                expected: self.genesis_supply,
                actual: total,
            });
        }
        Ok(())
    }

    /// Pre-reserve reusable wave scratch buffers so steady-state waves avoid heap churn.
    pub fn reserve_for_wave(&mut self, max_txs: usize) {
        self.scratch
            .reserve_for_wave(max_txs, self.balances.len(), self.sessions.len());
    }

    /// Register a new high-speed session after performing FULL real post-quantum SHA3-256 WOTS+
    /// Merkle signature verification on [`SessionDelegationCert`], OTS leaf anti-replay burning,
    /// and constant-time key commitment verification.
    pub fn register_session(
        &mut self,
        cert: &SessionDelegationCert,
        secret: SessionSecretKey,
    ) -> Result<(), DurableSessionError> {
        let p = cert.payload;
        if p.version != SESSION_CERT_VERSION {
            return Err(DurableSessionError::InvalidVersion {
                expected: SESSION_CERT_VERSION,
                got: p.version,
            });
        }
        if p.chain_id != self.chain_id {
            return Err(DurableSessionError::ChainIdMismatch {
                expected: self.chain_id,
                got: p.chain_id,
            });
        }
        if p.shard_id != self.shard_id {
            return Err(DurableSessionError::ShardIdMismatch {
                expected: self.shard_id,
                got: p.shard_id,
            });
        }
        let acct = p.account_id as usize;
        if acct >= self.account_pubkeys.len() {
            return Err(DurableSessionError::InvalidAccountId(p.account_id));
        }
        if p.start_epoch > p.expiry_epoch
            || self.current_epoch < p.start_epoch
            || self.current_epoch > p.expiry_epoch
        {
            return Err(DurableSessionError::SessionExpired {
                current_epoch: self.current_epoch,
                start_epoch: p.start_epoch,
                expiry_epoch: p.expiry_epoch,
            });
        }
        if p.nonce_floor > p.nonce_ceil || p.nonce_ceil > MAX_SESSION_NONCE {
            return Err(DurableSessionError::NonceOutOfRange(p.nonce_ceil));
        }
        if p.max_spend_cap_vern == 0 {
            return Err(DurableSessionError::InvalidConfig(
                "max_spend_cap_vern must be > 0",
            ));
        }
        if !ct_eq_32(&cert.owner_pubkey, &self.account_pubkeys[acct]) {
            return Err(DurableSessionError::OwnerPubkeyMismatch);
        }
        if self.account_used_ots_leaves[acct].contains(&cert.wots_sig.leaf_index) {
            return Err(DurableSessionError::WotsLeafAlreadyUsed {
                account_id: p.account_id,
                leaf: cert.wots_sig.leaf_index,
            });
        }

        // Verify key canonical bounds and SHA3-256 commitment BEFORE trusting secret material.
        if secret.r1 == 0 || secret.r1 >= PRIME_P || secret.r2 == 0 || secret.r2 >= PRIME_P {
            return Err(DurableSessionError::NonCanonicalFieldElement);
        }
        let expected_commit = secret.compute_commitment(
            p.chain_id,
            p.shard_id,
            p.account_id,
            p.session_id,
            p.start_epoch,
            p.expiry_epoch,
        );
        if !ct_eq_32(&expected_commit, &p.cw_mac_key_commitment) {
            return Err(DurableSessionError::KeyCommitmentMismatch);
        }

        // Reject duplicate session_id.
        let sid = p.session_id as usize;
        if sid < self.sessions.len() && self.sessions[sid].is_some() {
            return Err(DurableSessionError::DuplicateSessionId(p.session_id));
        }

        // REAL FULL POST-QUANTUM SHA3-256 WOTS+ MERKLE SIGNATURE VERIFICATION!
        let cert_digest = cert.verify_wots()?;

        // All checks passed: burn cold WOTS+ leaf and install active session!
        self.account_used_ots_leaves[acct].insert(cert.wots_sig.leaf_index);
        if sid >= self.sessions.len() {
            self.sessions.resize_with(sid + 1, || None);
        }
        self.sessions[sid] = Some(ActiveSession {
            payload: p,
            owner_pubkey: cert.owner_pubkey,
            cert_digest,
            secret,
            next_nonce: p.nonce_floor,
            spent_vern: 0,
            revoked: false,
        });
        if self.scratch.staged_next_nonce.len() < self.sessions.len() {
            self.scratch.staged_next_nonce.resize(self.sessions.len(), 0);
            self.scratch.staged_spent_vern.resize(self.sessions.len(), 0);
            self.scratch
                .staged_session_seen
                .resize(self.sessions.len(), false);
        }
        Ok(())
    }

    /// Revoke an active session so no future transactions under `session_id` can ever execute.
    pub fn revoke_session(&mut self, session_id: u32) -> Result<(), DurableSessionError> {
        let slot = self
            .sessions
            .get_mut(session_id as usize)
            .and_then(|s| s.as_mut())
            .ok_or(DurableSessionError::UnknownSession(session_id))?;
        slot.revoked = true;
        Ok(())
    }

    /// Verify every transaction in `txs` (session rules, monotonic nonces, spend caps, AVX-512IFMA
    /// 8-lane `F_(2^127 - 1)` Carter-Wegman MACs with unique per-tx BLAKE3 one-time pads,
    /// balance sufficiency, and exact supply conservation), then atomically persist to disk via
    /// immutable CW-MAC snapshot + real `DurableKernel::commit_wave` + real 3-of-4 BFT WOTS+ QC
    /// + real `fsync`.
    ///
    /// On ANY error, ZERO balances, ZERO session nonces/caps, and ZERO kernel state are mutated.
    pub fn commit_session_wave(
        &mut self,
        txs: &[SessionTx],
    ) -> Result<WaveCommitSummary, DurableSessionError> {
        let n = txs.len();
        if n == 0 {
            return Err(DurableSessionError::InvalidConfig(
                "session wave must contain at least 1 transaction",
            ));
        }
        if self.committee.is_none() {
            return Err(DurableSessionError::InvalidConfig(
                "shard committee required to mint finality QC",
            ));
        }

        let num_accounts = self.balances.len();
        let num_sessions = self.sessions.len();
        let current_epoch = self.current_epoch;
        let chain_id = self.chain_id;
        let shard_id = self.shard_id;

        self.scratch.reserve_for_wave(n, num_accounts, num_sessions);
        self.scratch.staged_touched_sessions.clear();
        self.scratch.all_w0.clear();
        self.scratch.all_w1.clear();
        self.scratch.work_balances.clear();
        self.scratch.work_balances.extend_from_slice(&self.balances);

        let mut wave_fees_burned = 0u64;
        let mut wave_validator_fees = 0u64;

        // Helper closure to clear staged_session_seen flags cleanly on exit.
        let stage_res: Result<(), DurableSessionError> = (|| {
            let mut idx = 0usize;
            while idx < n {
                let first_sid = txs[idx].session_id;
                let first_sid_usize = first_sid as usize;
                let sess = self
                    .sessions
                    .get(first_sid_usize)
                    .and_then(|s| s.as_ref())
                    .ok_or(DurableSessionError::UnknownSession(first_sid))?;

                if sess.revoked {
                    return Err(DurableSessionError::SessionRevoked(first_sid));
                }
                if current_epoch < sess.payload.start_epoch
                    || current_epoch > sess.payload.expiry_epoch
                {
                    return Err(DurableSessionError::SessionExpired {
                        current_epoch,
                        start_epoch: sess.payload.start_epoch,
                        expiry_epoch: sess.payload.expiry_epoch,
                    });
                }

                if !self.scratch.staged_session_seen[first_sid_usize] {
                    self.scratch.staged_session_seen[first_sid_usize] = true;
                    self.scratch.staged_next_nonce[first_sid_usize] = sess.next_nonce;
                    self.scratch.staged_spent_vern[first_sid_usize] = sess.spent_vern;
                    self.scratch.staged_touched_sessions.push(first_sid);
                }

                let run_start = idx;
                let run_start_nonce = self.scratch.staged_next_nonce[first_sid_usize];
                let mut cur_nonce = run_start_nonce;
                let mut cur_spent = self.scratch.staged_spent_vern[first_sid_usize];
                let owner_acct = sess.payload.account_id;
                let nonce_ceil = sess.payload.nonce_ceil;
                let max_cap = sess.payload.max_spend_cap_vern;

                self.scratch.w0.clear();
                self.scratch.w1.clear();
                self.scratch.tags.clear();

                // Process a contiguous run of transactions belonging to `first_sid` so we can
                // verify all of them in a single tight AVX-512IFMA 8-lane SIMD pass!
                while idx < n && txs[idx].session_id == first_sid {
                    let tx = txs[idx];
                    if tx.shard_id != shard_id {
                        return Err(DurableSessionError::ShardIdMismatch {
                            expected: shard_id,
                            got: tx.shard_id,
                        });
                    }
                    if tx.flags != SESSION_TX_VERSION {
                        return Err(DurableSessionError::InvalidVersion {
                            expected: SESSION_TX_VERSION,
                            got: tx.flags,
                        });
                    }
                    if tx.from != owner_acct {
                        return Err(DurableSessionError::SessionOwnerMismatch {
                            session_id: first_sid,
                            expected: owner_acct,
                            got: tx.from,
                        });
                    }
                    let from_idx = tx.from as usize;
                    let to_idx = tx.to as usize;
                    if from_idx >= num_accounts {
                        return Err(DurableSessionError::InvalidAccountId(tx.from));
                    }
                    if to_idx >= num_accounts {
                        return Err(DurableSessionError::InvalidAccountId(tx.to));
                    }
                    if from_idx == to_idx {
                        return Err(DurableSessionError::SelfTransfer(tx.from));
                    }
                    if tx.amount_vern == 0 {
                        return Err(DurableSessionError::ZeroAmount);
                    }
                    if tx.fee_vern < MIN_BASE_FEE_VERN {
                        return Err(DurableSessionError::FeeBelowMinimum {
                            fee: tx.fee_vern,
                            min: MIN_BASE_FEE_VERN,
                        });
                    }
                    if tx.fee_vern > MAX_SESSION_FEE_VERN {
                        return Err(DurableSessionError::FeeOutOfRange(tx.fee_vern));
                    }
                    if tx.tx_nonce > MAX_SESSION_NONCE {
                        return Err(DurableSessionError::NonceOutOfRange(tx.tx_nonce));
                    }
                    if tx.tx_nonce != cur_nonce {
                        return Err(DurableSessionError::NonceMismatch {
                            session_id: first_sid,
                            expected: cur_nonce,
                            got: tx.tx_nonce,
                        });
                    }
                    if tx.tx_nonce > nonce_ceil {
                        return Err(DurableSessionError::NonceCeilingExceeded {
                            session_id: first_sid,
                            nonce: tx.tx_nonce,
                            ceil: nonce_ceil,
                        });
                    }
                    if tx.cw_mac_tag >= PRIME_P {
                        return Err(DurableSessionError::NonCanonicalFieldElement);
                    }

                    // Checked spend-cap enforcement (blocks session key drain and u64 overflow).
                    let total_debit = tx
                        .amount_vern
                        .checked_add(tx.fee_vern)
                        .ok_or(DurableSessionError::ArithmeticOverflow)?;
                    let next_spent = cur_spent
                        .checked_add(total_debit)
                        .ok_or(DurableSessionError::ArithmeticOverflow)?;
                    if next_spent > max_cap {
                        return Err(DurableSessionError::SpendCapExceeded {
                            session_id: first_sid,
                            attempted: next_spent,
                            cap: max_cap,
                        });
                    }

                    // Checked balance transition on working L1d-hot flat balance slice.
                    let from_bal = self.scratch.work_balances[from_idx];
                    let new_from_bal = from_bal.checked_sub(total_debit).ok_or(
                        DurableSessionError::InsufficientBalance {
                            account_id: tx.from,
                            available: from_bal,
                            required: total_debit,
                        },
                    )?;
                    let to_bal = self.scratch.work_balances[to_idx];
                    let new_to_bal = to_bal
                        .checked_add(tx.amount_vern)
                        .ok_or(DurableSessionError::ArithmeticOverflow)?;
                    let (burned, val_share) = split_fee_burn(tx.fee_vern);
                    wave_fees_burned = wave_fees_burned
                        .checked_add(burned)
                        .ok_or(DurableSessionError::ArithmeticOverflow)?;
                    wave_validator_fees = wave_validator_fees
                        .checked_add(val_share)
                        .ok_or(DurableSessionError::ArithmeticOverflow)?;

                    self.scratch.work_balances[from_idx] = new_from_bal;
                    self.scratch.work_balances[to_idx] = new_to_bal;

                    let (w0, w1) = pack_session_tx_words(
                        tx.shard_id,
                        tx.to,
                        tx.amount_vern,
                        tx.fee_vern,
                        tx.tx_nonce,
                    );
                    self.scratch.w0.push(w0);
                    self.scratch.w1.push(w1);
                    self.scratch.tags.push(tx.cw_mac_tag);
                    self.scratch.all_w0.push(w0);
                    self.scratch.all_w1.push(w1);

                    cur_nonce = cur_nonce
                        .checked_add(1)
                        .ok_or(DurableSessionError::ArithmeticOverflow)?;
                    cur_spent = next_spent;
                    idx += 1;
                }

                // Derive unique per-(session_id, tx_nonce) one-time pads in 136-pad BLAKE3
                // pages and verify ALL tags in this run via 8-lane AVX-512IFMA CW-MAC verifier!
                let run_len = idx - run_start;
                fill_pads_for_nonce_range(
                    chain_id,
                    shard_id,
                    first_sid,
                    &sess.secret.pad_seed,
                    run_start_nonce,
                    run_len,
                    &mut self.scratch.pads,
                );
                let mac_res = verify_wc_tx_batch_8x(
                    sess.secret.r1,
                    sess.secret.r2,
                    &self.scratch.w0,
                    &self.scratch.w1,
                    &self.scratch.pads,
                    &self.scratch.tags,
                );
                // Scrub ephemeral one-time pads immediately after verification!
                zeroize_u128_vec(&mut self.scratch.pads);
                if let Err(rel_bad) = mac_res {
                    return Err(DurableSessionError::InvalidCwMac {
                        tx_index: run_start + rel_bad,
                    });
                }

                self.scratch.staged_next_nonce[first_sid_usize] = cur_nonce;
                self.scratch.staged_spent_vern[first_sid_usize] = cur_spent;
            }

            // Credit validator fee share to shard fee recipient.
            let fee_idx = self.fee_recipient as usize;
            if wave_validator_fees > 0 {
                self.scratch.work_balances[fee_idx] = self.scratch.work_balances[fee_idx]
                    .checked_add(wave_validator_fees)
                    .ok_or(DurableSessionError::ArithmeticOverflow)?;
            }

            // Enforce exact global supply conservation before touching disk!
            let next_total_burned = self
                .total_burned
                .checked_add(wave_fees_burned)
                .ok_or(DurableSessionError::ArithmeticOverflow)?;
            let mut bal_sum = 0u64;
            for &b in &self.scratch.work_balances {
                bal_sum = bal_sum
                    .checked_add(b)
                    .ok_or(DurableSessionError::ArithmeticOverflow)?;
            }
            let total_check = bal_sum
                .checked_add(next_total_burned)
                .ok_or(DurableSessionError::ArithmeticOverflow)?;
            if total_check != self.genesis_supply {
                return Err(DurableSessionError::SupplyConservationViolation {
                    expected: self.genesis_supply,
                    actual: total_check,
                });
            }
            Ok(())
        })();

        if let Err(err) = stage_res {
            for &sid in &self.scratch.staged_touched_sessions {
                self.scratch.staged_session_seen[sid as usize] = false;
            }
            self.scratch.staged_touched_sessions.clear();
            return Err(err);
        }

        // Compute fast AVX-512IFMA F_(2^127 - 1) polynomial commitment over all wave transactions!
        let new_height = self
            .kernel
            .header()
            .height()
            .checked_add(1)
            .ok_or(DurableSessionError::ArithmeticOverflow)?;
        let new_seq = self
            .kernel
            .header()
            .manifest_seq()
            .checked_add(1)
            .ok_or(DurableSessionError::ArithmeticOverflow)?;
        let next_total_burned = self.total_burned + wave_fees_burned;
        let next_tx_count = self
            .tx_count_cumulative
            .checked_add(n as u64)
            .ok_or(DurableSessionError::ArithmeticOverflow)?;

        let wave_poly_commit = compute_wave_poly_commitment(
            chain_id,
            shard_id,
            new_height,
            &self.last_wave_state_root,
            &self.scratch.all_w0,
            &self.scratch.all_w1,
        );

        // Build staged session overrides slice for snapshot serialization BEFORE committing to RAM.
        let staged_overrides: Vec<(u32, u64, u64)> = self
            .scratch
            .staged_touched_sessions
            .iter()
            .map(|&sid| {
                let s = sid as usize;
                (
                    sid,
                    self.scratch.staged_next_nonce[s],
                    self.scratch.staged_spent_vern[s],
                )
            })
            .collect();

        // Step 1 (Durability): Serialize immutable CW-MAC-authenticated `session_state_{new_seq}.bin`,
        // compute its BLAKE3 digest and deterministic `wave_state_root`, and write with `create_new`.
        // Step 2 makes it durable BEFORE `DurableKernel` advances `MANIFEST.current`!
        let balances_copy = self.scratch.work_balances.clone();
        let (wave_state_root, snapshot) = compute_snapshot_body_digest_and_write(
            &self.storage_dir,
            chain_id,
            shard_id,
            new_seq,
            new_height,
            current_epoch,
            self.genesis_supply,
            next_total_burned,
            next_tx_count,
            n as u64,
            &wave_poly_commit,
            &balances_copy,
            &self.account_pubkeys,
            &self.account_used_ots_leaves,
            &self.sessions,
            Some(&staged_overrides),
            &self.snapshot_mac_key,
            &mut self.scratch.snap_buf,
        )?;

        // Step 2 (Real DurableKernel + BFT WOTS+ QC + Atomic MANIFEST.current + fsync):
        // Anchor `wave_state_root` inside DurableKernel's `pop_submission` so it is persisted in
        // `state_{new_seq}.bin`, hashed into `aux_state_root` + `tx_root`, signed by 3-of-4 BFT
        // validators with real WOTS+ Merkle signatures, and committed atomically to `MANIFEST.current`!
        let mut proposal = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height,
            new_view: 0,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(self.fee_recipient),
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: Some((new_height - 1, new_height, wave_state_root)),
            circuit_ops: None,
            commit_checkpoint_mst: false,
            epoch_barrier: None,
        };

        let commit_res = std::thread::scope(|scope| -> Result<[u8; 32], DurableSessionError> {
            // The snapshot reaches the disk while the committee signs. Nothing signed here leaves
            // this process, and the kernel commits only after both have succeeded.
            let snapshot_sync = scope.spawn(move || snapshot.sync_all());
            let signed = (|| {
                let candidate = self.kernel.preview_candidate_header(&proposal)?;
                let header_digest = candidate.compute_header_hash();
                proposal.proposed_header_hash = header_digest;
                proposal.claimed_header_bytes = Some(candidate.to_canonical_bytes());

                self.committee
                    .as_mut()
                    .expect("checked committee is_some")
                    .sign_and_mint_finality_qc(
                        chain_id,
                        shard_id,
                        self.kernel.header().epoch(),
                        new_height,
                        0,
                        header_digest,
                    )
            })();
            snapshot_sync
                .join()
                .map_err(|_| DurableSessionError::Io("snapshot sync thread panicked".into()))??;
            let committed_header = self.kernel.commit_wave(&proposal, &signed?)?;
            Ok(committed_header.compute_header_hash())
        });

        let kernel_header_hash = match commit_res {
            Ok(h) => h,
            Err(err) => {
                // Clean up uncommitted snapshot file and staged markers (zero RAM mutation!).
                // A halted kernel may already have moved `MANIFEST.current` to `new_seq`, so its
                // snapshot stays: reopening needs it, or removes it as an orphan.
                if !self.kernel.is_io_halted() {
                    let _ = fs::remove_file(snapshot_path(&self.storage_dir, new_seq));
                }
                for &sid in &self.scratch.staged_touched_sessions {
                    self.scratch.staged_session_seen[sid as usize] = false;
                }
                self.scratch.staged_touched_sessions.clear();
                return Err(err);
            }
        };

        // Step 3 (Infallible in-memory swap strictly AFTER DurableKernel atomic commit + fsync!):
        std::mem::swap(&mut self.balances, &mut self.scratch.work_balances);
        for &(sid, next_nonce, spent_vern) in &staged_overrides {
            let s = sid as usize;
            if let Some(sess) = self.sessions[s].as_mut() {
                sess.next_nonce = next_nonce;
                sess.spent_vern = spent_vern;
            }
            self.scratch.staged_session_seen[s] = false;
        }
        self.scratch.staged_touched_sessions.clear();
        self.total_burned = next_total_burned;
        self.tx_count_cumulative = next_tx_count;
        self.last_wave_state_root = wave_state_root;

        Ok(WaveCommitSummary {
            shard_id,
            height: new_height,
            manifest_seq: new_seq,
            txs_committed: n,
            fees_burned_vern: wave_fees_burned,
            validator_fees_vern: wave_validator_fees,
            wave_state_root,
            kernel_header_hash,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn write_and_fsync_snapshot(
        &mut self,
        seq: u64,
        height: u64,
        epoch: u64,
        total_burned: u64,
        tx_count_cumulative: u64,
        wave_tx_count: u64,
        _placeholder_root: [u8; 32],
        wave_poly_commit: &[u8; 32],
        balances: &[u64],
        staged_overrides: Option<&[(u32, u64, u64)]>,
    ) -> Result<[u8; 32], DurableSessionError> {
        let (wave_state_root, snapshot) = compute_snapshot_body_digest_and_write(
            &self.storage_dir,
            self.chain_id,
            self.shard_id,
            seq,
            height,
            epoch,
            self.genesis_supply,
            total_burned,
            tx_count_cumulative,
            wave_tx_count,
            wave_poly_commit,
            balances,
            &self.account_pubkeys,
            &self.account_used_ots_leaves,
            &self.sessions,
            staged_overrides,
            &self.snapshot_mac_key,
            &mut self.scratch.snap_buf,
        )?;
        snapshot.sync_all()?;
        // Genesis has no kernel commit after it, so sync the snapshot's directory entry here, and
        // the entry of the kernel directory itself.
        File::open(self.storage_dir.join(KERNEL_DIR))?.sync_all()?;
        File::open(&self.storage_dir)?.sync_all()?;
        Ok(wave_state_root)
    }
}

// ============================================================================
// Multi-Shard Parallel Durable L1 Engine (`SessionDelegatedDurableL1`)
// ============================================================================

/// Multi-shard crash-safe L1 engine coordinating `S` independent [`SessionDelegatedShard`]
/// instances in parallel via `std::thread::scope` (zero external runtime crates).
pub struct SessionDelegatedDurableL1 {
    chain_id: u64,
    root_dir: PathBuf,
    manifest_seed: [u8; 32],
    shards: Vec<SessionDelegatedShard>,
}

impl SessionDelegatedDurableL1 {
    /// Create a fresh multi-shard genesis L1 under `root_dir`, partitioning `accounts_per_shard`
    /// across `num_shards` independent `DurableKernel` shard directories.
    pub fn create_genesis(
        root_dir: impl AsRef<Path>,
        chain_id: u64,
        num_shards: usize,
        committee_tree_height: u8,
        manifest_seed: [u8; 32],
        initial_epoch: u64,
        per_shard_genesis: &[Vec<([u8; 32], u64)>],
    ) -> Result<Self, DurableSessionError> {
        if num_shards == 0 || per_shard_genesis.len() != num_shards {
            return Err(DurableSessionError::InvalidConfig(
                "num_shards must match per_shard_genesis.len() and be >= 1",
            ));
        }
        let root = root_dir.as_ref().to_path_buf();
        fs::create_dir_all(&root)?;

        let shards = std::thread::scope(|s| -> Result<Vec<SessionDelegatedShard>, DurableSessionError> {
            let mut handles = Vec::with_capacity(num_shards);
            for shard_idx in 0..num_shards {
                let shard_dir = root.join(format!("shard_{shard_idx}"));
                let genesis_slice = &per_shard_genesis[shard_idx];
                handles.push(s.spawn(move || -> Result<SessionDelegatedShard, DurableSessionError> {
                    let sid = shard_idx as u16;
                    let committee =
                        ShardCommittee::derive_for_shard(chain_id, sid, committee_tree_height)?;
                    let shard_seed = derive_shard_manifest_seed(&manifest_seed, sid);
                    SessionDelegatedShard::create_genesis(
                        shard_dir,
                        chain_id,
                        sid,
                        committee,
                        shard_seed,
                        initial_epoch,
                        genesis_slice,
                    )
                }));
            }
            let mut out = Vec::with_capacity(num_shards);
            for h in handles {
                let shard = h
                    .join()
                    .map_err(|_| DurableSessionError::Io("shard genesis thread panicked".into()))??;
                out.push(shard);
            }
            Ok(out)
        })?;

        Ok(Self {
            chain_id,
            root_dir: root,
            manifest_seed,
            shards,
        })
    }

    /// Cold-reboot every shard strictly from disk in parallel via `DurableKernel::open_existing`
    /// and verify all rotating CW-MACs, BFT-anchored `wave_state_root`s, and supply conservation!
    pub fn reopen_existing(
        root_dir: impl AsRef<Path>,
        chain_id: u64,
        num_shards: usize,
        manifest_seed: [u8; 32],
        boot_nonce: [u8; 32],
    ) -> Result<Self, DurableSessionError> {
        let root = root_dir.as_ref().to_path_buf();
        let shards = std::thread::scope(|s| -> Result<Vec<SessionDelegatedShard>, DurableSessionError> {
            let mut handles = Vec::with_capacity(num_shards);
            for shard_idx in 0..num_shards {
                let shard_dir = root.join(format!("shard_{shard_idx}"));
                handles.push(s.spawn(move || -> Result<SessionDelegatedShard, DurableSessionError> {
                    let sid = shard_idx as u16;
                    let shard_seed = derive_shard_manifest_seed(&manifest_seed, sid);
                    SessionDelegatedShard::reopen_existing(
                        shard_dir, chain_id, sid, shard_seed, boot_nonce, None,
                    )
                }));
            }
            let mut out = Vec::with_capacity(num_shards);
            for h in handles {
                let shard = h
                    .join()
                    .map_err(|_| DurableSessionError::Io("shard reopen thread panicked".into()))??;
                out.push(shard);
            }
            Ok(out)
        })?;

        Ok(Self {
            chain_id,
            root_dir: root,
            manifest_seed,
            shards,
        })
    }

    #[inline(always)]
    pub fn num_shards(&self) -> usize {
        self.shards.len()
    }

    #[inline(always)]
    pub fn chain_id(&self) -> u64 {
        self.chain_id
    }

    #[inline(always)]
    pub fn root_dir(&self) -> &Path {
        &self.root_dir
    }

    #[inline(always)]
    pub fn shard(&self, shard_id: usize) -> &SessionDelegatedShard {
        &self.shards[shard_id]
    }

    #[inline(always)]
    pub fn shard_mut(&mut self, shard_id: usize) -> &mut SessionDelegatedShard {
        &mut self.shards[shard_id]
    }

    /// Pre-reserve reusable wave scratch buffers across all shards.
    pub fn reserve_all_shards(&mut self, max_txs_per_shard: usize) {
        for sh in &mut self.shards {
            sh.reserve_for_wave(max_txs_per_shard);
        }
    }

    /// Register batches of WOTS+ `SessionDelegationCert`s across all shards in parallel!
    pub fn register_sessions_parallel(
        &mut self,
        per_shard_certs: &mut [Vec<(SessionDelegationCert, SessionSecretKey)>],
    ) -> Result<usize, DurableSessionError> {
        if per_shard_certs.len() != self.shards.len() {
            return Err(DurableSessionError::InvalidConfig(
                "per_shard_certs.len() != num_shards",
            ));
        }
        std::thread::scope(|s| -> Result<usize, DurableSessionError> {
            let mut handles = Vec::with_capacity(self.shards.len());
            for (shard, certs) in self.shards.iter_mut().zip(per_shard_certs.iter_mut()) {
                handles.push(s.spawn(move || -> Result<usize, DurableSessionError> {
                    let mut count = 0usize;
                    for (cert, secret) in certs.drain(..) {
                        shard.register_session(&cert, secret)?;
                        count += 1;
                    }
                    Ok(count)
                }));
            }
            let mut total = 0usize;
            for h in handles {
                let c = h
                    .join()
                    .map_err(|_| DurableSessionError::Io("register session thread panicked".into()))??;
                total += c;
            }
            Ok(total)
        })
    }

    /// Execute, verify (AVX-512IFMA CW-MAC + BLAKE3 pad stream + spend caps + monotonic nonces +
    /// supply conservation), and durably commit (`session_state` + `DurableKernel::commit_wave` +
    /// 3-of-4 BFT WOTS+ QC + real `fsync`) one wave across ALL shards in parallel!
    pub fn commit_parallel_wave(
        &mut self,
        per_shard_txs: &[Vec<SessionTx>],
    ) -> Result<Vec<WaveCommitSummary>, DurableSessionError> {
        if per_shard_txs.len() != self.shards.len() {
            return Err(DurableSessionError::InvalidConfig(
                "per_shard_txs.len() != num_shards",
            ));
        }
        let num_shards = self.shards.len();
        std::thread::scope(|s| -> Result<Vec<WaveCommitSummary>, DurableSessionError> {
            let mut handles = Vec::with_capacity(num_shards);
            for (shard, txs) in self.shards.iter_mut().zip(per_shard_txs.iter()) {
                handles.push(s.spawn(move || shard.commit_session_wave(txs)));
            }
            let mut summaries = Vec::with_capacity(num_shards);
            for h in handles {
                let sum = h
                    .join()
                    .map_err(|_| DurableSessionError::Io("wave commit thread panicked".into()))??;
                summaries.push(sum);
            }
            Ok(summaries)
        })
    }

    /// Capture expected persisted checkpoints for all shards prior to cold-reboot verification.
    pub fn capture_reboot_expectations(&self) -> Vec<ShardRebootExpectation> {
        self.shards
            .iter()
            .map(|sh| {
                let sample_indices = [0usize, 1, sh.num_accounts() / 2, sh.num_accounts() - 1];
                let mut sample_balances = Vec::with_capacity(sample_indices.len());
                for idx in sample_indices {
                    if idx < sh.num_accounts() {
                        sample_balances.push((idx as u32, sh.balances[idx]));
                    }
                }
                ShardRebootExpectation {
                    shard_id: sh.shard_id,
                    height: sh.height(),
                    manifest_seq: sh.manifest_seq(),
                    genesis_supply: sh.genesis_supply,
                    total_burned: sh.total_burned,
                    tx_count_cumulative: sh.tx_count_cumulative,
                    wave_state_root: sh.last_wave_state_root,
                    kernel_header_hash: sh.kernel_header_hash(),
                    sample_balances,
                }
            })
            .collect()
    }

    /// Verify that this freshly reopened L1 matches every shard's pre-reboot checkpoint 100%.
    pub fn verify_against_expectations(
        &self,
        expected: &[ShardRebootExpectation],
    ) -> Result<(), DurableSessionError> {
        if self.shards.len() != expected.len() {
            return Err(DurableSessionError::CorruptSnapshot(
                "shard count mismatch after reboot".to_string(),
            ));
        }
        for (sh, exp) in self.shards.iter().zip(expected.iter()) {
            sh.verify_supply_conservation()?;
            if sh.shard_id != exp.shard_id
                || sh.height() != exp.height
                || sh.manifest_seq() != exp.manifest_seq
                || sh.genesis_supply != exp.genesis_supply
                || sh.total_burned != exp.total_burned
                || sh.tx_count_cumulative != exp.tx_count_cumulative
                || !ct_eq_32(&sh.last_wave_state_root, &exp.wave_state_root)
                || !ct_eq_32(&sh.kernel_header_hash(), &exp.kernel_header_hash)
            {
                return Err(DurableSessionError::CorruptSnapshot(format!(
                    "shard {} state mismatch after cold reboot",
                    exp.shard_id
                )));
            }
            for &(acct, exp_bal) in &exp.sample_balances {
                if sh.balance_of(acct) != Some(exp_bal) {
                    return Err(DurableSessionError::CorruptSnapshot(format!(
                        "shard {} account {acct} balance mismatch after cold reboot",
                        exp.shard_id
                    )));
                }
            }
        }
        Ok(())
    }

    /// Return the root manifest seed used for deriving shard seeds.
    pub const fn manifest_seed(&self) -> [u8; 32] {
        self.manifest_seed
    }
}

/// Captured pre-reboot state checkpoint for one shard.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShardRebootExpectation {
    pub shard_id: u16,
    pub height: u64,
    pub manifest_seq: u64,
    pub genesis_supply: u64,
    pub total_burned: u64,
    pub tx_count_cumulative: u64,
    pub wave_state_root: [u8; 32],
    pub kernel_header_hash: [u8; 32],
    pub sample_balances: Vec<(u32, u64)>,
}

// ============================================================================
// Deterministic Wave Commitment & Crash-Safe Snapshot Codec
// ============================================================================

fn derive_shard_manifest_seed(root_seed: &[u8; 32], shard_id: u16) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_SHARD_MANIFEST_SEED_V1");
    h.update(root_seed);
    h.update(&shard_id.to_le_bytes());
    h.finalize()
}

fn derive_snapshot_mac_seed(manifest_seed: &[u8; 32], shard_id: u16) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_SHARD_SNAP_MAC_SEED_V1");
    h.update(manifest_seed);
    h.update(&shard_id.to_le_bytes());
    h.finalize()
}

/// Fast AVX-512IFMA `F_(2^127 - 1)` universal polynomial commitment over all transactions in a wave,
/// bound with a Fiat-Shamir BLAKE3 challenge derived from `(chain_id, shard_id, height, prev_root)`.
fn compute_wave_poly_commitment(
    chain_id: u64,
    shard_id: u16,
    height: u64,
    prev_root: &[u8; 32],
    all_w0: &[u128],
    all_w1: &[u128],
) -> [u8; 32] {
    let mut input = [0u8; 58];
    input[0..8].copy_from_slice(&chain_id.to_le_bytes());
    input[8..10].copy_from_slice(&shard_id.to_le_bytes());
    input[10..18].copy_from_slice(&height.to_le_bytes());
    input[18..50].copy_from_slice(prev_root);
    input[50..58].copy_from_slice(&(all_w0.len() as u64).to_le_bytes());
    let challenge = WAVE_POLY_CHALLENGE.hash(&input);
    let mut g0 = reduce(u128::from_le_bytes(challenge[0..16].try_into().unwrap()));
    if g0 == 0 {
        g0 = 1;
    }
    let mut g1 = reduce(u128::from_le_bytes(challenge[16..32].try_into().unwrap()));
    if g1 == 0 {
        g1 = 2;
    }
    let (p0, r8_0) = precompute_r_pows_8(g0);
    let (p1, r8_1) = precompute_r_pows_8(g1);
    let acc0 = horner_stride8_batch_f127(all_w0, &p0, r8_0);
    let acc1 = horner_stride8_batch_f127(all_w1, &p1, r8_1);

    let mut out = [0u8; 40];
    out[0..16].copy_from_slice(&acc0.to_le_bytes());
    out[16..32].copy_from_slice(&acc1.to_le_bytes());
    out[32..40].copy_from_slice(&(all_w0.len() as u64).to_le_bytes());
    WAVE_POLY_DIGEST.hash(&out)
}

#[allow(clippy::too_many_arguments)]
fn compute_wave_state_root(
    chain_id: u64,
    shard_id: u16,
    height: u64,
    epoch: u64,
    total_burned: u64,
    genesis_supply: u64,
    tx_count_cumulative: u64,
    snapshot_body_digest: &[u8; 32],
    wave_poly_commit: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 114];
    buf[0..8].copy_from_slice(&chain_id.to_le_bytes());
    buf[8..10].copy_from_slice(&shard_id.to_le_bytes());
    buf[10..18].copy_from_slice(&height.to_le_bytes());
    buf[18..26].copy_from_slice(&epoch.to_le_bytes());
    buf[26..34].copy_from_slice(&total_burned.to_le_bytes());
    buf[34..42].copy_from_slice(&genesis_supply.to_le_bytes());
    buf[42..50].copy_from_slice(&tx_count_cumulative.to_le_bytes());
    buf[50..82].copy_from_slice(snapshot_body_digest);
    buf[82..114].copy_from_slice(wave_poly_commit);
    SHARD_STATE_ROOT.hash(&buf)
}

/// Serialize full shard state (balances, pubkeys, used WOTS+ leaves, active sessions + nonces +
/// spent caps) into `buf`, compute deterministic `wave_state_root`, authenticate with a fresh
/// salted rotating `OneTimeCwKey` MAC, and write immutably via `create_new(true)`.
///
/// The returned file is NOT durable yet: the caller must `sync_all()` it before `DurableKernel`
/// commits `seq`.
#[allow(clippy::too_many_arguments)]
fn compute_snapshot_body_digest_and_write(
    dir: &Path,
    chain_id: u64,
    shard_id: u16,
    seq: u64,
    height: u64,
    epoch: u64,
    genesis_supply: u64,
    total_burned: u64,
    tx_count_cumulative: u64,
    wave_tx_count: u64,
    wave_poly_commit: &[u8; 32],
    balances: &[u64],
    account_pubkeys: &[[u8; 32]],
    account_used_ots_leaves: &[BTreeSet<u64>],
    sessions: &[Option<ActiveSession>],
    staged_overrides: Option<&[(u32, u64, u64)]>,
    mac_key: &RotatingManifestKey,
    buf: &mut Vec<u8>,
) -> Result<([u8; 32], File), DurableSessionError> {
    buf.clear();
    let mut mac_salt = [0u8; 16];
    fill_os_random(&mut mac_salt);
    if mac_salt == [0u8; 16] {
        mac_salt[0] = 1;
    }

    // Header (114 bytes before body):
    // magic(8) + ver(2) + chain_id(8) + shard_id(2) + seq(8) + height(8) + epoch(8)
    // + genesis_supply(8) + total_burned(8) + tx_count_cumulative(8) + wave_tx_count(8)
    // + wave_poly_commit(32) + mac_salt(16) = 124 bytes.
    // Note: wave_state_root is derived deterministically from the exact serialized body bytes
    // (starting after the header), then appended along with the salted CW-MAC!
    buf.extend_from_slice(&SHARD_STATE_MAGIC);
    buf.extend_from_slice(&SHARD_STATE_FORMAT_VERSION.to_le_bytes());
    buf.extend_from_slice(&chain_id.to_le_bytes());
    buf.extend_from_slice(&shard_id.to_le_bytes());
    buf.extend_from_slice(&seq.to_le_bytes());
    buf.extend_from_slice(&height.to_le_bytes());
    buf.extend_from_slice(&epoch.to_le_bytes());
    buf.extend_from_slice(&genesis_supply.to_le_bytes());
    buf.extend_from_slice(&total_burned.to_le_bytes());
    buf.extend_from_slice(&tx_count_cumulative.to_le_bytes());
    buf.extend_from_slice(&wave_tx_count.to_le_bytes());
    buf.extend_from_slice(wave_poly_commit);
    buf.extend_from_slice(&mac_salt);

    let body_start = buf.len();
    buf.extend_from_slice(&(balances.len() as u32).to_le_bytes());
    for i in 0..balances.len() {
        buf.extend_from_slice(&balances[i].to_le_bytes());
        buf.extend_from_slice(&account_pubkeys[i]);
        let leaves = &account_used_ots_leaves[i];
        buf.extend_from_slice(&(leaves.len() as u32).to_le_bytes());
        for &leaf in leaves {
            buf.extend_from_slice(&leaf.to_le_bytes());
        }
    }

    let active_session_count = sessions.iter().filter(|s| s.is_some()).count();
    buf.extend_from_slice(&(sessions.len() as u32).to_le_bytes());
    buf.extend_from_slice(&(active_session_count as u32).to_le_bytes());
    for (sid_idx, slot) in sessions.iter().enumerate() {
        let Some(sess) = slot.as_ref() else {
            continue;
        };
        let mut next_nonce = sess.next_nonce;
        let mut spent_vern = sess.spent_vern;
        if let Some(ov) = staged_overrides {
            for &(ov_sid, ov_nonce, ov_spent) in ov {
                if ov_sid as usize == sid_idx {
                    next_nonce = ov_nonce;
                    spent_vern = ov_spent;
                    break;
                }
            }
        }
        buf.extend_from_slice(&sess.payload.to_canonical_bytes());
        buf.extend_from_slice(&sess.owner_pubkey);
        buf.extend_from_slice(&sess.cert_digest);
        buf.extend_from_slice(&sess.secret.r1.to_le_bytes());
        buf.extend_from_slice(&sess.secret.r2.to_le_bytes());
        buf.extend_from_slice(&sess.secret.pad_seed);
        buf.extend_from_slice(&next_nonce.to_le_bytes());
        buf.extend_from_slice(&spent_vern.to_le_bytes());
        buf.push(u8::from(sess.revoked));
    }

    let body_digest = SNAPSHOT_BODY.hash(&buf[body_start..]);
    let wave_state_root = compute_wave_state_root(
        chain_id,
        shard_id,
        height,
        epoch,
        total_burned,
        genesis_supply,
        tx_count_cumulative,
        &body_digest,
        wave_poly_commit,
    );
    buf.extend_from_slice(&wave_state_root);

    let key = mac_key.derive_key_for_seq_with_salt(chain_id, seq, &mac_salt)?;
    let ctx = ReplayContext::new(chain_id, shard_id, seq, 0, DomainTag::ManifestStorageMac);
    let mac = key
        .mac_context_bytes(&ctx, buf)
        .map_err(|_| DurableSessionError::SnapshotMacVerificationFailed)?;
    buf.extend_from_slice(&mac);

    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(snapshot_path(dir, seq))?;
    file.write_all(buf)?;
    Ok((wave_state_root, file))
}

struct DecodedSnapshot {
    height: u64,
    epoch: u64,
    genesis_supply: u64,
    total_burned: u64,
    tx_count_cumulative: u64,
    wave_state_root: [u8; 32],
    balances: Vec<u64>,
    account_pubkeys: Vec<[u8; 32]>,
    account_used_ots_leaves: Vec<BTreeSet<u64>>,
    sessions: Vec<Option<ActiveSession>>,
}

fn read_slice<'a>(bytes: &'a [u8], off: &mut usize, len: usize) -> Result<&'a [u8], DurableSessionError> {
    let end = off
        .checked_add(len)
        .ok_or_else(|| DurableSessionError::CorruptSnapshot("offset overflow".into()))?;
    if end > bytes.len() {
        return Err(DurableSessionError::CorruptSnapshot(
            "unexpected EOF in snapshot".into(),
        ));
    }
    let slice = &bytes[*off..end];
    *off = end;
    Ok(slice)
}

fn decode_and_verify_snapshot(
    raw: &[u8],
    expected_chain_id: u64,
    expected_shard_id: u16,
    expected_seq: u64,
    mac_key: &RotatingManifestKey,
) -> Result<DecodedSnapshot, DurableSessionError> {
    // Minimum size: header(124) + root(32) + mac(16) = 172 bytes.
    if raw.len() < 124 + 32 + 16 {
        return Err(DurableSessionError::CorruptSnapshot(
            "snapshot truncated".into(),
        ));
    }
    let mac_off = raw.len() - 16;
    let root_off = mac_off - 32;
    let mut mac = [0u8; 16];
    mac.copy_from_slice(&raw[mac_off..]);
    let mut stored_root = [0u8; 32];
    stored_root.copy_from_slice(&raw[root_off..mac_off]);

    let mut off = 0usize;
    let magic = read_slice(raw, &mut off, 8)?;
    if magic != SHARD_STATE_MAGIC {
        return Err(DurableSessionError::CorruptSnapshot("bad magic".into()));
    }
    let ver = u16::from_le_bytes(read_slice(raw, &mut off, 2)?.try_into().unwrap());
    if ver != SHARD_STATE_FORMAT_VERSION {
        return Err(DurableSessionError::InvalidVersion {
            expected: SHARD_STATE_FORMAT_VERSION,
            got: ver,
        });
    }
    let chain_id = u64::from_le_bytes(read_slice(raw, &mut off, 8)?.try_into().unwrap());
    let shard_id = u16::from_le_bytes(read_slice(raw, &mut off, 2)?.try_into().unwrap());
    let seq = u64::from_le_bytes(read_slice(raw, &mut off, 8)?.try_into().unwrap());
    let height = u64::from_le_bytes(read_slice(raw, &mut off, 8)?.try_into().unwrap());
    let epoch = u64::from_le_bytes(read_slice(raw, &mut off, 8)?.try_into().unwrap());
    let genesis_supply = u64::from_le_bytes(read_slice(raw, &mut off, 8)?.try_into().unwrap());
    let total_burned = u64::from_le_bytes(read_slice(raw, &mut off, 8)?.try_into().unwrap());
    let tx_count_cumulative =
        u64::from_le_bytes(read_slice(raw, &mut off, 8)?.try_into().unwrap());
    let _wave_tx_count = u64::from_le_bytes(read_slice(raw, &mut off, 8)?.try_into().unwrap());
    let mut wave_poly_commit = [0u8; 32];
    wave_poly_commit.copy_from_slice(read_slice(raw, &mut off, 32)?);
    let mut mac_salt = [0u8; 16];
    mac_salt.copy_from_slice(read_slice(raw, &mut off, 16)?);

    if chain_id != expected_chain_id {
        return Err(DurableSessionError::ChainIdMismatch {
            expected: expected_chain_id,
            got: chain_id,
        });
    }
    if shard_id != expected_shard_id {
        return Err(DurableSessionError::ShardIdMismatch {
            expected: expected_shard_id,
            got: shard_id,
        });
    }
    if seq != expected_seq {
        return Err(DurableSessionError::CorruptSnapshot(format!(
            "snapshot seq {seq} != expected {expected_seq}"
        )));
    }

    // Verify rotating salted CW-MAC over everything before the 16-byte MAC!
    let key = mac_key.derive_key_for_seq_with_salt(chain_id, seq, &mac_salt)?;
    let ctx = ReplayContext::new(chain_id, shard_id, seq, 0, DomainTag::ManifestStorageMac);
    key.verify_context_bytes(&ctx, &raw[..mac_off], &mac)
        .map_err(|_| DurableSessionError::SnapshotMacVerificationFailed)?;

    // Verify deterministic wave_state_root matches body bytes!
    let body_start = off;
    let body_digest = SNAPSHOT_BODY.hash(&raw[body_start..root_off]);
    let computed_root = compute_wave_state_root(
        chain_id,
        shard_id,
        height,
        epoch,
        total_burned,
        genesis_supply,
        tx_count_cumulative,
        &body_digest,
        &wave_poly_commit,
    );
    if !ct_eq_32(&computed_root, &stored_root) {
        return Err(DurableSessionError::CorruptSnapshot(
            "wave_state_root mismatch".into(),
        ));
    }

    let body = &raw[..root_off];
    let num_accounts = u32::from_le_bytes(read_slice(body, &mut off, 4)?.try_into().unwrap()) as usize;
    let mut balances = Vec::with_capacity(num_accounts);
    let mut account_pubkeys = Vec::with_capacity(num_accounts);
    let mut account_used_ots_leaves = Vec::with_capacity(num_accounts);
    for _ in 0..num_accounts {
        let bal = u64::from_le_bytes(read_slice(body, &mut off, 8)?.try_into().unwrap());
        let mut pk = [0u8; 32];
        pk.copy_from_slice(read_slice(body, &mut off, 32)?);
        let leaf_cnt =
            u32::from_le_bytes(read_slice(body, &mut off, 4)?.try_into().unwrap()) as usize;
        let mut leaves = BTreeSet::new();
        for _ in 0..leaf_cnt {
            let lf = u64::from_le_bytes(read_slice(body, &mut off, 8)?.try_into().unwrap());
            leaves.insert(lf);
        }
        balances.push(bal);
        account_pubkeys.push(pk);
        account_used_ots_leaves.push(leaves);
    }

    let table_len =
        u32::from_le_bytes(read_slice(body, &mut off, 4)?.try_into().unwrap()) as usize;
    let active_cnt =
        u32::from_le_bytes(read_slice(body, &mut off, 4)?.try_into().unwrap()) as usize;
    let mut sessions: Vec<Option<ActiveSession>> = Vec::with_capacity(table_len);
    sessions.resize_with(table_len, || None);

    for _ in 0..active_cnt {
        let payload = SessionDelegationPayload::from_canonical_bytes(read_slice(
            body,
            &mut off,
            SESSION_PAYLOAD_BYTES,
        )?)?;
        let mut owner_pubkey = [0u8; 32];
        owner_pubkey.copy_from_slice(read_slice(body, &mut off, 32)?);
        let mut cert_digest = [0u8; 32];
        cert_digest.copy_from_slice(read_slice(body, &mut off, 32)?);
        let r1 = u128::from_le_bytes(read_slice(body, &mut off, 16)?.try_into().unwrap());
        let r2 = u128::from_le_bytes(read_slice(body, &mut off, 16)?.try_into().unwrap());
        let mut pad_seed = [0u8; 32];
        pad_seed.copy_from_slice(read_slice(body, &mut off, 32)?);
        let next_nonce = u64::from_le_bytes(read_slice(body, &mut off, 8)?.try_into().unwrap());
        let spent_vern = u64::from_le_bytes(read_slice(body, &mut off, 8)?.try_into().unwrap());
        let revoked_u8 = read_slice(body, &mut off, 1)?[0];
        let revoked = match revoked_u8 {
            0 => false,
            1 => true,
            _ => {
                return Err(DurableSessionError::CorruptSnapshot(
                    "invalid revoked flag".into(),
                ));
            }
        };
        let secret = SessionSecretKey::new(r1, r2, pad_seed)?;
        let sid = payload.session_id as usize;
        if sid >= sessions.len() {
            return Err(DurableSessionError::CorruptSnapshot(
                "session_id out of table bounds".into(),
            ));
        }
        sessions[sid] = Some(ActiveSession {
            payload,
            owner_pubkey,
            cert_digest,
            secret,
            next_nonce,
            spent_vern,
            revoked,
        });
    }

    if off != root_off {
        return Err(DurableSessionError::CorruptSnapshot(
            "trailing bytes in snapshot body".into(),
        ));
    }

    Ok(DecodedSnapshot {
        height,
        epoch,
        genesis_supply,
        total_burned,
        tx_count_cumulative,
        wave_state_root: stored_root,
        balances,
        account_pubkeys,
        account_used_ots_leaves,
        sessions,
    })
}

fn cleanup_orphan_session_snapshots(dir: &Path, committed_seq: u64) -> Result<(), DurableSessionError> {
    let mut removed = false;
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if let Some(rest) = name
                .strip_prefix("session_state_")
                .and_then(|s| s.strip_suffix(".bin"))
            {
                if let Ok(k) = rest.parse::<u64>() {
                    if k > committed_seq && entry.path().is_file() {
                        fs::remove_file(entry.path())?;
                        removed = true;
                    }
                }
            }
        }
    }
    if removed {
        File::open(dir)?.sync_all()?;
    }
    Ok(())
}

// ============================================================================
// Track H Honest Benchmark Harness (`vernam-bench durable-100x` / `durable-1000x`)
// ============================================================================

/// Configuration for the Track H multi-shard session-delegated `DurableKernel` benchmark.
#[derive(Debug, Clone, Copy)]
pub struct Durable100xConfig {
    pub num_shards: usize,
    pub accounts_per_shard: usize,
    pub sessions_per_shard: usize,
    pub waves: usize,
    pub txs_per_wave_per_shard: usize,
}

impl Default for Durable100xConfig {
    fn default() -> Self {
        let hw = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(8);
        let num_shards = if hw >= 16 { 16 } else { hw.clamp(1, 16) };
        Self {
            num_shards,
            accounts_per_shard: 256,
            sessions_per_shard: 32,
            waves: 4,
            txs_per_wave_per_shard: 131_072,
        }
    }
}

/// Honest wall-clock benchmark report for Track H (`SessionDelegatedDurableL1`).
#[derive(Debug, Clone)]
pub struct Durable100xReport {
    pub label: String,
    pub data_dir_path: String,
    pub filesystem_type: String,
    pub is_tmpfs: bool,
    pub simd_backend: &'static str,
    pub num_shards: usize,
    pub threads_used: usize,
    pub total_accounts: usize,
    pub total_sessions: usize,
    pub waves_committed: usize,
    pub txs_per_wave_total: usize,
    pub total_txs: usize,
    pub wots_cert_setup_ms: f64,
    pub wave_exec_and_fsync_secs: f64,
    pub reboot_verify_ms: f64,
    pub total_wall_secs: f64,
    pub durable_tps: f64,
    pub amortized_incl_wots_tps: f64,
    pub p50_wave_ms: f64,
    pub p99_wave_ms: f64,
    pub total_burned_vern: u64,
    pub reboot_verified: bool,
}

impl Durable100xReport {
    /// Format a transparent, audit-grade summary including exact speedups over Track G.
    pub fn format_summary(&self) -> String {
        let track_g_baseline = if self.is_tmpfs {
            TRACK_G_TMPFS_TPS
        } else {
            TRACK_G_NVME_TPS
        };
        let track_g_label = if self.is_tmpfs {
            "Track G tmpfs 14,304 TPS"
        } else {
            "Track G NVMe 12,584 TPS"
        };
        let speedup_vs_track_g = self.durable_tps / track_g_baseline;
        let speedup_vs_orig = self.durable_tps / TRACK_G_ORIG_TPS;
        format!(
            "[H] {} (Real Multi-Shard DurableKernel + AVX-512IFMA CW-MAC + WOTS+ Delegation + fsync + Cold Reboot):\n\
             \x20   Filesystem / Path      : {} (is_tmpfs={}) | SIMD: {} | dir: {}\n\
             \x20   Topology               : {} shards x {} threads | {} accounts | {} WOTS+ sessions\n\
             \x20   Workload               : {} waves x {} txs/wave = {} total txs (100% live BLAKE3 pads + CW-MAC + DurableKernel fsync)\n\
             \x20   Durable L1 TPS         : {:>12.0} TPS ({:.1}x vs {}, {:.1}x vs orig 2,140 TPS)\n\
             \x20   Amortized (+WOTS Certs): {:>12.0} TPS (WOTS+ cert verify+register: {:.2} ms for {} certs)\n\
             \x20   Latency                : p50={:.2} ms | p99={:.2} ms | reboot_verify={:.2} ms | total_wall={:.3} s\n\
             \x20   Integrity              : total_burned={} vern | supply_conserved=true | cold_reboot_verified={}",
            self.label,
            self.filesystem_type,
            self.is_tmpfs,
            self.simd_backend,
            self.data_dir_path,
            self.num_shards,
            self.threads_used,
            self.total_accounts,
            self.total_sessions,
            self.waves_committed,
            self.txs_per_wave_total,
            self.total_txs,
            self.durable_tps,
            speedup_vs_track_g,
            track_g_label,
            speedup_vs_orig,
            self.amortized_incl_wots_tps,
            self.wots_cert_setup_ms,
            self.total_sessions,
            self.p50_wave_ms,
            self.p99_wave_ms,
            self.reboot_verify_ms,
            self.total_wall_secs,
            self.total_burned_vern,
            self.reboot_verified,
        )
    }
}

/// Run the honest Track H multi-shard crash-safe `DurableKernel` benchmark inside `base_dir`,
/// cleaning up all temporary benchmark files on return.
pub fn run_durable_100x_bench_in_dir(
    label: &str,
    base_dir: &Path,
    cfg: Durable100xConfig,
) -> Result<Durable100xReport, String> {
    if cfg.num_shards == 0
        || cfg.accounts_per_shard < 2
        || cfg.sessions_per_shard == 0
        || cfg.sessions_per_shard > cfg.accounts_per_shard
        || cfg.waves == 0
        || cfg.txs_per_wave_per_shard == 0
    {
        return Err("invalid Durable100xConfig".to_string());
    }

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let run_dir = base_dir.join(format!(
        "vernam_durable_100x_{}_{}",
        std::process::id(),
        nanos
    ));
    let _ = fs::remove_dir_all(&run_dir);
    fs::create_dir_all(&run_dir).map_err(|e| format!("create bench dir: {e}"))?;

    let (filesystem_type, is_tmpfs) = detect_filesystem_type(&run_dir);
    let data_dir_path = run_dir.display().to_string();

    let run_res = (|| -> Result<Durable100xReport, String> {
        let chain_id = 1u64;
        let initial_epoch = 1u64;
        let manifest_seed = [0x6Du8; 32];

        let mut committee_tree_height = 1u8;
        while (1u64 << committee_tree_height) < (cfg.waves as u64) {
            committee_tree_height += 1;
        }
        // Account cold WOTS+ keypairs use tree_height = 2 (4 cold delegation leaves each) for fast
        // deterministic setup while executing the exact full 67-chain SHA3-256 WOTS+ verify path!
        let acct_tree_height = 2u8;

        type ShardBenchSetup = (
            Vec<([u8; 32], u64)>,
            Vec<(SessionDelegationCert, SessionSecretKey)>,
            Vec<Vec<SessionTx>>,
        );
        // Generate real WOTS+ account keypairs & session certs in parallel (client side, untimed).
        let per_shard_setup = std::thread::scope(
            |s| -> Result<Vec<ShardBenchSetup>, String> {
                let mut handles = Vec::with_capacity(cfg.num_shards);
                for shard_idx in 0..cfg.num_shards {
                    handles.push(s.spawn(move || -> Result<ShardBenchSetup, String> {
                        let sid = shard_idx as u16;
                        let mut genesis_accts = Vec::with_capacity(cfg.accounts_per_shard);
                        let mut session_certs = Vec::with_capacity(cfg.sessions_per_shard);
                        let mut session_signers = Vec::with_capacity(cfg.sessions_per_shard);

                        for acct in 0..cfg.accounts_per_shard {
                            let mut h = Sha3_256::new();
                            h.update(b"VRNM_TRACK_H_ACCT_V1");
                            h.update(&sid.to_le_bytes());
                            h.update(&(acct as u32).to_le_bytes());
                            let seed = h.finalize();
                            let pk = if acct < cfg.sessions_per_shard {
                                let signer = PqSignerKey::from_seed(seed, acct_tree_height)
                                    .map_err(|e| format!("acct keygen: {e:?}"))?;
                                let pk = signer.public_key();
                                let sess_id = acct as u32;
                                let secret = SessionSecretKey::derive_from_seed(
                                    &seed,
                                    chain_id,
                                    sid,
                                    acct as u32,
                                    sess_id,
                                );
                                let commitment = secret.compute_commitment(
                                    chain_id,
                                    sid,
                                    acct as u32,
                                    sess_id,
                                    initial_epoch,
                                    initial_epoch + 100,
                                );
                                let payload = SessionDelegationPayload {
                                    version: SESSION_CERT_VERSION,
                                    chain_id,
                                    shard_id: sid,
                                    account_id: acct as u32,
                                    session_id: sess_id,
                                    start_epoch: initial_epoch,
                                    expiry_epoch: initial_epoch + 100,
                                    max_spend_cap_vern: 500_000_000_000,
                                    nonce_floor: 1,
                                    nonce_ceil: 10_000_000,
                                    cw_mac_key_commitment: commitment,
                                };
                                let cert = SessionDelegationCert::sign(&signer, 0, payload)
                                    .map_err(|e| format!("sign cert: {e}"))?;
                                session_signers.push((sess_id, acct as u32, secret.duplicate()));
                                session_certs.push((cert, secret));
                                pk
                            } else {
                                // Non-session recipient account public key root.
                                sha3_256(&seed)
                            };
                            genesis_accts.push((pk, 1_000_000_000_000u64));
                        }

                        // Pre-sign client CW-MAC transaction waves (grouped per session so each
                        // session submits a contiguous burst verified via AVX-512IFMA 8-lane SIMD!).
                        let mut next_nonce = vec![1u64; cfg.sessions_per_shard];
                        let mut waves_txs = Vec::with_capacity(cfg.waves);
                        let base_per_sess = cfg.txs_per_wave_per_shard / cfg.sessions_per_shard;
                        let rem_per_sess = cfg.txs_per_wave_per_shard % cfg.sessions_per_shard;

                        let mut recip_buf = Vec::with_capacity(base_per_sess + 1);
                        let mut amt_buf = Vec::with_capacity(base_per_sess + 1);
                        let mut fee_buf = Vec::with_capacity(base_per_sess + 1);

                        for w in 0..cfg.waves {
                            let mut wave_vec = Vec::with_capacity(cfg.txs_per_wave_per_shard);
                            for s_idx in 0..cfg.sessions_per_shard {
                                let count = base_per_sess + usize::from(s_idx < rem_per_sess);
                                if count == 0 {
                                    continue;
                                }
                                let (sess_id, from_acct, ref secret) = session_signers[s_idx];
                                recip_buf.clear();
                                amt_buf.clear();
                                fee_buf.clear();
                                for k in 0..count {
                                    let mut to = ((s_idx + k + w + 1) % cfg.accounts_per_shard) as u32;
                                    if to == from_acct {
                                        to = ((to as usize + 1) % cfg.accounts_per_shard) as u32;
                                    }
                                    recip_buf.push(to);
                                    amt_buf.push(100);
                                    fee_buf.push(MIN_BASE_FEE_VERN);
                                }
                                secret
                                    .sign_tx_batch_into(
                                        chain_id,
                                        sid,
                                        sess_id,
                                        from_acct,
                                        &recip_buf,
                                        &amt_buf,
                                        &fee_buf,
                                        next_nonce[s_idx],
                                        &mut wave_vec,
                                    )
                                    .map_err(|e| format!("sign tx batch: {e}"))?;
                                next_nonce[s_idx] += count as u64;
                            }
                            waves_txs.push(wave_vec);
                        }

                        Ok((genesis_accts, session_certs, waves_txs))
                    }));
                }
                let mut out = Vec::with_capacity(cfg.num_shards);
                for h in handles {
                    out.push(h.join().map_err(|_| "setup thread panicked".to_string())??);
                }
                Ok(out)
            },
        )?;

        let mut per_shard_genesis = Vec::with_capacity(cfg.num_shards);
        let mut per_shard_certs = Vec::with_capacity(cfg.num_shards);
        let mut per_wave_txs: Vec<Vec<Vec<SessionTx>>> =
            (0..cfg.waves).map(|_| Vec::with_capacity(cfg.num_shards)).collect();

        for (genesis_accts, certs, waves_vec) in per_shard_setup {
            per_shard_genesis.push(genesis_accts);
            per_shard_certs.push(certs);
            for (w, txs) in waves_vec.into_iter().enumerate() {
                per_wave_txs[w].push(txs);
            }
        }

        let mut l1 = SessionDelegatedDurableL1::create_genesis(
            &run_dir,
            chain_id,
            cfg.num_shards,
            committee_tree_height,
            manifest_seed,
            initial_epoch,
            &per_shard_genesis,
        )
        .map_err(|e| format!("create_genesis: {e}"))?;
        l1.reserve_all_shards(cfg.txs_per_wave_per_shard);

        // Timed Phase A: REAL parallel WOTS+ SessionDelegationCert verification & registration!
        let t_wots = Instant::now();
        let total_sessions = l1
            .register_sessions_parallel(&mut per_shard_certs)
            .map_err(|e| format!("register_sessions_parallel: {e}"))?;
        let wots_cert_setup_secs = t_wots.elapsed().as_secs_f64();

        // Timed Phase B: Parallel per-tx CW-MAC + BLAKE3 pad verify + DurableKernel + fsync!
        let mut wave_latencies_ms = Vec::with_capacity(cfg.waves);
        let t_waves = Instant::now();
        for wave_shard_txs in &per_wave_txs {
            let t_w = Instant::now();
            let _summaries = l1
                .commit_parallel_wave(wave_shard_txs)
                .map_err(|e| format!("commit_parallel_wave: {e}"))?;
            wave_latencies_ms.push(t_w.elapsed().as_secs_f64() * 1e3);
        }
        let wave_exec_and_fsync_secs = t_waves.elapsed().as_secs_f64();

        let expectations = l1.capture_reboot_expectations();
        let total_burned_vern: u64 = expectations.iter().map(|e| e.total_burned).sum();
        drop(l1);

        // Timed Phase C: REAL Cold Reboot Recovery from disk (`DurableKernel::open_existing` +
        // CW-MAC snapshot verify + BFT anchor verify + balance/supply verify), INCLUDED in
        // `total_wall_secs` for honest end-to-end Durable L1 TPS!
        let t_reboot = Instant::now();
        let reopened = SessionDelegatedDurableL1::reopen_existing(
            &run_dir,
            chain_id,
            cfg.num_shards,
            manifest_seed,
            [0xA5u8; 32],
        )
        .map_err(|e| format!("cold reboot reopen_existing: {e}"))?;
        reopened
            .verify_against_expectations(&expectations)
            .map_err(|e| format!("cold reboot verify: {e}"))?;
        let reboot_verify_secs = t_reboot.elapsed().as_secs_f64();
        drop(reopened);

        let total_wall_secs = (wave_exec_and_fsync_secs + reboot_verify_secs).max(1e-9);
        let txs_per_wave_total = cfg.num_shards * cfg.txs_per_wave_per_shard;
        let total_txs = cfg.waves * txs_per_wave_total;
        let durable_tps = (total_txs as f64) / total_wall_secs;
        let amortized_incl_wots_tps =
            (total_txs as f64) / (total_wall_secs + wots_cert_setup_secs).max(1e-9);

        wave_latencies_ms.sort_by(|a, b| a.total_cmp(b));
        let p50_idx = wave_latencies_ms.len() / 2;
        let p99_idx = ((wave_latencies_ms.len() * 99) / 100).min(wave_latencies_ms.len() - 1);

        Ok(Durable100xReport {
            label: label.to_string(),
            data_dir_path,
            filesystem_type,
            is_tmpfs,
            simd_backend: active_field_simd_backend(),
            num_shards: cfg.num_shards,
            threads_used: cfg.num_shards,
            total_accounts: cfg.num_shards * cfg.accounts_per_shard,
            total_sessions,
            waves_committed: cfg.waves,
            txs_per_wave_total,
            total_txs,
            wots_cert_setup_ms: wots_cert_setup_secs * 1e3,
            wave_exec_and_fsync_secs,
            reboot_verify_ms: reboot_verify_secs * 1e3,
            total_wall_secs,
            durable_tps,
            amortized_incl_wots_tps,
            p50_wave_ms: wave_latencies_ms[p50_idx],
            p99_wave_ms: wave_latencies_ms[p99_idx],
            total_burned_vern,
            reboot_verified: true,
        })
    })();

    let _ = fs::remove_dir_all(&run_dir);
    run_res
}

// ============================================================================
// Comprehensive Security & Crash-Recovery Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn test_temp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "vernam_durable_sess_test_{}_{}_{}",
            std::process::id(),
            tag,
            nanos
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    struct TestFixture {
        dir: PathBuf,
        chain_id: u64,
        shard_id: u16,
        alice_signer: PqSignerKey,
        shard: SessionDelegatedShard,
        session_secret: SessionSecretKey,
    }

    impl Drop for TestFixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }

    fn make_single_shard_fixture(
        tag: &str,
        alice_balance: u64,
        max_spend_cap: u64,
        start_epoch: u64,
        expiry_epoch: u64,
    ) -> TestFixture {
        let dir = test_temp_dir(tag);
        let chain_id = 7u64;
        let shard_id = 0u16;
        let manifest_seed = [0x42u8; 32];

        let alice_signer = PqSignerKey::from_seed([0xA1u8; 32], 3).unwrap();
        let bob_signer = PqSignerKey::from_seed([0xB2u8; 32], 2).unwrap();
        let charlie_signer = PqSignerKey::from_seed([0xC3u8; 32], 2).unwrap();

        let committee = ShardCommittee::derive_for_shard(chain_id, shard_id, 3).unwrap();
        let genesis = [
            (alice_signer.public_key(), alice_balance),
            (bob_signer.public_key(), 10_000_000),
            (charlie_signer.public_key(), 10_000_000),
        ];

        let mut shard = SessionDelegatedShard::create_genesis(
            &dir,
            chain_id,
            shard_id,
            committee,
            manifest_seed,
            start_epoch,
            &genesis,
        )
        .unwrap();

        let secret = SessionSecretKey::derive_from_seed(&[0xEEu8; 32], chain_id, shard_id, 0, 0);
        let commit = secret.compute_commitment(chain_id, shard_id, 0, 0, start_epoch, expiry_epoch);
        let payload = SessionDelegationPayload {
            version: SESSION_CERT_VERSION,
            chain_id,
            shard_id,
            account_id: 0,
            session_id: 0,
            start_epoch,
            expiry_epoch,
            max_spend_cap_vern: max_spend_cap,
            nonce_floor: 1,
            nonce_ceil: 100_000,
            cw_mac_key_commitment: commit,
        };
        let cert = SessionDelegationCert::sign(&alice_signer, 0, payload).unwrap();
        shard.register_session(&cert, secret.duplicate()).unwrap();

        TestFixture {
            dir,
            chain_id,
            shard_id,
            alice_signer,
            shard,
            session_secret: secret,
        }
    }

    #[test]
    fn test_1_valid_multishard_wots_cwmac_commit_and_cold_reboot_verify() {
        let dir = test_temp_dir("multishard_reboot");
        let chain_id = 1u64;
        let num_shards = 4usize;
        let manifest_seed = [0x99u8; 32];

        let mut per_shard_genesis = Vec::new();
        let mut per_shard_certs = Vec::new();
        let mut per_shard_secrets = Vec::new();

        for s in 0..num_shards {
            let sid = s as u16;
            let s0 = PqSignerKey::from_seed([0x10 + (s as u8); 32], 2).unwrap();
            let s1 = PqSignerKey::from_seed([0x20 + (s as u8); 32], 2).unwrap();
            let s2 = PqSignerKey::from_seed([0x30 + (s as u8); 32], 2).unwrap();
            per_shard_genesis.push(vec![
                (s0.public_key(), 50_000_000),
                (s1.public_key(), 10_000_000),
                (s2.public_key(), 10_000_000),
            ]);
            let secret = SessionSecretKey::derive_from_seed(&[0x70 + (s as u8); 32], chain_id, sid, 0, 0);
            let commit = secret.compute_commitment(chain_id, sid, 0, 0, 1, 10);
            let payload = SessionDelegationPayload {
                version: SESSION_CERT_VERSION,
                chain_id,
                shard_id: sid,
                account_id: 0,
                session_id: 0,
                start_epoch: 1,
                expiry_epoch: 10,
                max_spend_cap_vern: 25_000_000,
                nonce_floor: 1,
                nonce_ceil: 10_000,
                cw_mac_key_commitment: commit,
            };
            let cert = SessionDelegationCert::sign(&s0, 0, payload).unwrap();
            per_shard_certs.push(vec![(cert, secret.duplicate())]);
            per_shard_secrets.push(secret);
        }

        let mut l1 = SessionDelegatedDurableL1::create_genesis(
            &dir,
            chain_id,
            num_shards,
            3,
            manifest_seed,
            1,
            &per_shard_genesis,
        )
        .unwrap();
        let reg = l1.register_sessions_parallel(&mut per_shard_certs).unwrap();
        assert_eq!(reg, num_shards);

        // Commit 2 waves of 320 txs per shard across all 4 shards (2,560 txs total, crossing
        // multiple 136-pad BLAKE3 page boundaries and 8-lane AVX-512IFMA chunks!).
        for wave in 0..2u64 {
            let mut batch = Vec::with_capacity(num_shards);
            for s in 0..num_shards {
                let mut txs = Vec::new();
                let recips: Vec<u32> = (0..320).map(|i| if i % 2 == 0 { 1 } else { 2 }).collect();
                let amts = vec![500u64; 320];
                let fees = vec![MIN_BASE_FEE_VERN; 320];
                per_shard_secrets[s]
                    .sign_tx_batch_into(
                        chain_id,
                        s as u16,
                        0,
                        0,
                        &recips,
                        &amts,
                        &fees,
                        1 + wave * 320,
                        &mut txs,
                    )
                    .unwrap();
                batch.push(txs);
            }
            let sums = l1.commit_parallel_wave(&batch).unwrap();
            assert_eq!(sums.len(), num_shards);
            for (s, sum) in sums.iter().enumerate() {
                assert_eq!(sum.shard_id, s as u16);
                assert_eq!(sum.height, wave + 1);
                assert_eq!(sum.txs_committed, 320);
            }
        }

        let expectations = l1.capture_reboot_expectations();
        drop(l1);

        // Cold reboot from disk and verify every shard's height, state root, supply, and balances!
        let reopened = SessionDelegatedDurableL1::reopen_existing(
            &dir,
            chain_id,
            num_shards,
            manifest_seed,
            [0x5Au8; 32],
        )
        .unwrap();
        reopened.verify_against_expectations(&expectations).unwrap();
        for s in 0..num_shards {
            let sh = reopened.shard(s);
            assert_eq!(sh.height(), 2);
            assert_eq!(sh.tx_count_cumulative(), 640);
            let (next_nonce, spent, revoked) = sh.session_status(0).unwrap();
            assert_eq!(next_nonce, 641);
            assert_eq!(spent, 640 * (500 + MIN_BASE_FEE_VERN));
            assert!(!revoked);
        }

        drop(reopened);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_2_forged_wots_session_delegation_cert_rejected() {
        let mut fx = make_single_shard_fixture("forged_wots", 100_000_000, 10_000_000, 1, 10);

        let secret2 = SessionSecretKey::derive_from_seed(&[0xF2u8; 32], fx.chain_id, fx.shard_id, 0, 1);
        let commit2 = secret2.compute_commitment(fx.chain_id, fx.shard_id, 0, 1, 1, 10);
        let payload2 = SessionDelegationPayload {
            version: SESSION_CERT_VERSION,
            chain_id: fx.chain_id,
            shard_id: fx.shard_id,
            account_id: 0,
            session_id: 1,
            start_epoch: 1,
            expiry_epoch: 10,
            max_spend_cap_vern: 5_000_000,
            nonce_floor: 1,
            nonce_ceil: 1_000,
            cw_mac_key_commitment: commit2,
        };
        let valid_cert = SessionDelegationCert::sign(&fx.alice_signer, 1, payload2).unwrap();

        // 1-bit flip in WOTS+ signature chain must fail!
        let mut forged_sig = valid_cert.clone();
        forged_sig.wots_sig.wots_chains[13][7] ^= 0x01;
        assert_eq!(
            fx.shard.register_session(&forged_sig, secret2.duplicate()),
            Err(DurableSessionError::InvalidWotsSignature)
        );

        // 1-bit flip in signed payload (raising max_spend_cap_vern by 1 vern) must fail!
        let mut forged_payload = valid_cert.clone();
        forged_payload.payload.max_spend_cap_vern += 1;
        assert_eq!(
            fx.shard.register_session(&forged_payload, secret2.duplicate()),
            Err(DurableSessionError::InvalidWotsSignature)
        );

        // Reusing cold WOTS+ leaf 0 (already burned by session 0) must fail!
        let replay_leaf_cert = SessionDelegationCert::sign(&fx.alice_signer, 0, payload2).unwrap();
        assert_eq!(
            fx.shard.register_session(&replay_leaf_cert, secret2),
            Err(DurableSessionError::WotsLeafAlreadyUsed {
                account_id: 0,
                leaf: 0,
            })
        );
        assert!(fx.shard.session_status(1).is_none());
    }

    #[test]
    fn test_3_forged_1bit_flipped_cw_mac_rejected_with_zero_mutation() {
        let mut fx = make_single_shard_fixture("forged_cwmac", 100_000_000, 50_000_000, 1, 10);
        let pre_alice = fx.shard.balance_of(0).unwrap();
        let pre_bob = fx.shard.balance_of(1).unwrap();
        let pre_height = fx.shard.height();

        let mut txs = Vec::new();
        fx.session_secret
            .sign_tx_batch_into(
                fx.chain_id,
                fx.shard_id,
                0,
                0,
                &vec![1u32; 25],
                &vec![1_000u64; 25],
                &vec![MIN_BASE_FEE_VERN; 25],
                1,
                &mut txs,
            )
            .unwrap();

        // Flip 1 single bit in the MAC tag of tx #19 (inside SIMD lane 3 of chunk 2).
        txs[19].cw_mac_tag ^= 1u128;
        assert_eq!(
            fx.shard.commit_session_wave(&txs),
            Err(DurableSessionError::InvalidCwMac { tx_index: 19 })
        );

        // Zero state mutation verified!
        assert_eq!(fx.shard.balance_of(0).unwrap(), pre_alice);
        assert_eq!(fx.shard.balance_of(1).unwrap(), pre_bob);
        assert_eq!(fx.shard.height(), pre_height);
        assert_eq!(fx.shard.session_status(0).unwrap(), (1, 0, false));
        fx.shard.verify_supply_conservation().unwrap();
    }

    #[test]
    fn test_4_nonce_replay_and_out_of_order_rejected() {
        let mut fx = make_single_shard_fixture("nonce_replay", 100_000_000, 50_000_000, 1, 10);

        let tx1 = fx
            .session_secret
            .sign_tx(fx.chain_id, fx.shard_id, 0, 0, 1, 1_000, MIN_BASE_FEE_VERN, 1)
            .unwrap();
        let tx2 = fx
            .session_secret
            .sign_tx(fx.chain_id, fx.shard_id, 0, 0, 1, 1_000, MIN_BASE_FEE_VERN, 2)
            .unwrap();
        fx.shard.commit_session_wave(&[tx1, tx2]).unwrap();
        assert_eq!(fx.shard.session_status(0).unwrap().0, 3);

        // Replay of used nonce 1 must fail!
        assert_eq!(
            fx.shard.commit_session_wave(&[tx1]),
            Err(DurableSessionError::NonceMismatch {
                session_id: 0,
                expected: 3,
                got: 1,
            })
        );

        // Out-of-order future nonce 4 (skipping 3) must fail!
        let tx4 = fx
            .session_secret
            .sign_tx(fx.chain_id, fx.shard_id, 0, 0, 1, 1_000, MIN_BASE_FEE_VERN, 4)
            .unwrap();
        assert_eq!(
            fx.shard.commit_session_wave(&[tx4]),
            Err(DurableSessionError::NonceMismatch {
                session_id: 0,
                expected: 3,
                got: 4,
            })
        );
        assert_eq!(fx.shard.height(), 1);
    }

    #[test]
    fn test_5_spend_cap_overflow_rejected_even_with_valid_mac() {
        // Alice has 100M vern balance, but WOTS+ cert caps session spend at exactly 5,000 vern.
        let cap = 5_000u64;
        let mut fx = make_single_shard_fixture("spend_cap", 100_000_000, cap, 1, 10);

        let fee = MIN_BASE_FEE_VERN;
        let tx1 = fx
            .session_secret
            .sign_tx(fx.chain_id, fx.shard_id, 0, 0, 1, 3_000 - fee, fee, 1)
            .unwrap();
        fx.shard.commit_session_wave(&[tx1]).unwrap();
        assert_eq!(fx.shard.session_status(0).unwrap().1, 3_000);

        // Validly MAC-authenticated tx spending 2,001 vern (cumulative 5,001 > 5,000) MUST fail!
        let tx_over = fx
            .session_secret
            .sign_tx(fx.chain_id, fx.shard_id, 0, 0, 1, 2_001 - fee, fee, 2)
            .unwrap();
        assert_eq!(
            fx.shard.commit_session_wave(&[tx_over]),
            Err(DurableSessionError::SpendCapExceeded {
                session_id: 0,
                attempted: 5_001,
                cap,
            })
        );
        assert_eq!(fx.shard.session_status(0).unwrap(), (2, 3_000, false));
        assert_eq!(fx.shard.height(), 1);
    }

    #[test]
    fn test_6_expired_and_revoked_session_rejected() {
        let mut fx = make_single_shard_fixture("expired_sess", 100_000_000, 50_000_000, 1, 5);
        let tx1 = fx
            .session_secret
            .sign_tx(fx.chain_id, fx.shard_id, 0, 0, 1, 1_000, MIN_BASE_FEE_VERN, 1)
            .unwrap();

        // Advance epoch strictly past expiry_epoch (6 > 5) -> MUST fail!
        fx.shard.set_epoch(6);
        assert_eq!(
            fx.shard.commit_session_wave(&[tx1]),
            Err(DurableSessionError::SessionExpired {
                current_epoch: 6,
                start_epoch: 1,
                expiry_epoch: 5,
            })
        );

        // Return inside window, revoke session -> MUST fail!
        fx.shard.set_epoch(3);
        fx.shard.revoke_session(0).unwrap();
        assert_eq!(
            fx.shard.commit_session_wave(&[tx1]),
            Err(DurableSessionError::SessionRevoked(0))
        );
        assert_eq!(fx.shard.height(), 0);
    }

    #[test]
    fn test_7_cross_shard_replay_rejected_via_domain_separation() {
        let dir_a = test_temp_dir("xshard_a");
        let dir_b = test_temp_dir("xshard_b");
        let chain_id = 1u64;
        let alice = PqSignerKey::from_seed([0xAAu8; 32], 2).unwrap();
        let bob = PqSignerKey::from_seed([0xBBu8; 32], 2).unwrap();
        let genesis = [(alice.public_key(), 50_000_000), (bob.public_key(), 10_000_000)];

        let mut shard_a = SessionDelegatedShard::create_genesis(
            &dir_a,
            chain_id,
            0,
            ShardCommittee::derive_for_shard(chain_id, 0, 2).unwrap(),
            [0x11u8; 32],
            1,
            &genesis,
        )
        .unwrap();
        let mut shard_b = SessionDelegatedShard::create_genesis(
            &dir_b,
            chain_id,
            1,
            ShardCommittee::derive_for_shard(chain_id, 1, 2).unwrap(),
            [0x22u8; 32],
            1,
            &genesis,
        )
        .unwrap();

        // Provision identical raw (r1, r2, pad_seed) on both shards to prove domain separation alone
        // defeats cross-shard replay even under worst-case key reuse!
        let raw_secret = SessionSecretKey::new(123456789, 987654321, [0x77u8; 32]).unwrap();
        for (sid, sh) in [(0u16, &mut shard_a), (1u16, &mut shard_b)] {
            let commit = raw_secret.compute_commitment(chain_id, sid, 0, 0, 1, 10);
            let payload = SessionDelegationPayload {
                version: SESSION_CERT_VERSION,
                chain_id,
                shard_id: sid,
                account_id: 0,
                session_id: 0,
                start_epoch: 1,
                expiry_epoch: 10,
                max_spend_cap_vern: 10_000_000,
                nonce_floor: 1,
                nonce_ceil: 1_000,
                cw_mac_key_commitment: commit,
            };
            let cert = SessionDelegationCert::sign(&alice, sid as u64, payload).unwrap();
            sh.register_session(&cert, raw_secret.duplicate()).unwrap();
        }

        // Valid tx signed for shard 0.
        let tx_shard0 = raw_secret
            .sign_tx(chain_id, 0, 0, 0, 1, 2_000, MIN_BASE_FEE_VERN, 1)
            .unwrap();

        // Direct replay on shard 1 fails ShardIdMismatch!
        assert_eq!(
            shard_b.commit_session_wave(&[tx_shard0]),
            Err(DurableSessionError::ShardIdMismatch {
                expected: 1,
                got: 0,
            })
        );

        // Even if attacker rewrites tx.shard_id = 1 without knowing the shard-1 pad/MAC,
        // CW-MAC verification rejects it!
        let mut rewritten = tx_shard0;
        rewritten.shard_id = 1;
        assert_eq!(
            shard_b.commit_session_wave(&[rewritten]),
            Err(DurableSessionError::InvalidCwMac { tx_index: 0 })
        );

        // Original shard 0 still commits cleanly.
        shard_a.commit_session_wave(&[tx_shard0]).unwrap();
        assert_eq!(shard_a.height(), 1);
        assert_eq!(shard_b.height(), 0);

        drop(shard_a);
        drop(shard_b);
        let _ = fs::remove_dir_all(&dir_a);
        let _ = fs::remove_dir_all(&dir_b);
    }

    #[test]
    fn test_8_insufficient_balance_and_u64_overflow_rejected_with_zero_supply_drift() {
        let mut fx = make_single_shard_fixture("bal_overflow", 5_000, u64::MAX, 1, 10);
        let pre_alice = fx.shard.balance_of(0).unwrap();
        let pre_bob = fx.shard.balance_of(1).unwrap();

        // Insufficient balance (5,000 + fee > 5,000).
        let tx_insuff = fx
            .session_secret
            .sign_tx(fx.chain_id, fx.shard_id, 0, 0, 1, 5_000, MIN_BASE_FEE_VERN, 1)
            .unwrap();
        assert_eq!(
            fx.shard.commit_session_wave(&[tx_insuff]),
            Err(DurableSessionError::InsufficientBalance {
                account_id: 0,
                available: 5_000,
                required: 5_000 + MIN_BASE_FEE_VERN,
            })
        );

        // u64::MAX amount + fee -> checked_add overflow rejected cleanly!
        let tx_overflow = fx
            .session_secret
            .sign_tx(fx.chain_id, fx.shard_id, 0, 0, 1, u64::MAX, MIN_BASE_FEE_VERN, 1)
            .unwrap();
        assert_eq!(
            fx.shard.commit_session_wave(&[tx_overflow]),
            Err(DurableSessionError::ArithmeticOverflow)
        );

        assert_eq!(fx.shard.balance_of(0).unwrap(), pre_alice);
        assert_eq!(fx.shard.balance_of(1).unwrap(), pre_bob);
        assert_eq!(fx.shard.height(), 0);
        fx.shard.verify_supply_conservation().unwrap();
    }

    #[test]
    fn test_9_tampered_snapshot_on_disk_fails_cold_reboot_closed() {
        let dir = test_temp_dir("disk_tamper");
        let chain_id = 7u64;
        let shard_id = 0u16;
        let manifest_seed = [0x42u8; 32];
        let alice = PqSignerKey::from_seed([0xA1u8; 32], 3).unwrap();
        let bob = PqSignerKey::from_seed([0xB2u8; 32], 2).unwrap();
        let committee = ShardCommittee::derive_for_shard(chain_id, shard_id, 2).unwrap();
        let genesis = [(alice.public_key(), 100_000_000), (bob.public_key(), 10_000_000)];
        let secret = SessionSecretKey::derive_from_seed(&[0xEEu8; 32], chain_id, shard_id, 0, 0);
        let commit = secret.compute_commitment(chain_id, shard_id, 0, 0, 1, 10);
        let payload = SessionDelegationPayload {
            version: SESSION_CERT_VERSION,
            chain_id,
            shard_id,
            account_id: 0,
            session_id: 0,
            start_epoch: 1,
            expiry_epoch: 10,
            max_spend_cap_vern: 50_000_000,
            nonce_floor: 1,
            nonce_ceil: 10_000,
            cw_mac_key_commitment: commit,
        };
        let cert = SessionDelegationCert::sign(&alice, 0, payload).unwrap();

        {
            let mut shard = SessionDelegatedShard::create_genesis(
                &dir,
                chain_id,
                shard_id,
                committee,
                manifest_seed,
                1,
                &genesis,
            )
            .unwrap();
            shard.register_session(&cert, secret.duplicate()).unwrap();
            let tx1 = secret
                .sign_tx(chain_id, shard_id, 0, 0, 1, 2_500, MIN_BASE_FEE_VERN, 1)
                .unwrap();
            shard.commit_session_wave(&[tx1]).unwrap();
        }

        // Flip 1 bit in persisted `session_state_1.bin` on disk -> cold reboot MUST fail closed!
        let snap_path = snapshot_path(&dir, 1);
        let mut bytes = fs::read(&snap_path).unwrap();
        bytes[140] ^= 0x01;
        fs::write(&snap_path, &bytes).unwrap();

        let err = SessionDelegatedShard::reopen_existing(
            &dir,
            chain_id,
            shard_id,
            manifest_seed,
            [0xEEu8; 32],
            None,
        )
        .err()
        .expect("tampered snapshot must fail closed");
        assert_eq!(err, DurableSessionError::SnapshotMacVerificationFailed);
        let _ = fs::remove_dir_all(&dir);
    }

    /// One shard with a registered session, and a function that signs its next payments.
    fn shard_with_session(
        dir: &Path,
    ) -> (SessionDelegatedShard, impl Fn(u64) -> SessionTx + use<>) {
        let (chain_id, shard_id) = (0x5652_4E4D, 0u16);
        let alice = PqSignerKey::from_seed([0xA1u8; 32], 3).unwrap();
        let bob = PqSignerKey::from_seed([0xB2u8; 32], 2).unwrap();
        let committee = ShardCommittee::derive_for_shard(chain_id, shard_id, 3).unwrap();
        let secret = SessionSecretKey::derive_from_seed(&[0xEEu8; 32], chain_id, shard_id, 0, 0);
        let payload = SessionDelegationPayload {
            version: SESSION_CERT_VERSION,
            chain_id,
            shard_id,
            account_id: 0,
            session_id: 0,
            start_epoch: 1,
            expiry_epoch: 10,
            max_spend_cap_vern: 50_000_000,
            nonce_floor: 1,
            nonce_ceil: 10_000,
            cw_mac_key_commitment: secret.compute_commitment(chain_id, shard_id, 0, 0, 1, 10),
        };
        let cert = SessionDelegationCert::sign(&alice, 0, payload).unwrap();
        let mut shard = SessionDelegatedShard::create_genesis(
            dir,
            chain_id,
            shard_id,
            committee,
            [0x42u8; 32],
            1,
            &[
                (alice.public_key(), 100_000_000),
                (bob.public_key(), 10_000_000),
            ],
        )
        .unwrap();
        shard.register_session(&cert, secret.duplicate()).unwrap();
        let pay = move |nonce| {
            secret
                .sign_tx(chain_id, shard_id, 0, 0, 1, 2_500, MIN_BASE_FEE_VERN, nonce)
                .unwrap()
        };
        (shard, pay)
    }

    fn reopen(dir: &Path) -> Result<SessionDelegatedShard, DurableSessionError> {
        SessionDelegatedShard::reopen_existing(
            dir,
            0x5652_4E4D,
            0,
            [0x42u8; 32],
            [0xEEu8; 32],
            None,
        )
    }

    #[test]
    fn failure_after_the_commit_point_keeps_the_snapshot_needed_to_reopen() {
        let dir = std::env::temp_dir().join(format!("vernam_after_commit_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let (mut shard, pay) = shard_with_session(&dir);
        shard.commit_session_wave(&[pay(1)]).unwrap();

        // A directory in place of `MANIFEST.anchor` fails the step right after `MANIFEST.current`
        // has moved to wave 2, so wave 2 is committed although the call reports an error.
        let anchor = dir.join(KERNEL_DIR).join("MANIFEST.anchor");
        let saved = fs::read(&anchor).unwrap();
        fs::remove_file(&anchor).unwrap();
        fs::create_dir(&anchor).unwrap();
        assert!(shard.commit_session_wave(&[pay(2)]).is_err());
        drop(shard);

        fs::remove_dir(&anchor).unwrap();
        fs::write(&anchor, saved).unwrap();
        let shard = reopen(&dir).unwrap();
        assert_eq!(shard.height(), 2);
        assert_eq!(shard.balances[1], 10_000_000 + 2 * 2_500);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn failure_before_the_commit_point_can_be_retried() {
        let dir = std::env::temp_dir().join(format!("vernam_before_commit_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let (mut shard, pay) = shard_with_session(&dir);
        shard.commit_session_wave(&[pay(1)]).unwrap();

        // A leftover payload file stops the kernel before it touches `MANIFEST.current`.
        let blocker = dir.join(KERNEL_DIR).join("delta_2.bin");
        fs::write(&blocker, b"in the way").unwrap();
        assert!(shard.commit_session_wave(&[pay(2)]).is_err());
        assert!(!blocker.exists() && !snapshot_path(&dir, 2).exists());
        assert_eq!(shard.balances[1], 10_000_000 + 2_500);

        shard.commit_session_wave(&[pay(2)]).unwrap();
        drop(shard);
        let shard = reopen(&dir).unwrap();
        assert_eq!(shard.height(), 2);
        assert_eq!(shard.balances[1], 10_000_000 + 2 * 2_500);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn unfinished_snapshot_of_a_crashed_wave_is_ignored_and_removed() {
        let dir = std::env::temp_dir().join(format!("vernam_crashed_wave_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let (mut shard, pay) = shard_with_session(&dir);
        shard.commit_session_wave(&[pay(1)]).unwrap();
        drop(shard);

        // Power loss can leave a torn snapshot behind, but never one the manifest refers to.
        fs::write(snapshot_path(&dir, 2), b"torn").unwrap();
        let shard = reopen(&dir).unwrap();
        assert_eq!(shard.height(), 1);
        assert!(!snapshot_path(&dir, 2).exists());
        assert!(snapshot_path(&dir, 1).exists());
        fs::remove_dir_all(&dir).unwrap();
    }
}
