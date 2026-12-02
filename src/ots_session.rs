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
//! 3. **Mode A — Stride-8 Poly-CW Folded Batch Auth (Zero Degree Blowup, Pure-IT `P = NP`-Proof)**:
//!    - Each sender `u` and verifier `h` share scalar `r_{u,h} in F_p*` + strictly single-use burned
//!      additive pad `s_{u,batch,h} in F_p` bound to `(shard_id, epoch, batch_seq, start_page)`.
//!    - Stride-8 Horner evaluates 8 lanes simultaneously over `F_(2^127 - 1)`.
//!    - Folded across senders under post-commit non-zero `gamma` (`0 -> 1`) into an `N`-verifier
//!      evaluation vector `[T_0 .. T_{N-1}]` (`16 * N` bytes total, ZERO polynomial degree blowup!).
//!    - Pure-IT soundness: `<= 2 * B_u / (2^127 - 1)` (`< 2^-110` for `B_u = 16,384`).
//! 4. **Mode B — Transferable Linear Folded Multireceiver USS (Exact Degree `N - 1`, Pure-IT `P = NP`-Proof)**:
//!    - Strictly linear per-tx degree-`(N - 1)` polynomials `sigma_i(X) = A_{0,i}(X) + w0_i * A_{1,i}(X) + w1_i * A_{2,i}(X)`.
//!    - Folded under post-commit `gamma` into ONE exact degree-`(N - 1)` polynomial
//!      `Sigma_batch(X) = sum_{i=0}^{B-1} gamma^i * sigma_i(X)` (`16 * N` bytes TOTAL for `16,384`
//!      txs = `0.015 B/tx`!), verifiable by any honest verifier `V_h` against `N - 1` colluders
//!      with forgery probability `<= B / (2^127 - 1)` (`< 2^-112` for `B = 16,384`).
//! 5. **`O(log B)` Bisection Blame (`bisect_invalid_tx`) & Compact Fraud Proofs (`<= 3.5 KB`)**:
//!    - Pinpoints the exact offending tx index in `<= ceil(log2(B))` steps (or blames a cheating
//!      proposer who refuses/corrupts bisection halves).
//!    - [`DelegationCapBreachProof::to_compact_fraud_bytes`] serializes strictly `<= 3,500 B` for
//!      direct inclusion inside `UniversalFraudCert` (`<= 4,096 B`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::address::VernamAddress;
use crate::field::{
    PRIME_P, add_mod, ct_eq_u128, mul_mod, random_field_elem, random_nonzero_field_elem, sub_mod,
    zeroize_u128,
};
use crate::keccak::{Sha3_256, ct_eq_32};
use crate::ots_sig::{
    OTS_PUBKEY_BYTES, OtsError, OtsPublicKey, OtsSignature, TxDomain, verify_ots_signature,
};
use crate::ots_wal::OtsKeystoreWal;

/// Canonical version byte for [`SessionDelegationHeader`].
pub const SESSION_DELEGATION_VERSION: u8 = 1;

/// Exact serialized byte length of [`SessionDelegationHeader`].
/// `version(1) + chain_id(8) + shard_id(2) + epoch_start(8) + epoch_end(8) + max_spend_cap(8)
///  + max_seq(8) + allowed_lane(1) + owner_address(32) + session_key_root(32) = 108` bytes.
pub const SESSION_HEADER_BYTES: usize = 108;

/// Exact wire byte length of an explicit-nonce [`CompactFastTx`].
pub const COMPACT_FAST_TX_BYTES: usize = 20;

/// Exact wire byte length per tx in `auth_mode = 2` [`ImplicitSeqBatchSoA`].
pub const IMPLICIT_SEQ_TX_WIRE_BYTES: usize = 16;

/// Maximum amount encodable in a 56-bit compact fast-path amount field (`2^56 - 1 > 21M VRNM`).
pub const MAX_COMPACT_AMOUNT: u64 = (1u64 << 56) - 1;

/// Hard size cap for compact fraud proof bytes (`<= 3.5 KB`, fitting inside `4 KB` `UniversalFraudCert`).
pub const MAX_COMPACT_FRAUD_PROOF_BYTES: usize = 3_500;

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
        })
    }

    /// Canonical 108-byte big-endian encoding.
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
        out
    }

    /// Deserialize from canonical 108-byte encoding.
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
    /// permanently WAL-burning one OTS leaf under `TxDomain::KeyRotate`.
    pub fn sign_offline(
        ks: &mut OtsKeystoreWal,
        header: SessionDelegationHeader,
    ) -> Result<Self, SessionError> {
        if ks.address() != header.owner_address {
            return Err(SessionError::InvalidParameters(
                "keystore address does not match SessionDelegationHeader.owner_address",
            ));
        }
        let msg = header.signing_bytes();
        let owner_sig =
            ks.sign_message_crash_safe(TxDomain::KeyRotate, header.chain_id, &msg)?;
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
        let sig_len = u32::from_be_bytes(bytes[pk_end..pk_end + 4].try_into().unwrap()) as usize;
        let sig_start = pk_end + 4;
        if bytes.len() != sig_start + sig_len {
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

/// Specific violation proven by [`DelegationCapBreachProof`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum DelegationBreachKind {
    SpendCapExceeded = 1,
    EpochExpired = 2,
    ShardMismatch = 3,
    SeqLimitExceeded = 4,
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
            _ => None,
        }
    }
}

/// Compact, self-verifying fraud proof (`<= 3.5 KB`) emitted whenever a hot session or shard
/// violates its offline-signed [`SessionDelegationHeader`] spend cap, epoch window, shard binding,
/// or sequence limit. Embeds the owner's offline WOTS+ signature (`owner_pubkey` + `owner_sig`)
/// so any verifier can cryptographically authenticate the delegation header before slashing (C-19).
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
    pub offending_tx_bytes: Vec<u8>,
}

impl DelegationCapBreachProof {
    /// Independently and cryptographically verify that this compact fraud proof actually proves
    /// a genuine breach of an owner-signed delegation header (C-19).
    pub fn verify(&self) -> Result<(), SessionError> {
        if !ct_eq_32(&self.cert_id, &self.header.cert_id()) {
            return Err(SessionError::InvalidEncoding("cert_id mismatch".into()));
        }
        if !ct_eq_32(
            self.owner_pubkey.address().as_bytes(),
            self.header.owner_address.as_bytes(),
        ) {
            return Err(SessionError::Ots(OtsError::AddressMismatch.to_string()));
        }
        // Cryptographically authenticate the owner's offline WOTS+ signature on `self.header`.
        verify_ots_signature(
            &self.owner_pubkey,
            TxDomain::KeyRotate,
            self.header.chain_id,
            &self.header.signing_bytes(),
            &self.owner_sig,
        )?;
        if self.offending_tx_bytes.is_empty() {
            return Err(SessionError::InvalidParameters(
                "offending_tx_bytes cannot be empty in DelegationCapBreachProof",
            ));
        }
        let violated = match self.breach_kind {
            DelegationBreachKind::SpendCapExceeded => {
                // Verify offending tx bytes decode cleanly if 20-byte CompactFastTx and confirm
                // `prior_cumulative_spent + amount > max_spend_cap` (or overflows u64).
                let tx_ok = if self.offending_tx_bytes.len() == COMPACT_FAST_TX_BYTES {
                    let arr: [u8; COMPACT_FAST_TX_BYTES] =
                        self.offending_tx_bytes.as_slice().try_into().unwrap();
                    let tx = CompactFastTx::from_bytes(&arr);
                    match self.prior_cumulative_spent.checked_add(tx.amount) {
                        Some(sum) => {
                            sum == self.observed_value && sum > self.header.max_spend_cap
                        }
                        None => self.observed_value == u64::MAX,
                    }
                } else {
                    self.observed_value > self.header.max_spend_cap
                        || (self.header.max_spend_cap == u64::MAX
                            && self.prior_cumulative_spent > 0
                            && self.observed_value == u64::MAX)
                };
                self.limit_value == self.header.max_spend_cap && tx_ok
            }
            DelegationBreachKind::EpochExpired => {
                self.observed_value < self.header.epoch_start
                    || self.observed_value > self.header.epoch_end
            }
            DelegationBreachKind::ShardMismatch => {
                self.observed_value != self.header.shard_id as u64
            }
            DelegationBreachKind::SeqLimitExceeded => {
                self.limit_value == self.header.max_seq
                    && (self.observed_value == 0
                        || self.observed_value > self.header.max_seq
                        || self.observed_value <= self.prior_last_seq)
            }
        };
        if !violated {
            return Err(SessionError::InvalidParameters(
                "claimed delegation breach does not hold",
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
                + crate::ots_sig::OTS_PUBKEY_BYTES
                + 2
                + sig_bytes.len()
                + 1
                + 32
                + 2
                + self.offending_tx_bytes.len(),
        );
        out.extend_from_slice(b"VRNMDBP2");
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
        let tx_len = u16::try_from(self.offending_tx_bytes.len()).map_err(|_| {
            SessionError::FraudProofTooLarge {
                len: self.offending_tx_bytes.len(),
                max: MAX_COMPACT_FRAUD_PROOF_BYTES,
            }
        })?;
        out.extend_from_slice(&tx_len.to_be_bytes());
        out.extend_from_slice(&self.offending_tx_bytes);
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
        let min_fixed =
            8 + SESSION_HEADER_BYTES + 32 + crate::ots_sig::OTS_PUBKEY_BYTES + 2 + 1 + 32 + 2;
        if bytes.len() < min_fixed || bytes.len() > MAX_COMPACT_FRAUD_PROOF_BYTES {
            return Err(SessionError::InvalidEncoding(
                "DelegationCapBreachProof invalid length".into(),
            ));
        }
        if &bytes[0..8] != b"VRNMDBP2" {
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
        let owner_pubkey =
            OtsPublicKey::from_bytes(&bytes[c..c + crate::ots_sig::OTS_PUBKEY_BYTES])?;
        c += crate::ots_sig::OTS_PUBKEY_BYTES;
        let sig_len = u16::from_be_bytes(bytes[c..c + 2].try_into().unwrap()) as usize;
        c += 2;
        if c + sig_len + 1 + 32 + 2 > bytes.len() {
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
        let tx_len = u16::from_be_bytes(bytes[c..c + 2].try_into().unwrap()) as usize;
        c += 2;
        if bytes.len() != c + tx_len {
            return Err(SessionError::InvalidEncoding(
                "DelegationCapBreachProof trailing/truncated tx bytes".into(),
            ));
        }
        let offending_tx_bytes = bytes[c..c + tx_len].to_vec();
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
            offending_tx_bytes,
        })
    }
}

/// Per-session spend-cap, epoch-window, lane, revocation, and shard tracker that emits a
/// cryptographically self-verifying [`DelegationCapBreachProof`] on any policy violation.
#[derive(Debug, Clone)]
pub struct SessionCapTracker {
    pub header: SessionDelegationHeader,
    owner_pubkey: OtsPublicKey,
    owner_sig: OtsSignature,
    pub cumulative_spent: u64,
    pub last_seq: u64,
    pub revoked: bool,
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
        }
    }

    /// Permanently revoke this hot session certificate (closing L-07).
    pub fn revoke(&mut self) {
        self.revoked = true;
    }

    /// Returns `true` if this hot session certificate has been revoked.
    #[inline]
    pub fn is_revoked(&self) -> bool {
        self.revoked
    }

    /// Record a fast-path spend, returning `Err(DelegationCapBreachProof)` without mutating state
    /// if the session is revoked, or if the shard, epoch window, sequence limit, `tx_bytes`
    /// amount, or cumulative spend cap is violated.
    pub fn check_and_record_spend(
        &mut self,
        shard_id: u16,
        current_epoch: u64,
        amount: u64,
        seq: u64,
        tx_bytes: &[u8],
    ) -> Result<(), DelegationCapBreachProof> {
        self.check_and_record_spend_with_lane(
            self.header.allowed_lane,
            shard_id,
            current_epoch,
            amount,
            seq,
            tx_bytes,
        )
    }

    /// Lane-enforced fast-path spend validation (closing L-07): enforces `revoked == false`,
    /// `lane == header.allowed_lane`, `CompactFastTx` `tx_bytes` amount cross-checking, shard,
    /// epoch window, monotonic seq, and `checked_add` cumulative spend cap.
    pub fn check_and_record_spend_with_lane(
        &mut self,
        lane: SessionLane,
        shard_id: u16,
        current_epoch: u64,
        amount: u64,
        seq: u64,
        tx_bytes: &[u8],
    ) -> Result<(), DelegationCapBreachProof> {
        let build_proof = |breach_kind, observed_value, limit_value, prior, prior_seq| {
            DelegationCapBreachProof {
                header: self.header,
                cert_id: self.header.cert_id(),
                owner_pubkey: self.owner_pubkey,
                owner_sig: self.owner_sig.clone(),
                breach_kind,
                observed_value,
                limit_value,
                prior_cumulative_spent: prior,
                prior_last_seq: prior_seq,
                offending_tx_bytes: tx_bytes.to_vec(),
            }
        };

        if self.revoked {
            return Err(build_proof(
                DelegationBreachKind::EpochExpired,
                u64::MAX,
                self.header.epoch_end,
                self.cumulative_spent,
                self.last_seq,
            ));
        }
        if lane != self.header.allowed_lane {
            return Err(build_proof(
                DelegationBreachKind::ShardMismatch,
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
        // L-07: Cross-check `tx_bytes` against `amount` when a 20-byte CompactFastTx is supplied.
        if tx_bytes.len() == COMPACT_FAST_TX_BYTES {
            let arr: [u8; COMPACT_FAST_TX_BYTES] = tx_bytes.try_into().unwrap();
            let decoded = CompactFastTx::from_bytes(&arr);
            if decoded.amount != amount {
                return Err(build_proof(
                    DelegationBreachKind::SpendCapExceeded,
                    decoded.amount,
                    self.header.max_spend_cap,
                    self.cumulative_spent,
                    self.last_seq,
                ));
            }
        }
        if seq == 0 || seq <= self.last_seq || seq > self.header.max_seq {
            return Err(build_proof(
                DelegationBreachKind::SeqLimitExceeded,
                seq,
                self.header.max_seq,
                self.cumulative_spent,
                self.last_seq,
            ));
        }
        let Some(new_total) = self.cumulative_spent.checked_add(amount) else {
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

    /// Deterministic ordered payload digest committing the exact SoA arrays BEFORE deriving `gamma`.
    pub fn ordered_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_SOA_PAYLOAD_V1");
        h.update(&(self.len() as u64).to_be_bytes());
        for i in 0..self.len() {
            h.update(&self.senders[i].to_le_bytes());
            h.update(&self.recipients[i].to_le_bytes());
            h.update(&self.amounts[i].to_le_bytes());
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
    /// Returns `Err` if any `amounts[i] > MAX_COMPACT_AMOUNT` instead of silently masking (L-07).
    pub fn derive_implicit_limbs(
        &self,
        initial_last_pages: &BTreeMap<u32, u64>,
    ) -> Result<Vec<(u128, u128)>, SessionError> {
        let mut cursor = initial_last_pages.clone();
        let mut out = Vec::with_capacity(self.len());
        for i in 0..self.len() {
            if self.amounts[i] > MAX_COMPACT_AMOUNT {
                return Err(SessionError::InvalidParameters(
                    "amount exceeds 56-bit compact limit",
                ));
            }
            let sender = self.senders[i];
            let next_page = cursor.get(&sender).copied().unwrap_or(0).saturating_add(1);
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
// 4. Mode A — Stride-8 Poly-CW Folded Batch Auth (Zero Degree Blowup, Pure-IT)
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

/// Strictly single-use context key preventing pad reuse across shards, epochs, batches, or pages.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModeAPadContext {
    pub sender_idx: u32,
    pub shard_id: u16,
    pub epoch: u64,
    pub batch_seq: u64,
    pub start_page: u64,
}

/// Pairwise scalar `(r_{u,h}, s_{u,batch,h})` key share for verifier `h` in Mode A (`#46`/`#50`).
#[derive(Clone)]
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

/// Sign one sender's burst of `(w0, w1)` limbs for `N` verifiers using Mode A Stride-8 Poly-CW.
pub fn mode_a_sign_sender_burst(
    ctx: ModeAPadContext,
    tx_limbs: &[(u128, u128)],
    verifier_keys: &[ModeAPairwiseKey],
) -> Result<ModeASenderBurstAuth, SessionError> {
    if verifier_keys.is_empty() || tx_limbs.is_empty() {
        return Err(SessionError::InvalidParameters(
            "mode_a_sign_sender_burst requires non-empty txs and verifier_keys",
        ));
    }
    let mut flat = Vec::with_capacity(tx_limbs.len() * 2);
    for &(w0, w1) in tx_limbs {
        flat.push(w0);
        flat.push(w1);
    }
    let mut verifier_tags = Vec::with_capacity(verifier_keys.len());
    for vk in verifier_keys {
        let poly = poly_cw_stride8_eval(&flat, vk.r);
        verifier_tags.push(add_mod(poly, vk.s_batch));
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
    let mut g_pow = 1u128;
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
        if self.burned_contexts.contains(&ctx) {
            return Err(SessionError::PadAlreadyBurned);
        }
        self.active_keys.insert(ctx, (r, s_batch));
        Ok(())
    }

    /// Verify a folded Mode A batch proof on verifier `h` in constant time, rejecting `gamma == 0`,
    /// `gamma >= PRIME_P`, non-canonical limbs/tags, empty bursts, and duplicate/burned contexts,
    /// and burning every consumed one-time `s_{u,batch,h}` pad atomically upon acceptance (C-16).
    pub fn verify_and_burn_folded(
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
        let mut g_pow = 1u128;
        let mut seen = BTreeSet::new();

        for (ctx, tx_limbs) in ordered_sender_bursts {
            if tx_limbs.is_empty() {
                return Err(SessionError::InvalidParameters(
                    "Mode A sender burst cannot be empty",
                ));
            }
            if !seen.insert(*ctx) || self.burned_contexts.contains(ctx) {
                return Err(SessionError::PadAlreadyBurned);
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
            for &(w0, w1) in tx_limbs {
                if w0 >= PRIME_P || w1 >= PRIME_P {
                    return Err(SessionError::InvalidParameters(
                        "non-canonical Mode A tx limb >= PRIME_P",
                    ));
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

    /// Verify a folded Mode A batch proof while ALSO enforcing `chain_id` and exact post-commit
    /// Fiat-Shamir `gamma == derive_batch_gamma(...)` binding (C-16).
    pub fn verify_and_burn_folded_bound(
        &mut self,
        expected_chain_id: u64,
        ordered_payload_digest: &[u8; 32],
        proof: &ModeAFoldedBatchProof,
        ordered_sender_bursts: &[(ModeAPadContext, Vec<(u128, u128)>)],
    ) -> Result<(), SessionError> {
        if proof.chain_id != expected_chain_id {
            return Err(SessionError::ChainIdMismatch {
                expected: expected_chain_id,
                got: proof.chain_id,
            });
        }
        let expected_gamma = derive_batch_gamma(
            proof.chain_id,
            proof.shard_id,
            proof.epoch,
            proof.batch_seq,
            ordered_payload_digest,
        );
        if !ct_eq_u128(proof.gamma, expected_gamma) {
            return Err(SessionError::InvalidParameters(
                "Mode A proof.gamma does not match committed batch payload digest",
            ));
        }
        self.verify_and_burn_folded(proof, ordered_sender_bursts)
    }
}

// ============================================================================
// 5. Mode B — Transferable Linear Folded Multireceiver USS (Exact Degree N-1)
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

/// Strictly linear, move-only single-use degree-`(N - 1)` multireceiver USS signing slot for one
/// fast-path tx (`A_0(X), A_1(X), A_2(X)` over `F_(2^127 - 1)`).
///
/// Omits `Clone`/`Copy` so Rust ownership statically prevents two-time slot reuse (C-16).
/// Survives `N - 1` of `N` colluding validators even if `P = NP`!
pub struct LinearUssSlot {
    pub slot_id: u64,
    pub num_verifiers: usize,
    a0: Vec<u128>,
    a1: Vec<u128>,
    a2: Vec<u128>,
}

impl Drop for LinearUssSlot {
    fn drop(&mut self) {
        for c in self.a0.iter_mut().chain(self.a1.iter_mut()).chain(self.a2.iter_mut()) {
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

/// Honest verifier `h`'s private scalar evaluation triple `(A_0(v_h), A_1(v_h), A_2(v_h))` at
/// `v_h = (h + 1) as u128` for one [`LinearUssSlot`], explicitly bound to `sender_idx` (M-05).
#[derive(Clone)]
pub struct LinearUssVerifierEval {
    pub sender_idx: u32,
    pub slot_id: u64,
    pub verifier_x: u64,
    pub a0_eval: u128,
    pub a1_eval: u128,
    pub a2_eval: u128,
}

impl Drop for LinearUssVerifierEval {
    fn drop(&mut self) {
        zeroize_u128(&mut self.a0_eval);
        zeroize_u128(&mut self.a1_eval);
        zeroize_u128(&mut self.a2_eval);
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
        })
    }

    /// Derive verifier `verifier_idx`'s independent evaluation triple at `x = verifier_idx + 1`,
    /// bound to `sender_idx` (closing M-05).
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
        })
    }

    /// Derive verifier `verifier_idx`'s evaluation triple for `sender_idx = 0`.
    pub fn derive_verifier_eval(
        &self,
        verifier_idx: usize,
    ) -> Result<LinearUssVerifierEval, SessionError> {
        self.derive_verifier_eval_for_sender(verifier_idx, 0)
    }

    /// Compute the exact degree-`(N - 1)` linear signature polynomial
    /// `sigma(X) = A_0(X) + w0 * A_1(X) + w1 * A_2(X) mod P` and consume this one-time slot.
    pub fn sign_and_consume(self, w0: u128, w1: u128) -> Result<Vec<u128>, SessionError> {
        if w0 >= PRIME_P || w1 >= PRIME_P {
            return Err(SessionError::InvalidParameters("non-canonical limb >= PRIME_P"));
        }
        let mut sig = Vec::with_capacity(self.num_verifiers);
        for d in 0..self.num_verifiers {
            let term = add_mod(
                self.a0[d],
                add_mod(mul_mod(w0, self.a1[d]), mul_mod(w1, self.a2[d])),
            );
            sig.push(term);
        }
        Ok(sig)
    }
}

/// Mode B folded batch USS polynomial `Sigma_batch(X) = sum_{i=0}^{B-1} gamma^i * sigma_i(X) mod P`
/// — **exact degree `N - 1`** (`16 * N` bytes TOTAL for an entire batch of `16,384` txs!).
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

    /// Fold `B` individual degree-`(N - 1)` USS signatures into ONE degree-`(N - 1)` polynomial.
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
        let mut g_pow = 1u128;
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

    /// Verify this folded Mode B batch on honest verifier `V_h` (with point `verifier_x = h + 1`)
    /// using ONLY `V_h`'s private evaluations `(a0_{i,h}, a1_{i,h}, a2_{i,h})`.
    ///
    /// Enforces `1 <= gamma < PRIME_P`, `batch_len > 0`, exact degree `sigma_batch_coeffs.len() ==
    /// num_verifiers`, `1 <= verifier_x <= num_verifiers`, canonical `< PRIME_P` on all coeffs/limbs/evals,
    /// and strictly distinct `slot_id`s across the batch (C-16).
    pub fn verify_on_verifier(
        &self,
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
        let lhs = eval_poly_f127(&self.sigma_batch_coeffs, verifier_x as u128);
        let mut rhs = 0u128;
        let mut g_pow = 1u128;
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
            if ev.a0_eval >= PRIME_P || ev.a1_eval >= PRIME_P || ev.a2_eval >= PRIME_P {
                return Err(SessionError::InvalidParameters(
                    "non-canonical Mode B verifier evaluation >= PRIME_P",
                ));
            }
            let expected_i = add_mod(
                ev.a0_eval,
                add_mod(mul_mod(w0, ev.a1_eval), mul_mod(w1, ev.a2_eval)),
            );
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

    /// Verify Mode B folded proof while enforcing exact post-commit Fiat-Shamir `gamma` binding (C-16).
    pub fn verify_on_verifier_bound(
        &self,
        expected_gamma: u128,
        verifier_x: u64,
        tx_limbs: &[(u128, u128)],
        verifier_evals: &[LinearUssVerifierEval],
    ) -> Result<(), SessionError> {
        if expected_gamma == 0 || expected_gamma >= PRIME_P || !ct_eq_u128(self.gamma, expected_gamma) {
            return Err(SessionError::InvalidParameters(
                "Mode B proof.gamma does not match committed batch challenge",
            ));
        }
        self.verify_on_verifier(verifier_x, tx_limbs, verifier_evals)
    }
}

/// Stateful Mode B verifier tracking permanently burned `(sender_idx, slot_id)` pairs so
/// verified USS slots can never be replayed across batches or burned cross-sender (C-16 / M-05).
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

    /// Verify `proof` against `expected_gamma` and burn every `(sender_idx, slot_id)` atomically on acceptance.
    pub fn verify_and_burn(
        &mut self,
        expected_gamma: u128,
        proof: &ModeBFoldedUssProof,
        tx_limbs: &[(u128, u128)],
        verifier_evals: &[LinearUssVerifierEval],
    ) -> Result<(), SessionError> {
        for ev in verifier_evals {
            if self.burned_slots.contains(&(ev.sender_idx, ev.slot_id)) {
                return Err(SessionError::PadAlreadyBurned);
            }
        }
        proof.verify_on_verifier_bound(expected_gamma, self.verifier_x, tx_limbs, verifier_evals)?;
        for ev in verifier_evals {
            self.burned_slots.insert((ev.sender_idx, ev.slot_id));
        }
        Ok(())
    }

    #[inline]
    pub fn is_burned_for_sender(&self, sender_idx: u32, slot_id: u64) -> bool {
        self.burned_slots.contains(&(sender_idx, slot_id))
    }

    #[inline]
    pub fn is_burned(&self, slot_id: u64) -> bool {
        self.burned_slots.iter().any(|&(_, s)| s == slot_id)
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
    {
        return Err(SessionError::InvalidParameters(
            "invalid bisection input slices, committed claim, or gamma",
        ));
    }

    // Precompute powers `gamma^0 .. gamma^{n-1}`.
    let mut g_pows = Vec::with_capacity(n);
    let mut cur = 1u128;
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
        if !ct_eq_u128(proposer_claimed_per_tx[0], parent_claim) {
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
    if n == 0 || proposer_claimed_per_tx.len() != n || gamma == 0 || gamma >= PRIME_P {
        return Err(SessionError::InvalidParameters(
            "invalid bisection input slices or gamma",
        ));
    }
    let mut committed = 0u128;
    let mut cur = 1u128;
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
        let header = SessionDelegationHeader::new(
            Network::Mainnet.chain_id(),
            7, // shard 7
            10,
            20,
            100_000, // strict 100k vern spend cap
            1_000,
            SessionLane::Express,
            owner,
            [0xABu8; 32],
        )
        .unwrap();

        let cert = SessionDelegationCert::sign_offline(&mut ks, header).unwrap();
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
        let tx1 = CompactFastTx::new(1, 2, 60_000, 1, 0).unwrap();
        tracker
            .check_and_record_spend(7, 15, tx1.amount, 1, &tx1.to_bytes())
            .unwrap();
        assert_eq!(tracker.cumulative_spent, 60_000);

        // Exceed spend cap (60,000 + 50,000 > 100,000) -> emits verifiable <= 3.5 KB fraud proof!
        let tx_over = CompactFastTx::new(1, 2, 50_000, 2, 0).unwrap();
        let cap_proof = tracker
            .check_and_record_spend(7, 15, tx_over.amount, 2, &tx_over.to_bytes())
            .expect_err("spend cap breach must emit DelegationCapBreachProof");
        assert_eq!(cap_proof.breach_kind, DelegationBreachKind::SpendCapExceeded);
        cap_proof.verify().unwrap();
        let compact = cap_proof.to_compact_fraud_bytes().unwrap();
        assert!(
            compact.len() <= MAX_COMPACT_FRAUD_PROOF_BYTES,
            "fraud proof {} B > 3500 B cap",
            compact.len()
        );
        assert_eq!(
            DelegationCapBreachProof::from_compact_fraud_bytes(&compact).unwrap(),
            cap_proof
        );

        // Epoch expiry breach -> emits verifiable <= 3.5 KB fraud proof!
        let exp_proof = tracker
            .check_and_record_spend(7, 25, 1_000, 2, &tx1.to_bytes())
            .expect_err("expired epoch must emit DelegationCapBreachProof");
        assert_eq!(exp_proof.breach_kind, DelegationBreachKind::EpochExpired);
        exp_proof.verify().unwrap();
        assert!(exp_proof.to_compact_fraud_bytes().unwrap().len() <= MAX_COMPACT_FRAUD_PROOF_BYTES);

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
            let auth = mode_a_sign_sender_burst(ctx, &s_limbs, &vkeys).unwrap();
            sender_bursts.push(auth);
            ordered_inputs.push((ctx, s_limbs));
        }

        let folded = mode_a_fold_batch(1, 3, 5, 42, gamma, &sender_bursts).unwrap();
        // Exact 16 * N = 64 bytes total across ALL 16,384 transactions!
        assert_eq!(folded.vector_wire_bytes(), NUM_VERIFIERS * 16);

        // 1. Tampering 1 bit in tx #9,999 (inside sender burst) MUST FAIL verification!
        let mut tampered_inputs = ordered_inputs.clone();
        tampered_inputs[7].1[500].0 ^= 1;
        assert!(matches!(
            verifiers[0].verify_and_burn_folded(&folded, &tampered_inputs),
            Err(SessionError::BatchAuthFailed { verifier_idx: 0 })
        ));

        // 2. Reordering two txs of the same sender alters implicit w1 page_ids -> MUST FAIL!
        let mut reordered_inputs = ordered_inputs.clone();
        reordered_inputs[0].1.swap(10, 11);
        assert!(matches!(
            verifiers[0].verify_and_burn_folded(&folded, &reordered_inputs),
            Err(SessionError::BatchAuthFailed { verifier_idx: 0 })
        ));

        // 3. Honest verification succeeds on all 4 verifiers and burns pads permanently!
        for v in &mut verifiers {
            v.verify_and_burn_folded(&folded, &ordered_inputs).unwrap();
        }
        // Replay of the exact same batch MUST fail with PadAlreadyBurned!
        assert!(matches!(
            verifiers[0].verify_and_burn_folded(&folded, &ordered_inputs),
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

        for i in 0..BATCH_LEN {
            let tx = CompactFastTx::new(i as u32, (i + 1) as u32, 500 + i as u64, i as u32, 0)
                .unwrap();
            let (w0, w1) = tx.to_field_limbs();
            let slot = LinearUssSlot::generate(i as u64, N).unwrap();
            // Honest verifier #99 receives ONLY its own private evaluation at x = 100.
            // Even if verifiers 0..99 (99 of 100!) pool all their shares, degree-99 poly has
            // 1 full uniformly random degree of freedom left at x = 100!
            honest_v99_evals.push(slot.derive_verifier_eval_for_sender(N - 1, i as u32).unwrap());
            individual_sigs.push(slot.sign_and_consume(w0, w1).unwrap());
            tx_limbs.push((w0, w1));
        }

        let gamma = derive_batch_gamma(1, 0, 1, 1, &[0x77u8; 32]);
        let folded = ModeBFoldedUssProof::fold_signatures(N, gamma, &individual_sigs).unwrap();
        // Exact degree N-1 -> exact 16 * N bytes total across the ENTIRE batch!
        assert_eq!(folded.poly_wire_bytes(), N * 16);

        // Honest verifier #99 accepts authentic folded batch!
        folded
            .verify_on_verifier(N as u64, &tx_limbs, &honest_v99_evals)
            .unwrap();

        // 1-vern forgery on tx #37 amount (bit 64) fails polynomial auth at honest verifier #99!
        let mut forged_limbs = tx_limbs.clone();
        forged_limbs[37].0 = add_mod(forged_limbs[37].0, 1u128 << 64);
        assert!(matches!(
            folded.verify_on_verifier(N as u64, &forged_limbs, &honest_v99_evals),
            Err(SessionError::BatchAuthFailed { verifier_idx: 99 })
        ));
        // M-05 regression: tampering sender_idx (low 32 bits) fails sender binding immediately!
        let mut wrong_sender = tx_limbs.clone();
        wrong_sender[37].0 = add_mod(wrong_sender[37].0, 1);
        assert!(matches!(
            folded.verify_on_verifier(N as u64, &wrong_sender, &honest_v99_evals),
            Err(SessionError::InvalidParameters(_))
        ));

        // 1-bit tamper in Sigma_batch(X) coefficient fails at honest verifier #99!
        let mut bad_poly = folded.clone();
        bad_poly.sigma_batch_coeffs[42] = add_mod(bad_poly.sigma_batch_coeffs[42], 1);
        assert!(matches!(
            bad_poly.verify_on_verifier(N as u64, &tx_limbs, &honest_v99_evals),
            Err(SessionError::BatchAuthFailed { verifier_idx: 99 })
        ));

        // C-16 regression: gamma == 0 / PRIME_P, excess degree, empty batch, and slot replay MUST fail!
        let mut zero_g = folded.clone();
        zero_g.gamma = 0;
        assert!(zero_g
            .verify_on_verifier(N as u64, &tx_limbs, &honest_v99_evals)
            .is_err());
        let mut high_deg = folded.clone();
        high_deg.sigma_batch_coeffs.push(1);
        assert!(high_deg
            .verify_on_verifier(N as u64, &tx_limbs, &honest_v99_evals)
            .is_err());

        // Stateful Mode B verifier burns slot_ids on accept and rejects replay!
        let mut mode_b_state = ModeBVerifierState::new(N as u64).unwrap();
        mode_b_state
            .verify_and_burn(gamma, &folded, &tx_limbs, &honest_v99_evals)
            .unwrap();
        assert!(matches!(
            mode_b_state.verify_and_burn(gamma, &folded, &tx_limbs, &honest_v99_evals),
            Err(SessionError::PadAlreadyBurned)
        ));

        // H-11 regression: appending trailing zero limbs changes poly_cw_stride8_eval!
        let r = random_nonzero_field_elem();
        assert_ne!(
            poly_cw_stride8_eval(&[10, 20], r),
            poly_cw_stride8_eval(&[10, 20, 0, 0], r)
        );

        // H-10 regression: anchored bisection catches a cheating proposer who substitutes honest
        // claims during bisection after committing a fraudulent batch root!
        let exp = vec![10u128, 20, 30, 40];
        let mut committed_bad = 0u128;
        let mut gp = 1u128;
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
    }
}
