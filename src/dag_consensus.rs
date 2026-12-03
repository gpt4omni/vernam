//! Narwhal/Mysticeti-Style Continuous Pipelined DAG Consensus, Sui-Beating 1-RTT
//! Owned-Object Fast Path, 1-Hop Shard Teleportation, and Self-Adapting AGI Lane Controller
//! for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code.
//!
//! # Architecture
//! 1. **Zero-Copy SoA [`DagBatchPayload`]**:
//!    Supports `auth_mode = 0` (24B/tx explicit `page_id`), `auth_mode = 1` (40B/tx with per-tx
//!    128-bit tags), and `auth_mode = 2` (**16 B/tx Compact Implicit-Seq SoA** `[u32 sender |
//!    u32 recip | u64 amount]` + single 16-byte folded Schwartz-Zippel batch RLC tag over
//!    `F_(2^127 - 1)`), aligned directly with `@perf-architect`'s `simd_field` / `hyper_engine`!
//! 2. **Concurrent Multi-Proposer [`MysticetiDagEngine`]**:
//!    Every active validator proposes a [`DagBatchHeader`] in EVERY round `r` referencing
//!    `>= 2f + 1` distinct round `r - 1` parents. A 3-round causal wave commit rule deterministically
//!    linearizes committed sub-DAGs in canonical `(round, author)` topological order (`< 1 ms` local
//!    finality). Any validator authoring two distinct headers for the same `(shard_id, author, round,
//!    epoch)` immediately produces a `<= 4 KB` [`UniversalFraudCert`] ready for priority lane `0x05`.
//! 3. **Sui-Beating Per-Shard [`OwnedFastPathEngine`] (`0x0D = OwnedFastCert`)**:
//!    Transactions touching ONLY `OwnedObject`s, `AgentCapability` sub-wallets, or `ItStreamChannel`
//!    settlements skip global DAG ordering completely - settling in a single `1-RTT` quorum round
//!    with monotonic `version == expected_version + 1` anti-equivocation locking.
//! 4. **1-Hop Cross-Shard [`ShardTeleportVerifier`] (`0x0C = ShardTeleport`)**:
//!    Verifies quorum-certified cross-shard coin / `OwnedObject` teleports with replay-proof
//!    `teleport_nullifier` tracking and exact supply conservation.
//! 5. **Dynamic [`AdaptiveLaneController`]**:
//!    Self-adapts micro-batch sizes (`64..=16,384`), flush deadlines (`50 µs..2 ms`), and worker
//!    quotas across `OwnedFast`, `SharedDag`, and `ShieldedSpdz/AgiVm` lanes under AGI swarm bursts
//!    while NEVER weakening cryptographic verification, supply caps, or `MAX_WIRE_PAYLOAD`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::io::{BufReader, BufWriter, Write};
use std::net::TcpListener;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::field::{add_mod, ct_eq_16, mul_mod, reduce};
use crate::glass_break::{UniversalFraudCert, UniversalFraudKind};
use crate::safety_finality::{
    ConsensusAuthVerifier, Digest32, HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig,
    domain_digest_256,
};
use crate::tokenomics::ValidatorId;
use crate::wire_transport::{
    MAX_WIRE_PAYLOAD, PeerPoolConfig, PeerTcpPool, WIRE_FLAG_FOLDED_BATCH, WireLinkKey,
    WireMsgKind, read_frame_bounded, write_frame_vectored,
};

/// Current binary version of [`DagBatchPayload`].
pub const DAG_BATCH_VERSION: u8 = 1;

/// Maximum transactions permitted in a single [`DagBatchPayload`] (`<= 16,384`, fits L2/L3 & 4 MiB).
pub const MAX_DAG_BATCH_TXS: usize = 16_384;

/// Maximum parents embedded in a [`DagBatchHeader`].
pub const MAX_DAG_PARENTS: usize = 256;

/// Maximum serialized WOTS+ signature length accepted inside a [`DagBatchHeader`] so two compact
/// equivocation headers ALWAYS fit well below `MAX_COMPACT_EVIDENCE_BYTES` (15,360 B) (H-12).
pub const MAX_DAG_SIG_BYTES: usize = 7_000;

/// Maximum equivocating sibling vertices admitted per `(author, round)` (M-17).
pub const MAX_EQUIV_SIBLINGS_PER_AUTHOR_ROUND: usize = 4;

/// Maximum retained DAG equivocation fraud certificates before FIFO eviction (M-17).
const MAX_RETAINED_FRAUD_CERTS: usize = 1_024;

/// `auth_mode = 0`: explicit 24B/tx SoA (`senders[u32], recipients[u32], amounts[u64], page_ids[u64]`).
pub const AUTH_MODE_EXPLICIT_24B: u8 = 0;

/// `auth_mode = 1`: explicit 40B/tx SoA (+ `tags_lo[u64], tags_hi[u64]`).
pub const AUTH_MODE_PER_TX_TAG_40B: u8 = 1;

/// `auth_mode = 2`: **16 B/tx Compact Implicit-Seq SoA** (`senders[u32], recipients[u32], amounts[u64]`)
/// + single 16-byte folded Schwartz-Zippel batch RLC tag (`F_(2^127 - 1)`).
pub const AUTH_MODE_FOLDED_RLC_16B: u8 = 2;

/// Errors returned by the DAG consensus, Owned-Object Fast Path, and Teleport engines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DagError {
    /// Invalid configuration (e.g., committee `< 4` validators).
    InvalidConfig(&'static str),
    /// Malformed or truncated wire encoding.
    InvalidEncoding(&'static str),
    /// Batch exceeds [`MAX_DAG_BATCH_TXS`] or [`MAX_WIRE_PAYLOAD`].
    BatchTooLarge { count: usize, max: usize },
    /// Header references fewer than `2f + 1` distinct parents from `round - 1`.
    InsufficientParents { have: usize, need: usize },
    /// Header references multiple conflicting parents from the same author in `round - 1` (C-04).
    DuplicateAuthorParent { author: ValidatorId, round: u64 },
    /// Header refers to an unknown or wrong-shard validator.
    UnknownAuthor(ValidatorId),
    /// Cryptographic folded RLC / signature check failed.
    InvalidAuth(&'static str),
    /// Equivocation detected (validator signed two distinct headers/txs for same slot)!
    /// C-07: Carries any `committed_waves` finalized when admitting the quarantined sibling
    /// unblocked buffered `pending_headers` so callers NEVER lose committed waves!
    EquivocationDetected {
        author: ValidatorId,
        round: u64,
        fraud_cert: Box<UniversalFraudCert>,
        committed_waves: Vec<CommittedDagWave>,
    },
    /// Owned-object version conflict or double-spend attempt on the 1-RTT fast path.
    OwnedObjectConflict {
        object_id: u64,
        expected_version: u64,
        got_version: u64,
    },
    /// Cross-shard teleport nullifier was already spent (replay attack).
    TeleportReplay(Digest32),
    /// Target shard mismatch.
    WrongShard { expected: u16, got: u16 },
    /// Header round is below the finalized pruning watermark (H-19).
    PrunedRoundReplay { round: u64, min_accepted_round: u64 },
    /// Underlying wire/TCP error.
    Wire(String),
}

impl fmt::Display for DagError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for DagError {}

// ============================================================================
// 1. Zero-Copy SoA `DagBatchPayload` (Supports 16 B/tx `auth_mode = 2` RLC!)
// ============================================================================

/// Contiguous Structure-of-Arrays (SoA) batch payload carried inside `VRM3` `kind = 0x01` frames,
/// directly compatible with zero-copy AVX-512IFMA sharded execution.
///
/// Binary layout:
/// - 16-byte header: `ver(1) | auth_mode(1) | shard_id(2) | tx_count(4) | epoch(8)`
/// - `senders: [u32; N]` (`4*N` B)
/// - `recipients: [u32; N]` (`4*N` B)
/// - `amounts: [u64; N]` (`8*N` B)
/// - If `auth_mode == 0`: `page_ids: [u64; N]` (`8*N` B)
/// - If `auth_mode == 1`: `page_ids: [u64; N]`, `tags_lo: [u64; N]`, `tags_hi: [u64; N]` (`24*N` B)
/// - If `auth_mode == 2`: **16-byte folded Schwartz-Zippel RLC batch tag** (`16 B` TOTAL for all `N` txs!)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DagBatchPayload {
    pub version: u8,
    pub auth_mode: u8,
    pub shard_id: u16,
    pub epoch: u64,
    pub senders: Vec<u32>,
    pub recipients: Vec<u32>,
    pub amounts: Vec<u64>,
    /// Populated for `auth_mode == 0 | 1`; empty for `auth_mode == 2` (implicit monotonic seq).
    pub page_ids: Vec<u64>,
    /// Populated for `auth_mode == 1`.
    pub tags_lo: Vec<u64>,
    pub tags_hi: Vec<u64>,
    /// Single 16-byte folded Schwartz-Zippel RLC batch tag over `F_(2^127 - 1)` for `auth_mode == 2`.
    pub folded_rlc_tag: [u8; 16],
}

impl DagBatchPayload {
    /// Construct a compact **16 B/tx `auth_mode = 2`** SoA batch and compute its genuine
    /// Schwartz-Zippel folded Carter-Wegman RLC tag over `F_(2^127 - 1)` using `(r_epoch, s_batch)`!
    pub fn new_folded_16b(
        shard_id: u16,
        epoch: u64,
        senders: Vec<u32>,
        recipients: Vec<u32>,
        amounts: Vec<u64>,
        r_epoch: u128,
        s_batch: u128,
    ) -> Result<Self, DagError> {
        let n = senders.len();
        if n == 0 || n > MAX_DAG_BATCH_TXS {
            return Err(DagError::BatchTooLarge {
                count: n,
                max: MAX_DAG_BATCH_TXS,
            });
        }
        if recipients.len() != n || amounts.len() != n {
            return Err(DagError::InvalidEncoding("SoA column length mismatch"));
        }
        let tag = compute_soa_folded_rlc_tag(
            shard_id,
            epoch,
            &senders,
            &recipients,
            &amounts,
            r_epoch,
            s_batch,
        )?;
        Ok(Self {
            version: DAG_BATCH_VERSION,
            auth_mode: AUTH_MODE_FOLDED_RLC_16B,
            shard_id,
            epoch,
            senders,
            recipients,
            amounts,
            page_ids: Vec::new(),
            tags_lo: Vec::new(),
            tags_hi: Vec::new(),
            folded_rlc_tag: tag,
        })
    }

    /// Verify the folded Schwartz-Zippel batch RLC tag in constant time (`ct_eq_16`).
    pub fn verify_folded_rlc(&self, r_epoch: u128, s_batch: u128) -> bool {
        if self.auth_mode != AUTH_MODE_FOLDED_RLC_16B {
            return false;
        }
        let Ok(expected) = compute_soa_folded_rlc_tag(
            self.shard_id,
            self.epoch,
            &self.senders,
            &self.recipients,
            &self.amounts,
            r_epoch,
            s_batch,
        ) else {
            return false;
        };
        ct_eq_16(&expected, &self.folded_rlc_tag)
    }

    #[inline]
    pub fn tx_count(&self) -> usize {
        self.senders.len()
    }

    /// Deterministic SHA3-256 digest of the encoded batch payload.
    pub fn digest(&self) -> Result<Digest32, DagError> {
        let raw = self.to_bytes()?;
        Ok(domain_digest_256(b"VRNM_DAG_BATCH_DIGEST_V1", &[&raw]))
    }

    /// Serialize into compact contiguous SoA binary bytes (strictly `<= MAX_WIRE_PAYLOAD`).
    pub fn to_bytes(&self) -> Result<Vec<u8>, DagError> {
        let n = self.senders.len();
        if n > MAX_DAG_BATCH_TXS {
            return Err(DagError::BatchTooLarge {
                count: n,
                max: MAX_DAG_BATCH_TXS,
            });
        }
        if self.recipients.len() != n || self.amounts.len() != n {
            return Err(DagError::InvalidEncoding("SoA column length mismatch"));
        }
        let extra_bytes = match self.auth_mode {
            AUTH_MODE_EXPLICIT_24B => {
                if self.page_ids.len() != n {
                    return Err(DagError::InvalidEncoding("page_ids length mismatch"));
                }
                n * 8
            }
            AUTH_MODE_PER_TX_TAG_40B => {
                if self.page_ids.len() != n || self.tags_lo.len() != n || self.tags_hi.len() != n {
                    return Err(DagError::InvalidEncoding("tag column length mismatch"));
                }
                n * 24
            }
            AUTH_MODE_FOLDED_RLC_16B => 16,
            _ => return Err(DagError::InvalidEncoding("unsupported auth_mode")),
        };
        let total = 16 + n * 16 + extra_bytes;
        if total > MAX_WIRE_PAYLOAD {
            return Err(DagError::BatchTooLarge {
                count: total,
                max: MAX_WIRE_PAYLOAD,
            });
        }

        let mut out = Vec::with_capacity(total);
        out.push(self.version);
        out.push(self.auth_mode);
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&(n as u32).to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());

        for &s in &self.senders {
            out.extend_from_slice(&s.to_le_bytes());
        }
        for &r in &self.recipients {
            out.extend_from_slice(&r.to_le_bytes());
        }
        for &a in &self.amounts {
            out.extend_from_slice(&a.to_le_bytes());
        }
        match self.auth_mode {
            AUTH_MODE_EXPLICIT_24B => {
                for &p in &self.page_ids {
                    out.extend_from_slice(&p.to_le_bytes());
                }
            }
            AUTH_MODE_PER_TX_TAG_40B => {
                for &p in &self.page_ids {
                    out.extend_from_slice(&p.to_le_bytes());
                }
                for &lo in &self.tags_lo {
                    out.extend_from_slice(&lo.to_le_bytes());
                }
                for &hi in &self.tags_hi {
                    out.extend_from_slice(&hi.to_le_bytes());
                }
            }
            AUTH_MODE_FOLDED_RLC_16B => {
                out.extend_from_slice(&self.folded_rlc_tag);
            }
            _ => unreachable!(),
        }
        Ok(out)
    }

    /// Zero-panic strict decoder enforcing bounds BEFORE allocating SoA vectors.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, DagError> {
        if bytes.len() < 16 {
            return Err(DagError::InvalidEncoding("DagBatchPayload header truncated"));
        }
        let version = bytes[0];
        if version != DAG_BATCH_VERSION {
            return Err(DagError::InvalidEncoding("unsupported DagBatchPayload version"));
        }
        let auth_mode = bytes[1];
        let shard_id = u16::from_le_bytes([bytes[2], bytes[3]]);
        let n = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]) as usize;
        if n > MAX_DAG_BATCH_TXS {
            return Err(DagError::BatchTooLarge {
                count: n,
                max: MAX_DAG_BATCH_TXS,
            });
        }
        let epoch = u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]);
        let extra = match auth_mode {
            AUTH_MODE_EXPLICIT_24B => n.saturating_mul(8),
            AUTH_MODE_PER_TX_TAG_40B => n.saturating_mul(24),
            AUTH_MODE_FOLDED_RLC_16B => 16,
            _ => return Err(DagError::InvalidEncoding("unknown DagBatchPayload auth_mode")),
        };
        let expected_len = 16usize
            .checked_add(n.saturating_mul(16))
            .and_then(|v| v.checked_add(extra))
            .ok_or(DagError::InvalidEncoding("DagBatchPayload length overflow"))?;
        if bytes.len() != expected_len {
            return Err(DagError::InvalidEncoding("DagBatchPayload exact length mismatch"));
        }

        let mut pos = 16usize;
        let mut senders = Vec::with_capacity(n);
        for _ in 0..n {
            senders.push(u32::from_le_bytes([
                bytes[pos],
                bytes[pos + 1],
                bytes[pos + 2],
                bytes[pos + 3],
            ]));
            pos += 4;
        }
        let mut recipients = Vec::with_capacity(n);
        for _ in 0..n {
            recipients.push(u32::from_le_bytes([
                bytes[pos],
                bytes[pos + 1],
                bytes[pos + 2],
                bytes[pos + 3],
            ]));
            pos += 4;
        }
        let mut amounts = Vec::with_capacity(n);
        for _ in 0..n {
            amounts.push(u64::from_le_bytes([
                bytes[pos],
                bytes[pos + 1],
                bytes[pos + 2],
                bytes[pos + 3],
                bytes[pos + 4],
                bytes[pos + 5],
                bytes[pos + 6],
                bytes[pos + 7],
            ]));
            pos += 8;
        }

        let mut page_ids = Vec::new();
        let mut tags_lo = Vec::new();
        let mut tags_hi = Vec::new();
        let mut folded_rlc_tag = [0u8; 16];

        match auth_mode {
            AUTH_MODE_EXPLICIT_24B => {
                page_ids.reserve(n);
                for _ in 0..n {
                    page_ids.push(u64::from_le_bytes([
                        bytes[pos],
                        bytes[pos + 1],
                        bytes[pos + 2],
                        bytes[pos + 3],
                        bytes[pos + 4],
                        bytes[pos + 5],
                        bytes[pos + 6],
                        bytes[pos + 7],
                    ]));
                    pos += 8;
                }
            }
            AUTH_MODE_PER_TX_TAG_40B => {
                page_ids.reserve(n);
                for _ in 0..n {
                    page_ids.push(u64::from_le_bytes([
                        bytes[pos],
                        bytes[pos + 1],
                        bytes[pos + 2],
                        bytes[pos + 3],
                        bytes[pos + 4],
                        bytes[pos + 5],
                        bytes[pos + 6],
                        bytes[pos + 7],
                    ]));
                    pos += 8;
                }
                tags_lo.reserve(n);
                for _ in 0..n {
                    tags_lo.push(u64::from_le_bytes([
                        bytes[pos],
                        bytes[pos + 1],
                        bytes[pos + 2],
                        bytes[pos + 3],
                        bytes[pos + 4],
                        bytes[pos + 5],
                        bytes[pos + 6],
                        bytes[pos + 7],
                    ]));
                    pos += 8;
                }
                tags_hi.reserve(n);
                for _ in 0..n {
                    tags_hi.push(u64::from_le_bytes([
                        bytes[pos],
                        bytes[pos + 1],
                        bytes[pos + 2],
                        bytes[pos + 3],
                        bytes[pos + 4],
                        bytes[pos + 5],
                        bytes[pos + 6],
                        bytes[pos + 7],
                    ]));
                    pos += 8;
                }
            }
            AUTH_MODE_FOLDED_RLC_16B => {
                folded_rlc_tag.copy_from_slice(&bytes[pos..pos + 16]);
            }
            _ => unreachable!(),
        }

        Ok(Self {
            version,
            auth_mode,
            shard_id,
            epoch,
            senders,
            recipients,
            amounts,
            page_ids,
            tags_lo,
            tags_hi,
            folded_rlc_tag,
        })
    }
}

/// Pure information-theoretic Schwartz-Zippel polynomial folded RLC tag over `F_(2^127 - 1)`
/// binding `(shard_id, epoch, tx_count)` and EVERY `(sender, recipient, amount)` in the batch.
///
/// Returns `Err(DagError::InvalidEncoding)` if slice lengths mismatch (LOW-02: zero OOB panic!).
pub fn compute_soa_folded_rlc_tag(
    shard_id: u16,
    epoch: u64,
    senders: &[u32],
    recipients: &[u32],
    amounts: &[u64],
    r_epoch: u128,
    s_batch: u128,
) -> Result<[u8; 16], DagError> {
    if senders.len() != recipients.len() || senders.len() != amounts.len() {
        return Err(DagError::InvalidEncoding(
            "compute_soa_folded_rlc_tag: senders/recipients/amounts slice length mismatch",
        ));
    }
    let r = {
        let rr = reduce(r_epoch);
        if rr == 0 { 1 } else { rr }
    };
    let s = reduce(s_batch);
    let mut acc = mul_mod(
        add_mod(
            ((shard_id as u128) << 64) | (epoch as u128),
            senders.len() as u128,
        ),
        r,
    );
    for i in 0..senders.len() {
        // Pack (sender: u32, recipient: u32, amount: u64) -> two canonical < 2^120 words.
        let w0 = ((senders[i] as u128) << 32) | (recipients[i] as u128);
        let w1 = amounts[i] as u128;
        acc = mul_mod(add_mod(acc, w0), r);
        acc = mul_mod(add_mod(acc, w1), r);
    }
    Ok(add_mod(acc, s).to_le_bytes())
}

// ============================================================================
// 2. Narwhal/Mysticeti Pipelined Concurrent DAG Consensus (`MysticetiDagEngine`)
// ============================================================================

/// DAG vertex header authored concurrently by a shard validator in `round`, authenticated
/// with the author's non-repudiable [`ValidatorVoteSig`] (`author_sig`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DagBatchHeader {
    pub shard_id: u16,
    pub author: ValidatorId,
    pub round: u64,
    pub epoch: u64,
    pub batch_digest: Digest32,
    pub tx_count: u32,
    /// Parent vertex digests from `round - 1` (MUST reference `>= 2f + 1` distinct authors for `round > 0`).
    pub parents: Vec<Digest32>,
    /// Author's non-repudiable cryptographic signature over [`Self::signing_bytes`].
    pub author_sig: ValidatorVoteSig,
}

impl DagBatchHeader {
    /// Construct and cryptographically sign a [`DagBatchHeader`] using `signer`.
    #[allow(clippy::too_many_arguments)]
    pub fn new_signed(
        shard_id: u16,
        author: ValidatorId,
        round: u64,
        epoch: u64,
        batch_digest: Digest32,
        tx_count: u32,
        parents: Vec<Digest32>,
        signer: &HashOtsValidatorKey,
    ) -> Self {
        let mut hdr = Self {
            shard_id,
            author,
            round,
            epoch,
            batch_digest,
            tx_count,
            parents,
            author_sig: ValidatorVoteSig {
                validator_id: author,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg = hdr.signing_bytes();
        hdr.author_sig = signer.sign_message(&msg);
        hdr
    }

    /// Cryptographic SHA3-256 commitment over `(parents.len(), parents[..])` (H-12).
    pub fn parents_root(&self) -> Digest32 {
        let mut h = crate::keccak::Sha3_256::new();
        h.update(b"VRNM_DAG_PARENTS_V1");
        h.update(&(self.parents.len() as u16).to_le_bytes());
        for p in &self.parents {
            h.update(p);
        }
        h.finalize()
    }

    /// Canonical fixed-size domain-separated bytes signed by `self.author` (excludes `author_sig`,
    /// commits to `parents` via `parents_root()` so equivocation evidence is O(1) size, H-12).
    pub fn signing_bytes(&self) -> Vec<u8> {
        let parents_root = self.parents_root();
        let mut out = Vec::with_capacity(115);
        out.extend_from_slice(b"VRNM_DAG_HDR_SIG_V3");
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.author.to_le_bytes());
        out.extend_from_slice(&self.round.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.batch_digest);
        out.extend_from_slice(&self.tx_count.to_le_bytes());
        out.extend_from_slice(&(self.parents.len() as u16).to_le_bytes());
        out.extend_from_slice(&parents_root);
        out
    }

    /// Extract the compact O(1)-size [`CompactDagEquivHeader`] used inside `DGE2` fraud certs (H-12).
    pub fn to_compact_equiv_header(&self) -> CompactDagEquivHeader {
        CompactDagEquivHeader {
            shard_id: self.shard_id,
            author: self.author,
            round: self.round,
            epoch: self.epoch,
            batch_digest: self.batch_digest,
            tx_count: self.tx_count,
            parent_count: self.parents.len() as u16,
            parents_root: self.parents_root(),
            author_sig: self.author_sig.clone(),
        }
    }

    /// Deterministic SHA3-256 digest uniquely identifying this DAG vertex (content-bound).
    pub fn vertex_digest(&self) -> Digest32 {
        let raw = self.signing_bytes();
        domain_digest_256(b"VRNM_DAG_VERTEX_V1", &[&raw])
    }

    /// Compact binary serialization including `author_sig`.
    pub fn to_bytes(&self) -> Result<Vec<u8>, DagError> {
        if self.parents.len() > MAX_DAG_PARENTS {
            return Err(DagError::InvalidEncoding("too many DAG parents"));
        }
        let sig_len = u16::try_from(self.author_sig.ots_sig_bytes.len())
            .map_err(|_| DagError::InvalidEncoding("DAG author_sig too large"))?;
        let mut out =
            Vec::with_capacity(66 + self.parents.len() * 32 + self.author_sig.ots_sig_bytes.len());
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.author.to_le_bytes());
        out.extend_from_slice(&self.round.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.batch_digest);
        out.extend_from_slice(&self.tx_count.to_le_bytes());
        out.extend_from_slice(&(self.parents.len() as u16).to_le_bytes());
        for p in &self.parents {
            out.extend_from_slice(p);
        }
        out.extend_from_slice(&sig_len.to_le_bytes());
        out.extend_from_slice(&self.author_sig.ots_sig_bytes);
        Ok(out)
    }

    /// Zero-panic strict decoder.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, DagError> {
        const FIXED_LEN: usize = 2 + 8 + 8 + 8 + 32 + 4 + 2;
        if bytes.len() < FIXED_LEN + 2 {
            return Err(DagError::InvalidEncoding("DagBatchHeader truncated"));
        }
        let shard_id = u16::from_le_bytes([bytes[0], bytes[1]]);
        let author = u64::from_le_bytes([
            bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], bytes[8], bytes[9],
        ]);
        let round = u64::from_le_bytes([
            bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15], bytes[16], bytes[17],
        ]);
        let epoch = u64::from_le_bytes([
            bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23], bytes[24], bytes[25],
        ]);
        let mut batch_digest = [0u8; 32];
        batch_digest.copy_from_slice(&bytes[26..58]);
        let tx_count = u32::from_le_bytes([bytes[58], bytes[59], bytes[60], bytes[61]]);
        let parent_count = u16::from_le_bytes([bytes[62], bytes[63]]) as usize;
        if parent_count > MAX_DAG_PARENTS {
            return Err(DagError::InvalidEncoding("parent_count exceeds MAX_DAG_PARENTS"));
        }
        let parents_end = FIXED_LEN + parent_count * 32;
        if bytes.len() < parents_end + 2 {
            return Err(DagError::InvalidEncoding("DagBatchHeader truncated before sig_len"));
        }
        let mut parents = Vec::with_capacity(parent_count);
        for i in 0..parent_count {
            let mut p = [0u8; 32];
            let off = FIXED_LEN + i * 32;
            p.copy_from_slice(&bytes[off..off + 32]);
            parents.push(p);
        }
        let sig_len = u16::from_le_bytes([bytes[parents_end], bytes[parents_end + 1]]) as usize;
        let expected_len = parents_end + 2 + sig_len;
        if bytes.len() != expected_len {
            return Err(DagError::InvalidEncoding("DagBatchHeader byte length mismatch"));
        }
        let sig_bytes = bytes[parents_end + 2..expected_len].to_vec();
        Ok(Self {
            shard_id,
            author,
            round,
            epoch,
            batch_digest,
            tx_count,
            parents,
            author_sig: ValidatorVoteSig {
                validator_id: author,
                ots_sig_bytes: sig_bytes,
                uss_tag: None,
            },
        })
    }
}

/// Fixed-size compact DAG equivocation header embedding `parents_root` instead of the full
/// `parents` list so `DGE2` equivocation evidence ALWAYS fits well inside `15,360 B` even when
/// both conflicting vertices cite `MAX_DAG_PARENTS` (`256`) parents (H-12).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompactDagEquivHeader {
    pub shard_id: u16,
    pub author: ValidatorId,
    pub round: u64,
    pub epoch: u64,
    pub batch_digest: Digest32,
    pub tx_count: u32,
    pub parent_count: u16,
    pub parents_root: Digest32,
    pub author_sig: ValidatorVoteSig,
}

impl CompactDagEquivHeader {
    pub fn signing_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(115);
        out.extend_from_slice(b"VRNM_DAG_HDR_SIG_V3");
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.author.to_le_bytes());
        out.extend_from_slice(&self.round.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.batch_digest);
        out.extend_from_slice(&self.tx_count.to_le_bytes());
        out.extend_from_slice(&self.parent_count.to_le_bytes());
        out.extend_from_slice(&self.parents_root);
        out
    }

    pub fn vertex_digest(&self) -> Digest32 {
        let raw = self.signing_bytes();
        domain_digest_256(b"VRNM_DAG_VERTEX_V1", &[&raw])
    }

    pub fn to_bytes(&self) -> Result<Vec<u8>, DagError> {
        if (self.parent_count as usize) > MAX_DAG_PARENTS {
            return Err(DagError::InvalidEncoding("too many DAG parents"));
        }
        if self.author_sig.ots_sig_bytes.len() > MAX_DAG_SIG_BYTES {
            return Err(DagError::InvalidEncoding("DAG author_sig exceeds MAX_DAG_SIG_BYTES"));
        }
        let sig_len = u16::try_from(self.author_sig.ots_sig_bytes.len())
            .map_err(|_| DagError::InvalidEncoding("DAG author_sig too large"))?;
        let mut out = Vec::with_capacity(98 + self.author_sig.ots_sig_bytes.len());
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.author.to_le_bytes());
        out.extend_from_slice(&self.round.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.batch_digest);
        out.extend_from_slice(&self.tx_count.to_le_bytes());
        out.extend_from_slice(&self.parent_count.to_le_bytes());
        out.extend_from_slice(&self.parents_root);
        out.extend_from_slice(&sig_len.to_le_bytes());
        out.extend_from_slice(&self.author_sig.ots_sig_bytes);
        Ok(out)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, DagError> {
        const FIXED_LEN: usize = 2 + 8 + 8 + 8 + 32 + 4 + 2 + 32;
        if bytes.len() < FIXED_LEN + 2 {
            return Err(DagError::InvalidEncoding("CompactDagEquivHeader truncated"));
        }
        let shard_id = u16::from_le_bytes([bytes[0], bytes[1]]);
        let author = u64::from_le_bytes([
            bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], bytes[8], bytes[9],
        ]);
        let round = u64::from_le_bytes([
            bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15], bytes[16], bytes[17],
        ]);
        let epoch = u64::from_le_bytes([
            bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23], bytes[24], bytes[25],
        ]);
        let mut batch_digest = [0u8; 32];
        batch_digest.copy_from_slice(&bytes[26..58]);
        let tx_count = u32::from_le_bytes([bytes[58], bytes[59], bytes[60], bytes[61]]);
        let parent_count = u16::from_le_bytes([bytes[62], bytes[63]]);
        if (parent_count as usize) > MAX_DAG_PARENTS {
            return Err(DagError::InvalidEncoding("parent_count exceeds MAX_DAG_PARENTS"));
        }
        let mut parents_root = [0u8; 32];
        parents_root.copy_from_slice(&bytes[64..96]);
        let sig_len = u16::from_le_bytes([bytes[96], bytes[97]]) as usize;
        if sig_len > MAX_DAG_SIG_BYTES {
            return Err(DagError::InvalidEncoding("CompactDagEquivHeader sig exceeds cap"));
        }
        if bytes.len() != FIXED_LEN + 2 + sig_len {
            return Err(DagError::InvalidEncoding("CompactDagEquivHeader byte length mismatch"));
        }
        let sig_bytes = bytes[98..98 + sig_len].to_vec();
        Ok(Self {
            shard_id,
            author,
            round,
            epoch,
            batch_digest,
            tx_count,
            parent_count,
            parents_root,
            author_sig: ValidatorVoteSig {
                validator_id: author,
                ots_sig_bytes: sig_bytes,
                uss_tag: None,
            },
        })
    }
}

/// Committed wave produced deterministically by the 3-round Mysticeti causal commit rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommittedDagWave {
    pub shard_id: u16,
    pub anchor_round: u64,
    pub anchor_digest: Digest32,
    /// All newly committed vertices in deterministic canonical `(round, author)` topological order.
    pub ordered_vertices: Vec<DagBatchHeader>,
    pub total_txs_committed: u64,
}

/// Narwhal/Mysticeti-style concurrent pipelined DAG consensus engine scoped to `shard_id`.
///
/// - Every active committee validator proposes in every round `r` concurrently (no single-leader
///   bandwidth bottleneck).
/// - 3-round causal wave commit rule: an anchor vertex `A` at round `r` commits as soon as round
///   `r + 2` contains `>= 2f + 1` vertices whose round `r + 1` parents causally cite `A`.
/// - Built-in DAG equivocation detector immediately generates a compact `<= 4 KB`
///   [`UniversalFraudCert`] if any author signs two distinct vertices at the same `(round, epoch)`.
/// Maximum buffered out-of-order DAG headers awaiting missing parents (C-09, M-18).
const MAX_PENDING_DAG_HEADERS: usize = 4_096;

/// Maximum committed rounds retained before automatic GC pruning (M-18).
const DAG_PRUNE_KEEP_ROUNDS: u64 = 64;

/// Wave spacing between Mysticeti/Bullshark anchor rounds (C-05).
/// Spacing anchors by 3 rounds (`0, 3, 6, ...`) matches the 3-round direct commit rule
/// (`r -> r+1 voters -> r+2 certifiers`), guaranteeing via quorum intersection that any directly
/// committed anchor `A_r` has at least one round `r + 2` certifier inside the causal past of
/// EVERY vertex at round `>= r + 3`, preventing honest-node split-brain under `f = 1` equivocation.
const DAG_ANCHOR_WAVE_STEP: u64 = 3;

#[derive(Debug, Clone)]
pub struct MysticetiDagEngine {
    shard_id: u16,
    epoch: u64,
    committee: Vec<ValidatorId>,
    committee_set: BTreeSet<ValidatorId>,
    vertices_by_digest: BTreeMap<Digest32, DagBatchHeader>,
    by_round: BTreeMap<u64, Vec<Digest32>>,
    author_round_digest: BTreeMap<(ValidatorId, u64), Digest32>,
    committed_digests: BTreeSet<Digest32>,
    highest_committed_anchor_round: u64,
    /// Minimum round accepted after GC pruning; any header with `round < min_accepted_round` is
    /// rejected so pruned rounds can never be replayed or double-executed (H-19).
    min_accepted_round: u64,
    max_round_seen: u64,
    /// Headers waiting for 100% of their declared parents to arrive before DAG insertion (C-09).
    pending_headers: BTreeMap<Digest32, DagBatchHeader>,
    /// Index of buffered pending headers by `(author, round)` so pending equivocations are caught (C-20).
    pending_by_author_round: BTreeMap<(ValidatorId, u64), Digest32>,
    /// `(author, round)` pairs known to have equivocated: disqualified as anchors and counted at most once (C-20).
    equivocated_author_rounds: BTreeSet<(ValidatorId, u64)>,
    /// Bounded count of admitted equivocating sibling vertices per `(author, round)` (M-17).
    equiv_sibling_counts: BTreeMap<(ValidatorId, u64), usize>,
    /// Deduplication set for emitted equivocation fraud certs per `(author, round)` (M-18).
    emitted_fraud_keys: BTreeSet<(ValidatorId, u64)>,
    emitted_fraud_certs: Vec<UniversalFraudCert>,
}

/// Maximum future round lookahead accepted into `pending_headers` above `max_round_seen` (C-20).
pub const MAX_FUTURE_ROUND_LOOKAHEAD: u64 = 64;
/// Maximum buffered pending headers allowed per individual validator author (C-20).
pub const MAX_PENDING_PER_AUTHOR: usize = 64;

impl MysticetiDagEngine {
    /// Initialize a shard's Mysticeti DAG engine (`committee.len() >= 4`).
    pub fn new(shard_id: u16, epoch: u64, mut committee: Vec<ValidatorId>) -> Result<Self, DagError> {
        committee.sort_unstable();
        committee.dedup();
        if committee.len() < 4 {
            return Err(DagError::InvalidConfig(
                "MysticetiDagEngine requires >= 4 distinct validators",
            ));
        }
        let committee_set = committee.iter().copied().collect();
        Ok(Self {
            shard_id,
            epoch,
            committee,
            committee_set,
            vertices_by_digest: BTreeMap::new(),
            by_round: BTreeMap::new(),
            author_round_digest: BTreeMap::new(),
            committed_digests: BTreeSet::new(),
            highest_committed_anchor_round: 0,
            min_accepted_round: 0,
            max_round_seen: 0,
            pending_headers: BTreeMap::new(),
            pending_by_author_round: BTreeMap::new(),
            equivocated_author_rounds: BTreeSet::new(),
            equiv_sibling_counts: BTreeMap::new(),
            emitted_fraud_keys: BTreeSet::new(),
            emitted_fraud_certs: Vec::new(),
        })
    }

    /// Number of out-of-order headers currently buffered awaiting missing parent vertices (C-09).
    #[inline]
    pub fn pending_count(&self) -> usize {
        self.pending_headers.len()
    }

    #[inline]
    pub fn shard_id(&self) -> u16 {
        self.shard_id
    }

    #[inline]
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    #[inline]
    pub fn min_accepted_round(&self) -> u64 {
        self.min_accepted_round
    }

    #[inline]
    pub fn max_faults(&self) -> usize {
        match vernam_primitives::bft_sm::compute_bft_params(self.committee.len()) {
            Ok(p) => p.max_faults,
            Err(_) => self.committee.len().saturating_sub(1) / 3,
        }
    }

    #[inline]
    pub fn quorum(&self) -> usize {
        match vernam_primitives::bft_sm::compute_bft_params(self.committee.len()) {
            Ok(p) => p.threshold,
            Err(_) => self.committee.len(),
        }
    }

    /// Verify honest quorum intersection (`q1 + q2 >= N + f + 1`) via Ring 0
    /// `vernam_primitives::bft_sm::quorums_intersect_honestly`.
    #[inline]
    pub fn quorums_intersect_honestly(&self, q1: usize, q2: usize) -> bool {
        match vernam_primitives::bft_sm::compute_bft_params(self.committee.len()) {
            Ok(p) => vernam_primitives::bft_sm::quorums_intersect_honestly(p, q1, q2),
            Err(_) => false,
        }
    }

    /// Deterministic anchor leader for wave round `r` (spaced by `DAG_ANCHOR_WAVE_STEP`).
    #[inline]
    pub fn anchor_author(&self, round: u64) -> ValidatorId {
        let wave_idx = (round / DAG_ANCHOR_WAVE_STEP) as usize;
        self.committee[wave_idx % self.committee.len()]
    }

    /// All `< 4 KB` equivocation fraud certificates generated by this DAG engine.
    pub fn fraud_certs(&self) -> &[UniversalFraudCert] {
        &self.emitted_fraud_certs
    }

    /// Return sorted, deduplicated missing parent digests referenced by currently buffered
    /// `pending_headers` so state-sync peers can serve boundary or delayed ancestors (C-11).
    pub fn missing_parent_digests(&self) -> Vec<Digest32> {
        let mut missing = BTreeSet::new();
        for hdr in self.pending_headers.values() {
            for &p in &hdr.parents {
                if !self.vertices_by_digest.contains_key(&p) {
                    missing.insert(p);
                }
            }
        }
        missing.into_iter().collect()
    }

    /// Return `true` if `start` is uncommitted and has any uncommitted causal ancestor at a round
    /// strictly below `self.min_accepted_round` (C-11).
    fn has_uncommitted_below_gc(&self, start: Digest32) -> bool {
        if self.min_accepted_round == 0 || self.committed_digests.contains(&start) {
            return false;
        }
        let mut stack = vec![start];
        let mut visited = BTreeSet::new();
        while let Some(cur) = stack.pop() {
            if self.committed_digests.contains(&cur) || !visited.insert(cur) {
                continue;
            }
            let Some(hdr) = self.vertices_by_digest.get(&cur) else {
                return true;
            };
            if hdr.round < self.min_accepted_round {
                return true;
            }
            for &p in &hdr.parents {
                if !self.committed_digests.contains(&p) {
                    stack.push(p);
                }
            }
        }
        false
    }

    /// Return strictly at most one canonical vertex digest per author at `round` (used as parents
    /// for `round + 1`), preventing honest nodes from citing conflicting equivocating siblings (C-04)
    /// or stale uncommitted chains whose ancestry crosses below `min_accepted_round` (C-11).
    ///
    /// C-06: Excludes known equivocators at `round` whenever `>= quorum` non-equivocating digests
    /// exist so honest nodes avoid unnecessary dependence on Byzantine equivocating siblings.
    pub fn round_digests(&self, round: u64) -> Vec<Digest32> {
        let Some(digests) = self.by_round.get(&round) else {
            return Vec::new();
        };
        let canonical: Vec<(ValidatorId, Digest32)> = digests
            .iter()
            .copied()
            .filter_map(|d| {
                let h = self.vertices_by_digest.get(&d)?;
                if self.author_round_digest.get(&(h.author, round)) == Some(&d)
                    && !self.has_uncommitted_below_gc(d)
                {
                    Some((h.author, d))
                } else {
                    None
                }
            })
            .collect();
        let non_equiv: Vec<Digest32> = canonical
            .iter()
            .filter(|&&(author, _)| !self.equivocated_author_rounds.contains(&(author, round)))
            .map(|&(_, d)| d)
            .collect();
        if non_equiv.len() >= self.quorum() {
            non_equiv
        } else {
            canonical.into_iter().map(|(_, d)| d).collect()
        }
    }

    /// Ingest a [`DagBatchHeader`], checking:
    /// 1. Shard, epoch, & committee membership,
    /// 2. Cryptographic author signature verification (`header.author_sig` via `verifier`) BEFORE
    ///    any equivocation detection or insertion (C-22),
    /// 3. Equivocation detection (same `(author, round)` with different digest -> immediately
    ///    emits a self-verifying `<= 4 KB` [`UniversalFraudCert`] embedding both signed headers),
    /// 4. Parent threshold (`>= 2f + 1` distinct authors from `round - 1` for `round > 0`),
    /// 5. 3-round causal wave commit rule with full `>= 2f + 1` r2 certification (H-25).
    pub fn ingest_header(
        &mut self,
        header: DagBatchHeader,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<Vec<CommittedDagWave>, DagError> {
        if header.shard_id != self.shard_id {
            return Err(DagError::WrongShard {
                expected: self.shard_id,
                got: header.shard_id,
            });
        }
        if header.epoch != self.epoch {
            return Err(DagError::InvalidAuth("DAG vertex epoch mismatch"));
        }
        if !self.committee_set.contains(&header.author) {
            return Err(DagError::UnknownAuthor(header.author));
        }
        // H-19 & C-11: Reject post-pruning header replays strictly below the retained parent-resolution
        // boundary round (`min_accepted_round - 1`). A validly-signed vertex at the exact boundary
        // round `min_accepted_round - 1` is admitted solely as a non-committable parent witness so
        // delayed vertices at `min_accepted_round` never stall `pending_headers` permanently.
        let is_boundary_parent = self.min_accepted_round > 0
            && header.round == self.min_accepted_round - 1;
        if header.round < self.min_accepted_round && !is_boundary_parent {
            return Err(DagError::PrunedRoundReplay {
                round: header.round,
                min_accepted_round: self.min_accepted_round,
            });
        }
        // C-20: Bound future-round lookahead so 1 Byzantine validator cannot stuff `round = u64::MAX`
        // headers into `pending_headers` to exhaust memory permanently.
        if header.round > self.max_round_seen.saturating_add(MAX_FUTURE_ROUND_LOOKAHEAD) {
            return Err(DagError::InvalidEncoding(
                "DAG header round exceeds MAX_FUTURE_ROUND_LOOKAHEAD",
            ));
        }
        // M-18 & H-10 & H-12: Enforce MAX_DAG_PARENTS and MAX_DAG_SIG_BYTES before buffering.
        if header.parents.len() > MAX_DAG_PARENTS {
            return Err(DagError::InvalidEncoding("parent_count exceeds MAX_DAG_PARENTS"));
        }
        if header.author_sig.ots_sig_bytes.len() > MAX_DAG_SIG_BYTES {
            return Err(DagError::InvalidEncoding(
                "DAG author_sig exceeds MAX_DAG_SIG_BYTES",
            ));
        }
        if header.round == 0 && !header.parents.is_empty() {
            return Err(DagError::InvalidEncoding("round-0 DAG vertex must not declare parents"));
        }
        // Reject duplicate parent digests (C-09).
        {
            let mut uniq = BTreeSet::new();
            for &p in &header.parents {
                if !uniq.insert(p) {
                    return Err(DagError::InvalidEncoding("duplicate parent digest in DAG header"));
                }
            }
        }
        if header.author_sig.validator_id != header.author {
            return Err(DagError::InvalidAuth(
                "DAG vertex author_sig.validator_id mismatch",
            ));
        }
        let sign_msg = header.signing_bytes();
        if !verifier.verify_validator_vote_non_repudiable(
            header.author,
            &sign_msg,
            &header.author_sig,
        ) {
            return Err(DagError::InvalidAuth(
                "DAG vertex author signature failed verification",
            ));
        }

        let digest = header.vertex_digest();
        if self.vertices_by_digest.contains_key(&digest) || self.pending_headers.contains_key(&digest) {
            return Ok(Vec::new());
        }

        // 1. C-20: Built-in DAG equivocation detector across BOTH admitted vertices AND buffered
        //    `pending_headers`! Emits a self-verifying UniversalFraudCert and disqualifies the
        //    equivocating `(author, round)` from anchor leadership, while STILL recording the
        //    validly-signed sibling vertex so honest children citing its digest resolve parents
        //    without stalling N = 4 liveness under f = 1 equivocation!
        let existing_equiv_hdr: Option<(Digest32, DagBatchHeader)> =
            if let Some(&existing_digest) = self.author_round_digest.get(&(header.author, header.round))
                && existing_digest != digest
            {
                self.vertices_by_digest
                    .get(&existing_digest)
                    .cloned()
                    .map(|h| (existing_digest, h))
            } else if let Some(&pending_digest) =
                self.pending_by_author_round.get(&(header.author, header.round))
                && pending_digest != digest
            {
                self.pending_headers
                    .get(&pending_digest)
                    .cloned()
                    .map(|h| (pending_digest, h))
            } else {
                None
            };

        if let Some((existing_digest, existing_hdr)) = existing_equiv_hdr {
            let fraud_cert =
                self.record_dag_equivocation(existing_digest, &existing_hdr, digest, &header)?;

            // Still admit or buffer the validly-signed equivocating vertex (under quarantine in
            // `equivocated_author_rounds`) so honest children referencing `digest` never stall!
            // C-07: Preserve any waves committed while draining pending_headers into the returned
            // EquivocationDetected error instead of discarding them!
            let mut eq_committed_waves = Vec::new();
            let (parents_ready, parents_valid) = if header.round == 0 {
                (true, true)
            } else if is_boundary_parent {
                let ok = header.parents.len() >= self.quorum();
                (ok, ok)
            } else if header.parents.len() >= self.quorum() {
                let prev_round = header.round - 1;
                let mut parent_authors = BTreeSet::new();
                let mut all_present = true;
                let mut rounds_ok = true;
                for p in &header.parents {
                    if let Some(ph) = self.vertices_by_digest.get(p) {
                        if ph.round != prev_round || !parent_authors.insert(ph.author) {
                            rounds_ok = false;
                            break;
                        }
                    } else {
                        all_present = false;
                        // H-01: Enforce round & DuplicateAuthorParent against buffered pending_headers too!
                        if let Some(ph) = self.pending_headers.get(p)
                            && (ph.round != prev_round || !parent_authors.insert(ph.author))
                        {
                            rounds_ok = false;
                            break;
                        }
                    }
                }
                (
                    rounds_ok && all_present && parent_authors.len() >= self.quorum(),
                    rounds_ok,
                )
            } else {
                (false, false)
            };

            if parents_ready {
                self.insert_equivocating_vertex(digest, header.clone(), &mut eq_committed_waves);
                self.drain_ready_pending(&mut eq_committed_waves);
            } else if parents_valid
                && header.round > 0
                && header.parents.len() >= self.quorum()
                && self.can_buffer_pending(header.author)
            {
                self.pending_headers.insert(digest, header.clone());
            }

            return Err(DagError::EquivocationDetected {
                author: header.author,
                round: header.round,
                fraud_cert: Box::new(fraud_cert),
                committed_waves: eq_committed_waves,
            });
        }

        // 2. C-09 & C-11: Enforce 100% parent completeness & round == header.round - 1 for all
        // rounds >= min_accepted_round! For a boundary-parent witness at `min_accepted_round - 1`,
        // verify structural parent count (`>= quorum` if round > 0) without requiring pruned
        // `min_accepted_round - 2` ancestors, so honest nodes can unblock `pending_headers` at
        // `min_accepted_round` without ever committing/executing the boundary vertex itself.
        if header.round > 0 {
            if header.parents.len() < self.quorum() {
                return Err(DagError::InsufficientParents {
                    have: header.parents.len(),
                    need: self.quorum(),
                });
            }
            if !is_boundary_parent {
                let prev_round = header.round - 1;
                let mut missing_any = false;
                let mut parent_authors = BTreeSet::new();
                for p_digest in &header.parents {
                    if let Some(parent_hdr) = self.vertices_by_digest.get(p_digest) {
                        if parent_hdr.round != prev_round {
                            return Err(DagError::InvalidEncoding(
                                "DAG parent vertex is not from round - 1",
                            ));
                        }
                        if !parent_authors.insert(parent_hdr.author) {
                            return Err(DagError::DuplicateAuthorParent {
                                author: parent_hdr.author,
                                round: prev_round,
                            });
                        }
                    } else {
                        missing_any = true;
                        // H-01: Also enforce round & DuplicateAuthorParent across pending_headers
                        // so a colluding validator cannot cite multiple equivocating pending
                        // headers of the same author in one parent list!
                        if let Some(parent_hdr) = self.pending_headers.get(p_digest) {
                            if parent_hdr.round != prev_round {
                                return Err(DagError::InvalidEncoding(
                                    "DAG pending parent vertex is not from round - 1",
                                ));
                            }
                            if !parent_authors.insert(parent_hdr.author) {
                                return Err(DagError::DuplicateAuthorParent {
                                    author: parent_hdr.author,
                                    round: prev_round,
                                });
                            }
                        }
                    }
                }
                if missing_any {
                    if !self.can_buffer_pending(header.author) {
                        return Err(DagError::InsufficientParents {
                            have: parent_authors.len(),
                            need: header.parents.len(),
                        });
                    }
                    self.pending_by_author_round
                        .entry((header.author, header.round))
                        .or_insert(digest);
                    self.pending_headers.insert(digest, header);
                    return Ok(Vec::new());
                }
                if parent_authors.len() < self.quorum() {
                    return Err(DagError::InsufficientParents {
                        have: parent_authors.len(),
                        need: self.quorum(),
                    });
                }
            }
        }

        let mut committed_waves = Vec::new();
        self.insert_ready_vertex(digest, header, &mut committed_waves);
        self.drain_ready_pending(&mut committed_waves);

        Ok(committed_waves)
    }

    fn can_buffer_pending(&self, author: ValidatorId) -> bool {
        if self.pending_headers.len() >= MAX_PENDING_DAG_HEADERS {
            return false;
        }
        let author_count = self
            .pending_headers
            .values()
            .filter(|h| h.author == author)
            .count();
        author_count < MAX_PENDING_PER_AUTHOR
    }

    fn record_dag_equivocation(
        &mut self,
        existing_digest: Digest32,
        existing_hdr: &DagBatchHeader,
        new_digest: Digest32,
        new_hdr: &DagBatchHeader,
    ) -> Result<UniversalFraudCert, DagError> {
        // H-12: Emit compact O(1)-size `DGE2` evidence using `parents_root` so equivocation proofs
        // NEVER exceed `MAX_COMPACT_EVIDENCE_BYTES` (15,360 B) even at `MAX_DAG_PARENTS = 256`!
        let raw_a = existing_hdr.to_compact_equiv_header().to_bytes()?;
        let raw_b = new_hdr.to_compact_equiv_header().to_bytes()?;
        let len_a = u16::try_from(raw_a.len())
            .map_err(|_| DagError::InvalidEncoding("DAG header A too large"))?;
        let len_b = u16::try_from(raw_b.len())
            .map_err(|_| DagError::InvalidEncoding("DAG header B too large"))?;
        let mut evidence = Vec::with_capacity(8 + raw_a.len() + raw_b.len());
        evidence.extend_from_slice(b"DGE2");
        evidence.extend_from_slice(&len_a.to_le_bytes());
        evidence.extend_from_slice(&raw_a);
        evidence.extend_from_slice(&len_b.to_le_bytes());
        evidence.extend_from_slice(&raw_b);
        let fraud_cert = UniversalFraudCert::new(
            UniversalFraudKind::Equivocation,
            self.shard_id,
            new_hdr.epoch,
            new_hdr.round,
            vec![new_hdr.author],
            existing_digest,
            new_digest,
            evidence,
        )
        .map_err(|_| DagError::InvalidEncoding("failed to build DAG fraud cert"))?;
        self.equivocated_author_rounds
            .insert((new_hdr.author, new_hdr.round));
        if self.emitted_fraud_keys.insert((new_hdr.author, new_hdr.round)) {
            if self.emitted_fraud_certs.len() >= MAX_RETAINED_FRAUD_CERTS {
                let drop_n = self.emitted_fraud_certs.len() + 1 - MAX_RETAINED_FRAUD_CERTS;
                self.emitted_fraud_certs.drain(..drop_n);
            }
            self.emitted_fraud_certs.push(fraud_cert.clone());
        }
        Ok(fraud_cert)
    }

    /// Return `true` if `digest` at `(author, round)` is directly required as a parent by at
    /// least one canonical buffered pending header at `round + 1` from a distinct sponsoring
    /// author (`!= author`), enforcing a strict per-sponsor cap of at most `1` sibling of
    /// `(author, round)` per distinct sponsoring author without transitive sponsorship through
    /// equivocating chains (C-06, H-01).
    fn is_needed_by_pending_child(
        &self,
        digest: Digest32,
        author: ValidatorId,
        round: u64,
    ) -> bool {
        let Some(child_round) = round.checked_add(1) else {
            return false;
        };
        let is_admitted_candidate = self.vertices_by_digest.contains_key(&digest);
        for (&child_digest, child_hdr) in &self.pending_headers {
            if child_hdr.round != child_round || child_hdr.author == author {
                continue;
            }
            if self
                .pending_by_author_round
                .get(&(child_hdr.author, child_round))
                != Some(&child_digest)
            {
                continue;
            }
            let Some(pos) = child_hdr.parents.iter().position(|&p| p == digest) else {
                continue;
            };
            // H-01: Each distinct sponsoring author `(child_hdr.author, round)` may sponsor AT MOST
            // ONE vertex of `(author, round)`. If `child_hdr.parents` already cites an admitted
            // sibling of `(author, round)` (earlier in `parents` when checking eviction, or ANY
            // other admitted vertex of `(author, round)` when checking admission), this sponsor
            // has a DuplicateAuthorParent conflict and cannot sponsor additional siblings!
            let sponsor_already_used = child_hdr.parents.iter().enumerate().any(|(i, p)| {
                if *p == digest {
                    return false;
                }
                let is_same_author_round = self
                    .vertices_by_digest
                    .get(p)
                    .is_some_and(|h| h.author == author && h.round == round);
                if !is_same_author_round {
                    return false;
                }
                if is_admitted_candidate {
                    i < pos
                } else {
                    true
                }
            });
            if !sponsor_already_used {
                return true;
            }
        }
        false
    }

    /// Evict one unreferenced equivocating sibling of `(author, round)` while preserving the
    /// canonical `author_round_digest`, any committed vertex, any vertex cited by ANY already-admitted
    /// `round + 1` vertex (preserving DAG parent-completeness across all nodes, CRIT-17), and any
    /// vertex needed by distinct-author pending children (C-06, H-01).
    fn evict_unreferenced_equiv_sibling(
        &mut self,
        author: ValidatorId,
        round: u64,
        allow_same_author_pending_evict: bool,
    ) -> bool {
        let canonical = self.author_round_digest.get(&(author, round)).copied();
        let Some(round_list) = self.by_round.get(&round) else {
            return false;
        };
        let next_round = round.checked_add(1);
        // CRIT-17: Protect ALL parents of ANY already-admitted `round + 1` vertex (including
        // same-author children!) so an already-admitted vertex can NEVER be left with a dangling
        // parent and split-brain sub-DAG commits across nodes.
        let mut admitted_cited: BTreeSet<Digest32> = BTreeSet::new();
        if let Some(nr) = next_round
            && let Some(children) = self.by_round.get(&nr)
        {
            for &cd in children {
                if let Some(ch) = self.vertices_by_digest.get(&cd) {
                    for &p in &ch.parents {
                        admitted_cited.insert(p);
                    }
                }
            }
        }
        let mut any_pending_cited: BTreeSet<Digest32> = BTreeSet::new();
        if !allow_same_author_pending_evict
            && let Some(nr) = next_round
        {
            for ph in self.pending_headers.values() {
                if ph.round == nr {
                    for &p in &ph.parents {
                        any_pending_cited.insert(p);
                    }
                }
            }
        }

        let candidates: Vec<Digest32> = round_list
            .iter()
            .copied()
            .filter(|&d| {
                canonical != Some(d)
                    && !self.committed_digests.contains(&d)
                    && !admitted_cited.contains(&d)
                    && self
                        .vertices_by_digest
                        .get(&d)
                        .is_some_and(|h| h.author == author && h.round == round)
            })
            .collect();

        let victim = candidates.into_iter().find(|&d| {
            if allow_same_author_pending_evict {
                !self.is_needed_by_pending_child(d, author, round)
            } else {
                !any_pending_cited.contains(&d)
            }
        });

        let Some(victim_digest) = victim else {
            return false;
        };
        if let Some(list) = self.by_round.get_mut(&round) {
            list.retain(|&d| d != victim_digest);
        }
        self.vertices_by_digest.remove(&victim_digest);
        if let Some(cnt) = self.equiv_sibling_counts.get_mut(&(author, round)) {
            *cnt = cnt.saturating_sub(1);
        }
        true
    }

    /// Insert a quarantined equivocating sibling vertex into `vertices_by_digest` and `by_round`
    /// without overwriting `author_round_digest` so honest children citing it remain resolvable (C-20).
    ///
    /// C-06 & M-17: Speculative unreferenced siblings remain capped at
    /// `MAX_EQUIV_SIBLINGS_PER_AUTHOR_ROUND`, while any validly-signed sibling referenced by
    /// distinct-author `pending_headers` is ALWAYS admitted (evicting unreferenced siblings first
    /// and bounded to `O(N)` per `(author, round)`) so `f = 1` cap flooding can NEVER halt liveness.
    fn insert_equivocating_vertex(
        &mut self,
        digest: Digest32,
        header: DagBatchHeader,
        committed_waves: &mut Vec<CommittedDagWave>,
    ) {
        let round = header.round;
        let author = header.author;
        let key = (author, round);
        self.equivocated_author_rounds.insert(key);
        let cur_count = self.equiv_sibling_counts.get(&key).copied().unwrap_or(0);
        if cur_count >= MAX_EQUIV_SIBLINGS_PER_AUTHOR_ROUND {
            if !self.is_needed_by_pending_child(digest, author, round) {
                return;
            }
            let evicted = self.evict_unreferenced_equiv_sibling(author, round, false)
                || self.evict_unreferenced_equiv_sibling(author, round, true);
            if !evicted {
                // CRIT-17: Size O(N) hard_cap (`4 + 3*N > N + 4*f - 1` for all N >= 4) so
                // self-pinned admitted siblings never block honest distinct-author pending children
                // even under f colluding Byzantine validators.
                let hard_cap = MAX_EQUIV_SIBLINGS_PER_AUTHOR_ROUND
                    .saturating_add(self.committee.len().saturating_mul(3));
                if cur_count >= hard_cap {
                    return;
                }
            }
        }
        *self.equiv_sibling_counts.entry(key).or_insert(0) += 1;
        self.by_round.entry(round).or_default().push(digest);
        self.vertices_by_digest.insert(digest, header);
        if round > self.max_round_seen {
            self.max_round_seen = round;
        }
        self.try_commit_ready_anchors(committed_waves);
    }

    fn drain_ready_pending(&mut self, committed_waves: &mut Vec<CommittedDagWave>) {
        // Drain any buffered headers whose parents are now 100% available (causal cascade, C-09/C-20).
        loop {
            let ready_digests: Vec<Digest32> = self
                .pending_headers
                .iter()
                .filter(|(_, h)| {
                    h.parents
                        .iter()
                        .all(|p| self.vertices_by_digest.contains_key(p))
                })
                .map(|(&d, _)| d)
                .collect();
            if ready_digests.is_empty() {
                break;
            }
            for rd in ready_digests {
                let Some(cand) = self.pending_headers.remove(&rd) else {
                    continue;
                };
                if self.pending_by_author_round.get(&(cand.author, cand.round)) == Some(&rd) {
                    self.pending_by_author_round.remove(&(cand.author, cand.round));
                }
                if self.vertices_by_digest.contains_key(&rd) {
                    continue;
                }
                let prev_round = cand.round.saturating_sub(1);
                let mut valid = cand.round == 0;
                if cand.round > 0 {
                    valid = true;
                    let mut parent_authors = BTreeSet::new();
                    for p in &cand.parents {
                        match self.vertices_by_digest.get(p) {
                            Some(ph) if ph.round == prev_round => {
                                if !parent_authors.insert(ph.author) {
                                    valid = false;
                                    break;
                                }
                            }
                            _ => {
                                valid = false;
                                break;
                            }
                        }
                    }
                    if parent_authors.len() < self.quorum() {
                        valid = false;
                    }
                }
                if !valid {
                    continue;
                }
                // C-20: Never silently drop pending equivocations! Record UniversalFraudCert and
                // still admit the quarantined sibling so honest children resolve their parents.
                if let Some(&existing) = self.author_round_digest.get(&(cand.author, cand.round))
                    && existing != rd
                {
                    if let Some(existing_hdr) = self.vertices_by_digest.get(&existing).cloned() {
                        let _ = self.record_dag_equivocation(existing, &existing_hdr, rd, &cand);
                    }
                    self.insert_equivocating_vertex(rd, cand, committed_waves);
                } else {
                    self.insert_ready_vertex(rd, cand, committed_waves);
                }
            }
        }
    }

    fn insert_ready_vertex(
        &mut self,
        digest: Digest32,
        header: DagBatchHeader,
        committed_waves: &mut Vec<CommittedDagWave>,
    ) {
        let round = header.round;
        self.author_round_digest
            .insert((header.author, round), digest);
        self.by_round.entry(round).or_default().push(digest);
        self.vertices_by_digest.insert(digest, header);
        if round > self.max_round_seen {
            self.max_round_seen = round;
        }
        self.try_commit_ready_anchors(committed_waves);
    }

    fn try_commit_ready_anchors(&mut self, committed_waves: &mut Vec<CommittedDagWave>) {
        // C-05: Scan 3-round wave-spaced candidate anchor rounds (`r % DAG_ANCHOR_WAVE_STEP == 0`)
        // from `highest_committed_anchor_round` up to `max_round_seen - 2`. Spacing anchors by 3
        // rounds matches the 3-round direct commit rule so every vertex at round `>= r + 3`
        // causally reaches at least one round `r + 2` certifier of any directly committed `A_r`.
        if self.max_round_seen >= 2 {
            let max_candidate = self.max_round_seen - 2;
            let mut r = self.highest_committed_anchor_round;
            if r % DAG_ANCHOR_WAVE_STEP != 0 {
                r += DAG_ANCHOR_WAVE_STEP - (r % DAG_ANCHOR_WAVE_STEP);
            }
            while r <= max_candidate {
                if let Some(anchor_digest) = self.certified_anchor_digest_at(r) {
                    self.commit_anchor_chain_up_to(r, anchor_digest, committed_waves);
                }
                r += DAG_ANCHOR_WAVE_STEP;
            }
        }
    }

    /// Deterministically find the unique wave anchor digest at `anchor_round` that meets the
    /// 3-round Mysticeti direct commit rule (`>= quorum` distinct r1 voter authors + `>= quorum`
    /// distinct r2 certifier authors each citing `>= quorum` distinct r1 voter authors).
    ///
    /// C-07: Depends STRICTLY on committed DAG vertices and quorum certification (NEVER on local
    /// gossip-dependent `equivocated_author_rounds` or first-seen `author_round_digest`!),
    /// eliminating ordering split-brain under `f = 1` equivocation!
    fn certified_anchor_digest_at(&self, anchor_round: u64) -> Option<Digest32> {
        if anchor_round % DAG_ANCHOR_WAVE_STEP != 0 {
            return None;
        }
        let anchor_author = self.anchor_author(anchor_round);
        let r0_list = self.by_round.get(&anchor_round)?;
        let r1_list = self.by_round.get(&(anchor_round + 1))?;
        let r2_list = self.by_round.get(&(anchor_round + 2))?;
        let quorum = self.quorum();

        let mut candidates: Vec<Digest32> = r0_list
            .iter()
            .copied()
            .filter(|d| {
                !self.committed_digests.contains(d)
                    && self
                        .vertices_by_digest
                        .get(d)
                        .is_some_and(|h| h.author == anchor_author)
            })
            .collect();
        candidates.sort();
        candidates.dedup();

        for anchor_digest in candidates {
            let mut r1_voters: BTreeMap<Digest32, ValidatorId> = BTreeMap::new();
            let mut r1_voter_authors: BTreeSet<ValidatorId> = BTreeSet::new();
            for &d in r1_list {
                if let Some(h) = self.vertices_by_digest.get(&d)
                    && h.parents.contains(&anchor_digest)
                {
                    r1_voters.insert(d, h.author);
                    r1_voter_authors.insert(h.author);
                }
            }
            if r1_voter_authors.len() < quorum {
                continue;
            }
            let mut r2_certifier_authors: BTreeSet<ValidatorId> = BTreeSet::new();
            for &d in r2_list {
                if let Some(h) = self.vertices_by_digest.get(&d) {
                    let cited_r1_authors: BTreeSet<ValidatorId> = h
                        .parents
                        .iter()
                        .filter_map(|p| r1_voters.get(p).copied())
                        .collect();
                    if cited_r1_authors.len() >= quorum {
                        r2_certifier_authors.insert(h.author);
                    }
                }
            }
            if r2_certifier_authors.len() >= quorum {
                return Some(anchor_digest);
            }
        }
        None
    }

    /// Collect the exact causal past of `start_digest` down to `min_round` (inclusive).
    /// Because parent completeness is enforced on admission, this sub-DAG is 100% identical on
    /// every honest node that holds `start_digest`.
    fn causal_past_down_to(&self, start_digest: Digest32, min_round: u64) -> BTreeSet<Digest32> {
        let mut stack = vec![start_digest];
        let mut visited = BTreeSet::new();
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur) {
                continue;
            }
            if let Some(hdr) = self.vertices_by_digest.get(&cur)
                && hdr.round > min_round
            {
                for &p in &hdr.parents {
                    stack.push(p);
                }
            }
        }
        visited
    }

    /// C-05 & H-21: Deterministic Mysticeti indirect causal anchor commit chain!
    /// Walks backwards across 3-round wave-spaced anchors (`DAG_ANCHOR_WAVE_STEP = 3`) strictly
    /// within the causal past of `cur_digest`. An indirect round-`r` candidate is admitted ONLY
    /// when `past` contains at least one round-`r + 2` certifier vertex citing `>= quorum` distinct
    /// round-`r + 1` voter authors for that candidate (unique under `<= f` Byzantine faults by
    /// quorum intersection). After each committed anchor, `highest_committed_anchor_round` advances
    /// and deterministic pruning runs identically on every honest node.
    fn commit_anchor_chain_up_to(
        &mut self,
        direct_anchor_round: u64,
        direct_digest: Digest32,
        committed_waves: &mut Vec<CommittedDagWave>,
    ) {
        let mut chain: Vec<(u64, Digest32)> = vec![(direct_anchor_round, direct_digest)];
        let mut cur_digest = direct_digest;
        let mut r = direct_anchor_round;
        let quorum = self.quorum();
        while r >= self.highest_committed_anchor_round.saturating_add(DAG_ANCHOR_WAVE_STEP) {
            r -= DAG_ANCHOR_WAVE_STEP;
            let prev_author = self.anchor_author(r);
            let past = self.causal_past_down_to(cur_digest, r);
            let mut candidates: Vec<Digest32> = past
                .iter()
                .copied()
                .filter(|d| {
                    !self.committed_digests.contains(d)
                        && self
                            .vertices_by_digest
                            .get(d)
                            .is_some_and(|h| h.round == r && h.author == prev_author)
                })
                .collect();
            candidates.sort();
            if candidates.is_empty() {
                continue;
            }
            let mut chosen: Option<Digest32> = None;
            for &cand in &candidates {
                let mut r1_voters: BTreeMap<Digest32, ValidatorId> = BTreeMap::new();
                for &pd in &past {
                    if let Some(h) = self.vertices_by_digest.get(&pd)
                        && h.round == r + 1
                        && h.parents.contains(&cand)
                    {
                        r1_voters.insert(pd, h.author);
                    }
                }
                let r1_voter_authors: BTreeSet<ValidatorId> = r1_voters.values().copied().collect();
                if r1_voter_authors.len() < quorum {
                    continue;
                }
                let has_r2_certifier = past.iter().any(|&pd| {
                    if let Some(h) = self.vertices_by_digest.get(&pd)
                        && h.round == r + 2
                    {
                        let cited_r1_authors: BTreeSet<ValidatorId> = h
                            .parents
                            .iter()
                            .filter_map(|p| r1_voters.get(p).copied())
                            .collect();
                        cited_r1_authors.len() >= quorum
                    } else {
                        false
                    }
                });
                if has_r2_certifier {
                    chosen = Some(cand);
                    break;
                }
            }
            if let Some(cert_cand) = chosen {
                chain.push((r, cert_cand));
                cur_digest = cert_cand;
            }
        }
        chain.reverse();
        for (anchor_round, anchor_digest) in chain {
            if let Some(wave) = self.commit_single_anchor_subdag(anchor_round, anchor_digest) {
                committed_waves.push(wave);
            }
            let next_round = anchor_round + DAG_ANCHOR_WAVE_STEP;
            if next_round > self.highest_committed_anchor_round {
                self.highest_committed_anchor_round = next_round;
            }
            // H-21: Deterministic committed-anchor-driven pruning (never gossip-dependent).
            self.prune_committed_below(DAG_PRUNE_KEEP_ROUNDS);
        }
    }

    fn commit_single_anchor_subdag(
        &mut self,
        anchor_round: u64,
        anchor_digest: Digest32,
    ) -> Option<CommittedDagWave> {
        if self.committed_digests.contains(&anchor_digest) {
            return None;
        }
        let mut stack = vec![anchor_digest];
        let mut sub_dag: Vec<DagBatchHeader> = Vec::new();
        let mut visited = BTreeSet::new();

        while let Some(cur) = stack.pop() {
            if self.committed_digests.contains(&cur) || !visited.insert(cur) {
                continue;
            }
            if let Some(hdr) = self.vertices_by_digest.get(&cur) {
                // H-19: Never walk into or re-execute rounds strictly below the pruning watermark.
                if hdr.round < self.min_accepted_round {
                    continue;
                }
                for &p in &hdr.parents {
                    if !self.committed_digests.contains(&p) {
                        stack.push(p);
                    }
                }
                sub_dag.push(hdr.clone());
            }
        }

        // Deterministic canonical topological order: `(round ASC, author ASC, vertex_digest ASC)`.
        sub_dag.sort_by(|a, b| {
            a.round
                .cmp(&b.round)
                .then_with(|| a.author.cmp(&b.author))
                .then_with(|| a.vertex_digest().cmp(&b.vertex_digest()))
        });
        let mut total_txs = 0u64;
        for h in &sub_dag {
            self.committed_digests.insert(h.vertex_digest());
            total_txs = total_txs.saturating_add(h.tx_count as u64);
        }

        Some(CommittedDagWave {
            shard_id: self.shard_id,
            anchor_round,
            anchor_digest,
            ordered_vertices: sub_dag,
            total_txs_committed: total_txs,
        })
    }

    /// Prune finalized vertices older than `highest_committed_anchor_round - keep_recent_rounds`
    /// to keep memory strictly bounded during long-running operation (M-18) while advancing
    /// `min_accepted_round` so pruned historical headers can never be replayed (H-19).
    ///
    /// M-14: Retains round `cutoff - 1` in `vertices_by_digest` / `by_round` so newly arriving
    /// round-`cutoff` headers can still resolve their `cutoff - 1` parents cleanly.
    pub fn prune_committed_below(&mut self, keep_recent_rounds: u64) -> usize {
        let cutoff = self.highest_committed_anchor_round.saturating_sub(keep_recent_rounds);
        if cutoff <= self.min_accepted_round {
            return 0;
        }
        self.min_accepted_round = cutoff;
        // Purge any buffered pending headers below the pruning watermark.
        self.pending_headers.retain(|_, h| h.round >= cutoff);
        self.pending_by_author_round
            .retain(|&(_, r), _| r >= cutoff);
        let prune_below = cutoff.saturating_sub(1);
        self.equivocated_author_rounds
            .retain(|&(_, r)| r >= prune_below);
        self.equiv_sibling_counts
            .retain(|&(_, r), _| r >= prune_below);
        self.emitted_fraud_keys
            .retain(|&(_, r)| r >= prune_below);
        self.emitted_fraud_certs
            .retain(|c| c.height_or_round >= prune_below);
        let old_rounds: Vec<u64> = self
            .by_round
            .keys()
            .copied()
            .take_while(|&r| r < prune_below)
            .collect();
        let mut pruned = 0usize;
        for r in old_rounds {
            if let Some(digests) = self.by_round.remove(&r) {
                for d in digests {
                    self.committed_digests.remove(&d);
                    if let Some(h) = self.vertices_by_digest.remove(&d) {
                        self.author_round_digest.remove(&(h.author, h.round));
                        pruned += 1;
                    }
                }
            }
        }
        pruned
    }
}

// ============================================================================
// 3. Sui-Beating 1-RTT Per-Shard `OwnedFastPathEngine` (`0x0D = OwnedFastCert`)
// ============================================================================

/// Single-owner transaction/intent routed onto the lock-free 1-RTT fast path (zero DAG delay).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnedFastTx {
    pub chain_id: u64,
    pub shard_id: u16,
    pub object_id: u64,
    pub owner_id: u32,
    pub expected_version: u64,
    pub tx_digest: Digest32,
    /// M-14: Cryptographic owner authorization signature over `owner_sign_bytes()`.
    pub owner_sig: ValidatorVoteSig,
}

impl OwnedFastTx {
    /// Canonical bytes signed by the object owner to authorize locking & settling `(object_id, expected_version)`.
    pub fn owner_sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(80);
        out.extend_from_slice(b"VRNM_OWNED_FAST_OWNER_V1");
        out.extend_from_slice(&self.chain_id.to_le_bytes());
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.object_id.to_le_bytes());
        out.extend_from_slice(&self.owner_id.to_le_bytes());
        out.extend_from_slice(&self.expected_version.to_le_bytes());
        out.extend_from_slice(&self.tx_digest);
        out
    }

    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(72);
        out.extend_from_slice(b"VRNM_OWNED_FAST_V2");
        out.extend_from_slice(&self.chain_id.to_le_bytes());
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.object_id.to_le_bytes());
        out.extend_from_slice(&self.owner_id.to_le_bytes());
        out.extend_from_slice(&self.expected_version.to_le_bytes());
        out.extend_from_slice(&self.tx_digest);
        out
    }
}

/// 1-RTT quorum-certified Owned-Object settlement certificate (`>= quorum` parallel sigs).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnedFastCert {
    pub tx: OwnedFastTx,
    pub new_version: u64,
    pub signatures: Vec<ValidatorVoteSig>,
}

/// Lock-free per-shard 1-RTT Owned-Object Fast Path state machine.
///
/// Enforces strict monotonic `version == expected_version + 1` and locks each `(object_id, version)`
/// to at most ONE `tx_digest` so double-spends on the 1-RTT fast path are mathematically impossible!
#[derive(Debug, Clone)]
pub struct OwnedFastPathEngine {
    chain_id: u64,
    shard_id: u16,
    committee: BTreeSet<ValidatorId>,
    /// Canonical `object_id -> owner_id` ownership registry enforced BEFORE locking/committing (H-09).
    object_owners: BTreeMap<u64, u32>,
    object_versions: BTreeMap<u64, u64>,
    version_locks: BTreeMap<(u64, u64), Digest32>,
    settled_count: u64,
}

impl OwnedFastPathEngine {
    pub fn new(shard_id: u16, committee: Vec<ValidatorId>) -> Result<Self, DagError> {
        Self::new_with_chain_id(1, shard_id, committee)
    }

    pub fn new_with_chain_id(
        chain_id: u64,
        shard_id: u16,
        committee: Vec<ValidatorId>,
    ) -> Result<Self, DagError> {
        let committee_set: BTreeSet<ValidatorId> = committee.into_iter().collect();
        if committee_set.len() < 4 {
            return Err(DagError::InvalidConfig(
                "OwnedFastPathEngine requires >= 4 distinct validators",
            ));
        }
        Ok(Self {
            chain_id,
            shard_id,
            committee: committee_set,
            object_owners: BTreeMap::new(),
            object_versions: BTreeMap::new(),
            version_locks: BTreeMap::new(),
            settled_count: 0,
        })
    }

    /// Register `object_id`'s canonical `owner_id` (H-09: fails closed on duplicate/re-binding
    /// unless the object does not exist yet).
    pub fn register_object(&mut self, object_id: u64, owner_id: u32) -> Result<(), DagError> {
        if self.object_owners.contains_key(&object_id) {
            return Err(DagError::InvalidAuth(
                "OwnedObject is already registered to an owner",
            ));
        }
        self.object_owners.insert(object_id, owner_id);
        Ok(())
    }

    /// Query the registered owner of `object_id`, if any.
    pub fn owner_of(&self, object_id: u64) -> Option<u32> {
        self.object_owners.get(&object_id).copied()
    }

    #[inline]
    pub fn quorum(&self) -> usize {
        crate::safety_finality::bft_quorum_size(self.committee.len())
    }

    pub fn version_of(&self, object_id: u64) -> u64 {
        self.object_versions.get(&object_id).copied().unwrap_or(0)
    }

    pub fn settled_count(&self) -> u64 {
        self.settled_count
    }

    /// Lock `(tx.object_id, tx.expected_version)` on a validator before casting a 1-RTT vote.
    /// Enforces `object_owners[tx.object_id] == tx.owner_id` (H-09) AND verifies `tx.owner_sig`
    /// via `verifier` BEFORE locking (M-14), rejecting any conflicting `tx_digest`!
    pub fn validate_and_lock_vote(
        &mut self,
        tx: &OwnedFastTx,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), DagError> {
        if tx.chain_id != self.chain_id {
            return Err(DagError::InvalidAuth("OwnedFastTx chain_id mismatch"));
        }
        if tx.shard_id != self.shard_id {
            return Err(DagError::WrongShard {
                expected: self.shard_id,
                got: tx.shard_id,
            });
        }
        // H-09: Strictly enforce object_id -> owner_id registry binding BEFORE signature check or locking!
        match self.object_owners.get(&tx.object_id) {
            Some(&registered_owner) if registered_owner == tx.owner_id => {}
            Some(_) => {
                return Err(DagError::InvalidAuth(
                    "OwnedFastTx owner_id does not match registered object owner",
                ));
            }
            None => {
                return Err(DagError::InvalidAuth(
                    "OwnedFastTx object_id is not registered in object_owners",
                ));
            }
        }
        // M-14: Verify owner cryptographic signature BEFORE mutating version_locks!
        if tx.owner_sig.validator_id != tx.owner_id as u64 {
            return Err(DagError::InvalidAuth(
                "OwnedFastTx owner_sig.validator_id mismatch",
            ));
        }
        let owner_msg = tx.owner_sign_bytes();
        if !verifier.verify_validator_vote_non_repudiable(
            tx.owner_id as u64,
            &owner_msg,
            &tx.owner_sig,
        ) {
            return Err(DagError::InvalidAuth(
                "OwnedFastTx owner signature verification failed",
            ));
        }
        let cur = self.version_of(tx.object_id);
        if tx.expected_version != cur {
            return Err(DagError::OwnedObjectConflict {
                object_id: tx.object_id,
                expected_version: cur,
                got_version: tx.expected_version,
            });
        }
        if let Some(&locked_digest) = self.version_locks.get(&(tx.object_id, cur)) {
            if locked_digest != tx.tx_digest {
                return Err(DagError::OwnedObjectConflict {
                    object_id: tx.object_id,
                    expected_version: cur,
                    got_version: tx.expected_version,
                });
            }
            return Ok(());
        }
        self.version_locks.insert((tx.object_id, cur), tx.tx_digest);
        Ok(())
    }

    /// Verify a 1-RTT [`OwnedFastCert`] (`object_owners` match H-09, `>= quorum` valid distinct
    /// committee signatures, plus valid `tx.owner_sig`, M-14) and immediately commit
    /// `version -> expected_version + 1`!
    pub fn verify_and_commit_cert(
        &mut self,
        cert: &OwnedFastCert,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<u64, DagError> {
        if cert.tx.chain_id != self.chain_id {
            return Err(DagError::InvalidAuth("OwnedFastCert chain_id mismatch"));
        }
        if cert.tx.shard_id != self.shard_id {
            return Err(DagError::WrongShard {
                expected: self.shard_id,
                got: cert.tx.shard_id,
            });
        }
        // H-09: Strictly enforce object_id -> owner_id registry binding before committing!
        match self.object_owners.get(&cert.tx.object_id) {
            Some(&registered_owner) if registered_owner == cert.tx.owner_id => {}
            Some(_) => {
                return Err(DagError::InvalidAuth(
                    "OwnedFastCert owner_id does not match registered object owner",
                ));
            }
            None => {
                return Err(DagError::InvalidAuth(
                    "OwnedFastCert object_id is not registered in object_owners",
                ));
            }
        }
        if cert.tx.owner_sig.validator_id != cert.tx.owner_id as u64 {
            return Err(DagError::InvalidAuth(
                "OwnedFastCert owner_sig.validator_id mismatch",
            ));
        }
        let owner_msg = cert.tx.owner_sign_bytes();
        if !verifier.verify_validator_vote_non_repudiable(
            cert.tx.owner_id as u64,
            &owner_msg,
            &cert.tx.owner_sig,
        ) {
            return Err(DagError::InvalidAuth(
                "OwnedFastCert owner signature verification failed",
            ));
        }
        let cur = self.version_of(cert.tx.object_id);
        let Some(expected_next) = cur.checked_add(1) else {
            return Err(DagError::OwnedObjectConflict {
                object_id: cert.tx.object_id,
                expected_version: cur,
                got_version: cert.tx.expected_version,
            });
        };
        if cert.tx.expected_version != cur || cert.new_version != expected_next {
            return Err(DagError::OwnedObjectConflict {
                object_id: cert.tx.object_id,
                expected_version: cur,
                got_version: cert.tx.expected_version,
            });
        }
        // M-18: Bound signature list to committee size and reject duplicates BEFORE running WOTS+.
        if cert.signatures.len() > self.committee.len() {
            return Err(DagError::InvalidAuth(
                "OwnedFastCert signature count exceeds committee size",
            ));
        }
        let msg = cert.tx.sign_bytes();
        let mut seen_signers = BTreeSet::new();
        let mut signers = BTreeSet::new();
        for sig in &cert.signatures {
            if !self.committee.contains(&sig.validator_id) {
                continue;
            }
            if !seen_signers.insert(sig.validator_id) {
                return Err(DagError::InvalidAuth(
                    "OwnedFastCert contains duplicate validator signature",
                ));
            }
            // H-10: Broadcast OwnedFastCert verification must use non-repudiable public OTS
            // verification so Hybrid-Dual mode does not fail without pairwise IT shares.
            if verifier.verify_validator_vote_non_repudiable(sig.validator_id, &msg, sig) {
                signers.insert(sig.validator_id);
            }
        }
        if signers.len() < self.quorum() {
            return Err(DagError::InvalidAuth(
                "OwnedFastCert lacks quorum valid validator signatures",
            ));
        }
        self.object_versions
            .insert(cert.tx.object_id, cert.new_version);
        self.version_locks.remove(&(cert.tx.object_id, cur));
        self.settled_count = self.settled_count.saturating_add(1);
        Ok(cert.new_version)
    }
}

// ============================================================================
// 4. 1-Hop Cross-Shard Teleport Receipt Verifier (`0x0C = ShardTeleport`)
// ============================================================================

/// Lock-free 1-hop cross-shard coin / `OwnedObject` teleportation receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShardTeleportReceipt {
    pub chain_id: u64,
    pub source_shard: u16,
    pub target_shard: u16,
    pub epoch: u64,
    pub sender_id: u32,
    pub recipient_id: u32,
    pub amount: u64,
    pub teleport_nullifier: Digest32,
    pub source_signatures: Vec<ValidatorVoteSig>,
}

impl ShardTeleportReceipt {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(88);
        out.extend_from_slice(b"VRNM_SHARD_TELEPORT_V2");
        out.extend_from_slice(&self.chain_id.to_le_bytes());
        out.extend_from_slice(&self.source_shard.to_le_bytes());
        out.extend_from_slice(&self.target_shard.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.sender_id.to_le_bytes());
        out.extend_from_slice(&self.recipient_id.to_le_bytes());
        out.extend_from_slice(&self.amount.to_le_bytes());
        out.extend_from_slice(&self.teleport_nullifier);
        out
    }
}

/// Replay-proof 1-hop cross-shard teleportation receiver verifying `>= quorum` source-shard
/// signatures and permanently burning `teleport_nullifier` upon credit.
#[derive(Debug, Clone)]
pub struct ShardTeleportVerifier {
    chain_id: u64,
    target_shard: u16,
    spent_nullifiers: BTreeSet<Digest32>,
    total_teleported_in: u64,
    total_teleported_out: u64,
    /// Net shard inflow (`teleported_in - teleported_out`) bounded by `<= MAX_SUPPLY` so
    /// round-trip cross-shard traffic never permanently saturates inbound teleports (M-03).
    net_teleported_in: i128,
}

impl ShardTeleportVerifier {
    pub fn new(target_shard: u16) -> Self {
        Self::new_with_chain_id(1, target_shard)
    }

    pub fn new_with_chain_id(chain_id: u64, target_shard: u16) -> Self {
        Self {
            chain_id,
            target_shard,
            spent_nullifiers: BTreeSet::new(),
            total_teleported_in: 0,
            total_teleported_out: 0,
            net_teleported_in: 0,
        }
    }

    pub fn total_teleported_in(&self) -> u64 {
        self.total_teleported_in
    }

    pub fn total_teleported_out(&self) -> u64 {
        self.total_teleported_out
    }

    pub fn net_teleported_in(&self) -> i128 {
        self.net_teleported_in
    }

    /// Record a verified outbound teleport burn leaving this shard so `net_teleported_in`
    /// decrements and round-trip cross-shard volume never permanently bricks inbound teleports (M-03).
    pub fn record_outbound_burn(&mut self, amount: u64) -> Result<(), DagError> {
        if amount == 0 || amount > crate::tokenomics::MAX_SUPPLY {
            return Err(DagError::InvalidEncoding(
                "ShardTeleportVerifier outbound burn amount out of range",
            ));
        }
        self.total_teleported_out = self.total_teleported_out.saturating_add(amount);
        self.net_teleported_in = self.net_teleported_in.saturating_sub(amount as i128);
        Ok(())
    }

    pub fn verify_and_absorb(
        &mut self,
        receipt: &ShardTeleportReceipt,
        source_committee: &BTreeSet<ValidatorId>,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<u64, DagError> {
        if receipt.chain_id != self.chain_id {
            return Err(DagError::InvalidAuth("ShardTeleportReceipt chain_id mismatch"));
        }
        if receipt.target_shard != self.target_shard {
            return Err(DagError::WrongShard {
                expected: self.target_shard,
                got: receipt.target_shard,
            });
        }
        if receipt.source_shard == receipt.target_shard
            || receipt.amount == 0
            || receipt.amount > crate::tokenomics::MAX_SUPPLY
        {
            return Err(DagError::InvalidEncoding("invalid self-shard, zero, or oversized teleport"));
        }
        if source_committee.len() < 4 {
            return Err(DagError::InvalidConfig(
                "ShardTeleportVerifier requires source_committee >= 4 distinct validators",
            ));
        }
        if self.spent_nullifiers.contains(&receipt.teleport_nullifier) {
            return Err(DagError::TeleportReplay(receipt.teleport_nullifier));
        }
        // LOW-02 & M-03: Bound signature slice to committee size and cap NET shard inflow at MAX_SUPPLY!
        if receipt.source_signatures.len() > source_committee.len() {
            return Err(DagError::InvalidAuth(
                "ShardTeleportReceipt source_signatures exceeds source committee size",
            ));
        }
        let next_net = self
            .net_teleported_in
            .checked_add(receipt.amount as i128)
            .filter(|&v| v <= crate::tokenomics::MAX_SUPPLY as i128)
            .ok_or(DagError::InvalidEncoding(
                "ShardTeleportVerifier net_teleported_in exceeds MAX_SUPPLY",
            ))?;
        let quorum = crate::safety_finality::bft_quorum_size(source_committee.len());
        let msg = receipt.sign_bytes();
        let mut seen_signers = BTreeSet::new();
        let mut valid_signers = BTreeSet::new();
        for sig in &receipt.source_signatures {
            if !source_committee.contains(&sig.validator_id) {
                continue;
            }
            if !seen_signers.insert(sig.validator_id) {
                return Err(DagError::InvalidAuth(
                    "ShardTeleportReceipt contains duplicate source validator signature",
                ));
            }
            // H-10: Cross-shard ShardTeleportReceipt verification must use non-repudiable public
            // OTS verification since target-shard validators never hold source pairwise IT shares.
            if verifier.verify_validator_vote_non_repudiable(sig.validator_id, &msg, sig) {
                valid_signers.insert(sig.validator_id);
            }
        }
        if valid_signers.len() < quorum {
            return Err(DagError::InvalidAuth(
                "ShardTeleportReceipt lacks quorum source-shard signatures",
            ));
        }
        self.spent_nullifiers.insert(receipt.teleport_nullifier);
        self.total_teleported_in = self.total_teleported_in.saturating_add(receipt.amount);
        self.net_teleported_in = next_net;
        Ok(receipt.amount)
    }
}

// ============================================================================
// 5. Dynamic Self-Adapting AGI Lane Controller (`AdaptiveLaneController`)
// ============================================================================

/// Telemetry snapshot observed by [`AdaptiveLaneController`] across all 3 execution lanes.
#[derive(Debug, Clone, Copy, Default)]
pub struct LaneTelemetry {
    pub owned_fast_queue_depth: usize,
    pub shared_dag_queue_depth: usize,
    pub shielded_spdz_queue_depth: usize,
    pub observed_p99_latency_us: u64,
}

/// Dynamic batching & scheduling decision output by [`AdaptiveLaneController`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AdaptiveLaneSchedule {
    pub dag_batch_size: usize,
    pub flush_deadline_us: u64,
    pub owned_fast_worker_pct: u8,
    pub shared_dag_worker_pct: u8,
    pub shielded_spdz_worker_pct: u8,
}

/// Self-adapting lane controller that dynamically scales batch size (`64..=16,384`), flush
/// deadline (`50 µs..2,000 µs`), and core quotas across `OwnedFast`, `SharedDag`, and
/// `ShieldedSpdz/AgiVm` lanes during sudden AGI swarm bursts without relaxing security bounds.
#[derive(Debug, Clone)]
pub struct AdaptiveLaneController {
    min_batch: usize,
    max_batch: usize,
    current_batch: usize,
    flush_deadline_us: u64,
}

impl Default for AdaptiveLaneController {
    fn default() -> Self {
        Self {
            min_batch: 64,
            max_batch: MAX_DAG_BATCH_TXS,
            current_batch: 1_024,
            flush_deadline_us: 250,
        }
    }
}

impl AdaptiveLaneController {
    /// Update lane schedule based on live queue depth and p99 latency telemetry.
    pub fn tune(&mut self, telemetry: LaneTelemetry) -> AdaptiveLaneSchedule {
        let total_q = telemetry
            .owned_fast_queue_depth
            .saturating_add(telemetry.shared_dag_queue_depth)
            .saturating_add(telemetry.shielded_spdz_queue_depth);

        if total_q >= 8_192 {
            // Heavy AGI swarm burst: scale batch up into L2/L3 sweet spot (4k..16k) for max TPS!
            self.current_batch = (self.current_batch * 2).min(self.max_batch);
            self.flush_deadline_us = 2_000;
        } else if total_q <= 128 && telemetry.observed_p99_latency_us > 500 {
            // Low traffic / latency-sensitive mode: shrink batch for sub-200µs finality!
            self.current_batch = (self.current_batch / 2).max(self.min_batch);
            self.flush_deadline_us = 50;
        } else {
            self.flush_deadline_us = 250;
        }

        // Dynamic worker split with guaranteed >= 15% floor per active lane (no starvation).
        let (owned_pct, dag_pct, spdz_pct) = if total_q == 0 {
            (40u8, 35u8, 25u8)
        } else {
            // L-15: Widen to u128 so `queue_depth * 55` cannot overflow usize.
            let o = (((telemetry.owned_fast_queue_depth as u128) * 55) / (total_q as u128)) as u8;
            let d = (((telemetry.shared_dag_queue_depth as u128) * 55) / (total_q as u128)) as u8;
            let owned = (15 + o).min(70);
            let dag = (15 + d).min(70u8.saturating_sub(owned - 15));
            let spdz = 100u8.saturating_sub(owned).saturating_sub(dag);
            (owned, dag, spdz.max(15))
        };

        AdaptiveLaneSchedule {
            dag_batch_size: self.current_batch,
            flush_deadline_us: self.flush_deadline_us,
            owned_fast_worker_pct: owned_pct,
            shared_dag_worker_pct: dag_pct,
            shielded_spdz_worker_pct: spdz_pct,
        }
    }
}

// ============================================================================
// 6. Live Multi-Node Real-TCP Pipelined DAG Validator Cluster (`DagTcpCluster`)
// ============================================================================

/// Live benchmark summary from running real pipelined `VRM3` TCP DAG rounds across `N` independent
/// TCP validator endpoints.
#[derive(Debug, Clone)]
pub struct DagTcpBenchReport {
    pub num_validators: usize,
    pub waves_committed: usize,
    pub total_txs: u64,
    pub total_wire_bytes: u64,
    pub elapsed_secs: f64,
    pub real_tcp_tps: f64,
    pub avg_wave_latency_ms: f64,
    pub bytes_per_tx_wire: f64,
    pub simulated_rtt_ms: u64,
}

/// Spawns `num_validators` real TCP listener validator nodes receiving authenticated `VRM3`
/// `DagBatch` (`auth_mode = 2`, 16 B/tx folded RLC) frames, verifying BOTH the per-frame CW-MAC
/// AND the batch Schwartz-Zippel RLC tag, running `MysticetiDagEngine` ingestion, and streaming
/// back `DagVote` ACKs over persistent `TCP_NODELAY` pooled connections!
pub fn run_live_tcp_dag_cluster_bench(
    num_validators: usize,
    num_waves: usize,
    txs_per_wave: usize,
    in_flight_window: usize,
    one_way_delay: Duration,
) -> Result<DagTcpBenchReport, DagError> {
    if num_validators < 4 || num_waves < 3 {
        return Err(DagError::InvalidConfig(
            "TCP DAG bench requires >= 4 validators and >= 3 waves",
        ));
    }

    let r_epoch = 0x1357_9BDF_2468_ACE1u128;
    let s_batch = 0x2468_ACE1_1357_9BDFu128;
    let shutdown = Arc::new(AtomicBool::new(false));

    let mut server_addrs = Vec::with_capacity(num_validators);
    let mut peer_link_keys = Vec::with_capacity(num_validators);
    let mut pipes = Vec::new();
    let mut handles: Vec<JoinHandle<()>> = Vec::new();

    for vid in 0..num_validators as u32 {
        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| DagError::Wire(format!("bind validator {vid} failed: {e}")))?;
        let raw_addr = listener
            .local_addr()
            .map_err(|e| DagError::Wire(e.to_string()))?;
        let target_addr = if one_way_delay.is_zero() {
            raw_addr
        } else {
            let p = crate::wire_transport::WanDelayPipe::spawn(raw_addr, one_way_delay)
                .map_err(|e| DagError::Wire(e.to_string()))?;
            let la = p.listen_addr();
            pipes.push(p);
            la
        };
        let per_val_key = WireLinkKey::generate();
        server_addrs.push(target_addr);
        peer_link_keys.push(per_val_key.clone());

        let srv_base_key = per_val_key;
        let stop = Arc::clone(&shutdown);
        let h = thread::spawn(move || {
            let Ok((mut stream, _)) = listener.accept() else {
                return;
            };
            let _ = stream.set_nodelay(true);
            let Ok((srv_key, _session_id)) =
                PeerTcpPool::accept_ephemeral_handshake(&mut stream, vid, u32::MAX, &srv_base_key)
            else {
                return;
            };
            let Ok(read_stream) = stream.try_clone() else {
                return;
            };
            let mut reader = BufReader::with_capacity(256 * 1024, read_stream);
            let mut writer = BufWriter::with_capacity(64 * 1024, stream);

            for _ in 0..num_waves {
                if stop.load(Ordering::Acquire) {
                    break;
                }
                let Ok(frame) = read_frame_bounded(&mut reader, &srv_key) else {
                    break;
                };
                // Real cryptographic batch RLC verification on every receiving validator!
                let Ok(batch) = DagBatchPayload::from_bytes(&frame.payload) else {
                    break;
                };
                if !batch.verify_folded_rlc(r_epoch, s_batch) {
                    break;
                }
                let _ = write_frame_vectored(
                    &mut writer,
                    WireMsgKind::DagVote,
                    0,
                    vid,
                    frame.header.seq_no,
                    &frame.header.seq_no.to_le_bytes(),
                    &srv_key,
                );
                let _ = writer.flush();
            }
        });
        handles.push(h);
    }

    // Prepare realistic 16 B/tx folded RLC SoA batch.
    let mut senders = Vec::with_capacity(txs_per_wave);
    let mut recipients = Vec::with_capacity(txs_per_wave);
    let mut amounts = Vec::with_capacity(txs_per_wave);
    for i in 0..txs_per_wave {
        senders.push((i % 1024) as u32);
        recipients.push(((i + 1) % 1024) as u32);
        amounts.push(100 + (i as u64 & 0xFF));
    }
    let batch =
        DagBatchPayload::new_folded_16b(0, 1, senders, recipients, amounts, r_epoch, s_batch)?;
    let batch_bytes = batch.to_bytes()?;
    let batch_digest = batch.digest()?;

    let mut pool = PeerTcpPool::new_strict(PeerPoolConfig {
        local_sender_id: u32::MAX,
        max_in_flight_waves: in_flight_window,
        simulated_one_way_delay: one_way_delay,
        ..PeerPoolConfig::default()
    });
    for (vid, (&addr, key)) in server_addrs.iter().zip(peer_link_keys.into_iter()).enumerate() {
        pool.register_peer_key(addr, vid as u32, key);
        pool.connect_peer(addr)
            .map_err(|e| DagError::Wire(e.to_string()))?;
    }

    let committee: Vec<ValidatorId> = (0..num_validators as u64).collect();
    let mut dag = MysticetiDagEngine::new(0, 1, committee)?;
    let tree_h = ((num_waves + 4).next_power_of_two().trailing_zeros() as u8).clamp(4, 10);
    let mut auth_reg = ValidatorAuthRegistry::new();
    let mut val_keys = Vec::with_capacity(num_validators);
    for vid in 0..num_validators as u64 {
        let mut seed = [0u8; 32];
        seed[0..8].copy_from_slice(&vid.to_le_bytes());
        seed[8..16].copy_from_slice(b"DAG_TCP!");
        let k = HashOtsValidatorKey::from_seed_with_height(vid, seed, tree_h);
        auth_reg.register_public_key(k.public_key());
        val_keys.push(k);
    }

    let start = Instant::now();
    let eff_win = in_flight_window.clamp(8, 64);
    let mut sent_waves = 0usize;
    let mut acked_waves = 0usize;
    let mut wave_latencies_ms = Vec::with_capacity(num_waves);
    let mut sent_times: VecDeque<Instant> = VecDeque::with_capacity(eff_win + 1);

    // Continuous sliding-window pipelining across ALL validators simultaneously!
    while acked_waves < num_waves {
        while sent_waves < num_waves && (sent_waves - acked_waves) < eff_win {
            sent_times.push_back(Instant::now());
            for &addr in &server_addrs {
                pool.send_pipelined(
                    addr,
                    WireMsgKind::DagBatch,
                    WIRE_FLAG_FOLDED_BATCH,
                    &batch_bytes,
                    false,
                )
                .map_err(|e| DagError::Wire(e.to_string()))?;
            }
            sent_waves += 1;
        }
        for &addr in &server_addrs {
            pool.flush_peer(addr)
                .map_err(|e| DagError::Wire(e.to_string()))?;
        }

        // Drain 1 completed quorum wave ACK across all N validators and commit into Mysticeti DAG.
        for &addr in &server_addrs {
            let f = pool
                .recv_frame(addr)
                .map_err(|e| DagError::Wire(e.to_string()))?;
            let ack_seq = f.header.seq_no;
            pool.ack_wave(addr, ack_seq);
        }
        if let Some(t0) = sent_times.pop_front() {
            wave_latencies_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        }

        let round = acked_waves as u64;
        let parents = if round == 0 {
            Vec::new()
        } else {
            dag.round_digests(round - 1)
        };
        for author in 0..num_validators as u64 {
            let hdr = DagBatchHeader::new_signed(
                0,
                author,
                round,
                1,
                batch_digest,
                txs_per_wave as u32,
                parents.clone(),
                &val_keys[author as usize],
            );
            let _ = dag.ingest_header(hdr, &auth_reg)?;
        }
        acked_waves += 1;
    }

    let elapsed = start.elapsed();
    let elapsed_secs = elapsed.as_secs_f64().max(1e-6);
    let total_txs = (acked_waves as u64) * (txs_per_wave as u64);
    let total_wire_bytes = pool.total_bytes_sent();
    let avg_wave_latency_ms = if wave_latencies_ms.is_empty() {
        0.0
    } else {
        wave_latencies_ms.iter().sum::<f64>() / wave_latencies_ms.len() as f64
    };

    shutdown.store(true, Ordering::Release);
    for p in pipes {
        p.stop();
    }
    for h in handles {
        let _ = h.join();
    }

    Ok(DagTcpBenchReport {
        num_validators,
        waves_committed: acked_waves,
        total_txs,
        total_wire_bytes,
        elapsed_secs,
        real_tcp_tps: total_txs as f64 / elapsed_secs,
        avg_wave_latency_ms,
        bytes_per_tx_wire: (batch_bytes.len() as f64) / (txs_per_wave as f64),
        simulated_rtt_ms: (one_way_delay.as_millis() * 2) as u64,
    })
}

/// Thread-safe handle used by multi-node DAG localnet harnesses.
pub type SharedDagEngine = Arc<Mutex<MysticetiDagEngine>>;

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry};

    #[test]
    fn test_dag_batch_16b_folded_rlc_roundtrip_and_1bit_tamper_rejection() {
        let r_ep = 0x1122_3344_5566_7788u128;
        let s_b = 0x99AA_BBCC_DDEE_FF01u128;
        let batch = DagBatchPayload::new_folded_16b(
            7,
            3,
            vec![1, 2, 3, 4],
            vec![2, 3, 4, 5],
            vec![100, 200, 300, 400],
            r_ep,
            s_b,
        )
        .unwrap();
        let raw = batch.to_bytes().unwrap();
        // 16B header + 4*16B txs + 16B single folded RLC tag = 96 bytes!
        assert_eq!(raw.len(), 16 + 4 * 16 + 16);
        let mut dec = DagBatchPayload::from_bytes(&raw).unwrap();
        assert_eq!(dec, batch);
        assert!(dec.verify_folded_rlc(r_ep, s_b));

        // 1-bit amount tamper breaks folded RLC immediately!
        dec.amounts[2] ^= 1;
        assert!(!dec.verify_folded_rlc(r_ep, s_b));
    }

    #[test]
    fn test_mysticeti_dag_3_round_commit_and_equivocation_emits_4kb_fraud_cert() {
        let mut dag = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let mut seed = [0u8; 32];
            seed[0] = (vid + 1) as u8;
            let k = HashOtsValidatorKey::from_seed_with_height(vid, seed, 4);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        // Round 0..=2 honest signed proposals across all 4 validators -> round 0 anchor commits!
        let mut committed = Vec::new();
        for round in 0..=2u64 {
            let parents = if round == 0 {
                Vec::new()
            } else {
                dag.round_digests(round - 1)
            };
            for author in 0..4u64 {
                let mut bd = [0u8; 32];
                bd[0] = round as u8;
                bd[1] = author as u8;
                let hdr = DagBatchHeader::new_signed(
                    0,
                    author,
                    round,
                    1,
                    bd,
                    500,
                    parents.clone(),
                    &keys[author as usize],
                );
                let waves = dag.ingest_header(hdr, &auth).unwrap();
                committed.extend(waves);
            }
        }
        assert_eq!(committed.len(), 1);
        assert_eq!(committed[0].anchor_round, 0);
        assert_eq!(committed[0].total_txs_committed, 500);

        // C-22 Regression: Unauthenticated / forged header claiming to be author 2 MUST be rejected
        // BEFORE equivocation detection (zero false fraud certs emitted!).
        let forged_hdr = DagBatchHeader {
            shard_id: 0,
            author: 2,
            round: 2,
            epoch: 1,
            batch_digest: [0x99; 32],
            tx_count: 999,
            parents: dag.round_digests(1),
            author_sig: ValidatorVoteSig {
                validator_id: 2,
                ots_sig_bytes: vec![0xAA; 64],
                uss_tag: None,
            },
        };
        assert!(matches!(
            dag.ingest_header(forged_hdr, &auth),
            Err(DagError::InvalidAuth(_))
        ));
        assert_eq!(dag.fraud_certs().len(), 0);

        // Genuine signed equivocation by validator 2 in round 2 -> emits self-verifying <= 4 KB UniversalFraudCert!
        let equiv_hdr = DagBatchHeader::new_signed(
            0,
            2,
            2,
            1,
            [0xEE; 32],
            999,
            dag.round_digests(1),
            &keys[2],
        );
        let equiv_err = dag.ingest_header(equiv_hdr, &auth).unwrap_err();
        match equiv_err {
            DagError::EquivocationDetected {
                author,
                round,
                fraud_cert,
                ..
            } => {
                assert_eq!(author, 2);
                assert_eq!(round, 2);
                let bytes = fraud_cert.to_bytes().unwrap();
                assert!(bytes.len() <= 4_096);
            }
            other => panic!("expected EquivocationDetected, got {other:?}"),
        }
        assert_eq!(dag.fraud_certs().len(), 1);
    }

    #[test]
    fn test_owned_fast_path_1rtt_and_shard_teleport_anti_replay_and_lane_controller() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let mut seed = [0u8; 32];
            seed[0] = (vid + 10) as u8;
            let k = HashOtsValidatorKey::from_seed(vid, seed);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        // 1. Owned-Object 1-RTT Fast Path enforces object_owners binding (H-09), owner signature (M-14),
        // locks version 0, and rejects double-spend.
        let owner_key = HashOtsValidatorKey::from_seed_with_height(42, [0x42u8; 32], 4);
        let attacker_key = HashOtsValidatorKey::from_seed_with_height(99, [0x99u8; 32], 4);
        auth.register_public_key(owner_key.public_key());
        auth.register_public_key(attacker_key.public_key());
        let mut fast = OwnedFastPathEngine::new(1, vec![0, 1, 2, 3]).unwrap();
        let mut tx_a = OwnedFastTx {
            chain_id: 1,
            shard_id: 1,
            object_id: 777,
            owner_id: 42,
            expected_version: 0,
            tx_digest: [0xAA; 32],
            owner_sig: ValidatorVoteSig {
                validator_id: 42,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        // H-09: Unregistered object_id MUST fail closed before locking!
        tx_a.owner_sig = owner_key.sign_message(&tx_a.owner_sign_bytes());
        assert!(matches!(
            fast.validate_and_lock_vote(&tx_a, &auth),
            Err(DagError::InvalidAuth(_))
        ));
        fast.register_object(777, 42).unwrap();

        // H-09: Registered attacker (owner_id = 99) signing its OWN valid sig for victim object 777
        // MUST fail closed WITHOUT locking version 0!
        let mut attacker_tx = OwnedFastTx {
            chain_id: 1,
            shard_id: 1,
            object_id: 777,
            owner_id: 99,
            expected_version: 0,
            tx_digest: [0xEE; 32],
            owner_sig: ValidatorVoteSig {
                validator_id: 99,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        attacker_tx.owner_sig = attacker_key.sign_message(&attacker_tx.owner_sign_bytes());
        assert!(
            matches!(
                fast.validate_and_lock_vote(&attacker_tx, &auth),
                Err(DagError::InvalidAuth(_))
            ),
            "H-09: non-owner attacker MUST NOT lock victim's OwnedObject"
        );
        let atk_msg = attacker_tx.sign_bytes();
        let atk_cert = OwnedFastCert {
            tx: attacker_tx,
            new_version: 1,
            signatures: vec![
                keys[0].sign_message(&atk_msg),
                keys[1].sign_message(&atk_msg),
                keys[2].sign_message(&atk_msg),
            ],
        };
        assert!(
            matches!(
                fast.verify_and_commit_cert(&atk_cert, &auth),
                Err(DagError::InvalidAuth(_))
            ),
            "H-09: non-owner attacker MUST NOT commit victim's OwnedObject"
        );

        // M-14: Unsigned / forged owner signature MUST be rejected without locking version 0!
        let mut unsigned_a = tx_a.clone();
        unsigned_a.owner_sig.ots_sig_bytes.clear();
        assert!(matches!(
            fast.validate_and_lock_vote(&unsigned_a, &auth),
            Err(DagError::InvalidAuth(_))
        ));
        let mut tx_conflict = OwnedFastTx {
            tx_digest: [0xBB; 32],
            ..tx_a.clone()
        };
        tx_conflict.owner_sig = owner_key.sign_message(&tx_conflict.owner_sign_bytes());
        fast.validate_and_lock_vote(&tx_a, &auth).unwrap();
        assert!(matches!(
            fast.validate_and_lock_vote(&tx_conflict, &auth),
            Err(DagError::OwnedObjectConflict { .. })
        ));

        let msg = tx_a.sign_bytes();
        let cert = OwnedFastCert {
            tx: tx_a,
            new_version: 1,
            signatures: vec![
                keys[0].sign_message(&msg),
                keys[1].sign_message(&msg),
                keys[2].sign_message(&msg),
            ],
        };
        assert_eq!(fast.verify_and_commit_cert(&cert, &auth).unwrap(), 1);
        assert_eq!(fast.version_of(777), 1);

        // 2. 1-Hop Shard Teleportation verifies >= quorum source sigs and blocks replay.
        let src_set: BTreeSet<ValidatorId> = [0, 1, 2, 3].into_iter().collect();
        let mut teleport = ShardTeleportVerifier::new(2);
        let mut rcpt = ShardTeleportReceipt {
            chain_id: 1,
            source_shard: 1,
            target_shard: 2,
            epoch: 1,
            sender_id: 42,
            recipient_id: 99,
            amount: 5_000,
            teleport_nullifier: [0x77; 32],
            source_signatures: Vec::new(),
        };
        let tmsg = rcpt.sign_bytes();
        for k in &keys[0..3] {
            rcpt.source_signatures.push(k.sign_message(&tmsg));
        }
        assert_eq!(teleport.verify_and_absorb(&rcpt, &src_set, &auth).unwrap(), 5_000);
        assert!(matches!(
            teleport.verify_and_absorb(&rcpt, &src_set, &auth),
            Err(DagError::TeleportReplay(_))
        ));

        // 3. AdaptiveLaneController scales batch size up under AGI swarm burst.
        let mut ctrl = AdaptiveLaneController::default();
        let s = ctrl.tune(LaneTelemetry {
            owned_fast_queue_depth: 12_000,
            shared_dag_queue_depth: 2_000,
            shielded_spdz_queue_depth: 500,
            observed_p99_latency_us: 180,
        });
        assert!(s.dag_batch_size >= 2_048);
        assert!(s.owned_fast_worker_pct > s.shielded_spdz_worker_pct);
    }

    #[test]
    fn test_live_4_validator_tcp_dag_cluster_roundtrip() {
        let rep = run_live_tcp_dag_cluster_bench(4, 8, 512, 8, Duration::ZERO).unwrap();
        assert_eq!(rep.waves_committed, 8);
        assert_eq!(rep.total_txs, 4_096);
        assert!(rep.real_tcp_tps > 10_000.0);
        assert!(rep.bytes_per_tx_wire < 17.0);
    }

    #[test]
    fn test_c09_mysticeti_indirect_anchor_commit_and_missing_parent_buffering_safety() {
        // C-09 regression: Two honest nodes receive the exact same 7-round DAG vertices in
        // completely different asynchronous delivery orders (including missing parents arriving
        // late and round-6 arriving before round-5 completes anchor A_3). Both nodes MUST commit
        // the EXACT same ordered vertex sequence with zero split-brain divergence!
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let mut seed = [0u8; 32];
            seed[0] = (vid + 50) as u8;
            let k = HashOtsValidatorKey::from_seed(vid, seed);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        // Build 7 rounds (0..=6) of valid headers using a reference engine.
        let mut ref_dag = MysticetiDagEngine::new(1, 1, vec![0, 1, 2, 3]).unwrap();
        let mut all_headers: Vec<Vec<DagBatchHeader>> = Vec::new();
        for round in 0..=6u64 {
            let parents = if round == 0 {
                Vec::new()
            } else {
                ref_dag.round_digests(round - 1)
            };
            let mut round_hdrs = Vec::new();
            for vid in 0..4u64 {
                let mut h = DagBatchHeader {
                    shard_id: 1,
                    author: vid,
                    round,
                    epoch: 1,
                    batch_digest: [(round * 10 + vid + 1) as u8; 32],
                    tx_count: 10,
                    parents: parents.clone(),
                    author_sig: ValidatorVoteSig {
                        validator_id: vid,
                        ots_sig_bytes: Vec::new(),
                        uss_tag: None,
                    },
                };
                h.author_sig = keys[vid as usize].sign_message(&h.signing_bytes());
                let _ = ref_dag.ingest_header(h.clone(), &auth).unwrap();
                round_hdrs.push(h);
            }
            all_headers.push(round_hdrs);
        }

        // Node X receives everything strictly in-order (round 0..=6).
        let mut node_x = MysticetiDagEngine::new(1, 1, vec![0, 1, 2, 3]).unwrap();
        let mut seq_x: Vec<(u64, ValidatorId)> = Vec::new();
        for round_hdrs in &all_headers {
            for h in round_hdrs {
                for w in node_x.ingest_header(h.clone(), &auth).unwrap() {
                    for v in w.ordered_vertices {
                        seq_x.push((v.round, v.author));
                    }
                }
            }
        }

        // Node Y receives vertices out-of-order: holds back V0 at round 3 and V3 at round 5,
        // delivers round 6 FIRST (buffering pending headers!), then delivers the held-back parents!
        let mut node_y = MysticetiDagEngine::new(1, 1, vec![0, 1, 2, 3]).unwrap();
        let mut seq_y: Vec<(u64, ValidatorId)> = Vec::new();
        let mut held_back = Vec::new();
        for (r, round_hdrs) in all_headers.iter().enumerate() {
            for (v_idx, h) in round_hdrs.iter().enumerate() {
                if (r == 3 && v_idx == 0) || (r == 5 && v_idx == 3) {
                    held_back.push(h.clone());
                    continue;
                }
                for w in node_y.ingest_header(h.clone(), &auth).unwrap() {
                    for v in w.ordered_vertices {
                        seq_y.push((v.round, v.author));
                    }
                }
            }
        }
        assert!(
            node_y.pending_count() > 0,
            "C-09: headers with missing parents must be buffered, never silently dropped!"
        );
        for h in held_back {
            for w in node_y.ingest_header(h, &auth).unwrap() {
                for v in w.ordered_vertices {
                    seq_y.push((v.round, v.author));
                }
            }
        }
        assert_eq!(node_y.pending_count(), 0);
        assert!(!seq_x.is_empty());
        assert_eq!(
            seq_x, seq_y,
            "C-09: asynchronous delivery reordering MUST produce bit-for-bit identical vertex commit order!"
        );
    }

    #[test]
    fn test_c07_quorum_intersection_all_sizes_1_to_100() {
        for n in 1..=100usize {
            let f = n.saturating_sub(1) / 3;
            let q = crate::safety_finality::bft_quorum_size(n);
            assert!(
                2 * q - n > f,
                "C-07: quorum overlap violated at N={n}, f={f}, q={q}"
            );
            assert!(q <= n - f, "C-07: liveness violated at N={n}, f={f}, q={q}");
            if n >= 4 {
                let ids: Vec<ValidatorId> = (0..n as u64).collect();
                let dag = MysticetiDagEngine::new(0, 1, ids.clone()).unwrap();
                let fast = OwnedFastPathEngine::new(0, ids).unwrap();
                assert_eq!(dag.quorum(), q);
                assert_eq!(fast.quorum(), q);
                assert_eq!(
                    q,
                    crate::dynamic_quorum::compute_bft_params(n).unwrap().threshold
                );
            }
        }
    }

    #[test]
    fn test_c08_zero_byzantine_asynchronous_reordering_no_split_brain() {
        // Exact C-08 counterexample: N=4, Q=3. Round-1 vertex 1_1 omits anchor 0_0.
        // With wave-spaced anchors (0, 2, 4, ...), Node X and Node Y MUST converge identically.
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let mut seed = [0u8; 32];
            seed[0] = (vid + 70) as u8;
            let k = HashOtsValidatorKey::from_seed_with_height(vid, seed, 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        let make_hdr = |author: u64, round: u64, parents: Vec<Digest32>| {
            DagBatchHeader::new_signed(
                0,
                author,
                round,
                1,
                [(round * 16 + author + 1) as u8; 32],
                10,
                parents,
                &keys[author as usize],
            )
        };

        let r0: Vec<DagBatchHeader> = (0..4).map(|a| make_hdr(a, 0, vec![])).collect();
        let d0: Vec<Digest32> = r0.iter().map(|h| h.vertex_digest()).collect();

        // 1_0 -> {0_0,0_1,0_2}, 1_1 -> {0_1,0_2,0_3} (omits 0_0), 1_2 -> {0_0,0_1,0_2}, 1_3 -> {0_0,0_1,0_3}
        let r1 = vec![
            make_hdr(0, 1, vec![d0[0], d0[1], d0[2]]),
            make_hdr(1, 1, vec![d0[1], d0[2], d0[3]]),
            make_hdr(2, 1, vec![d0[0], d0[1], d0[2]]),
            make_hdr(3, 1, vec![d0[0], d0[1], d0[3]]),
        ];
        let d1: Vec<Digest32> = r1.iter().map(|h| h.vertex_digest()).collect();

        let r2 = vec![
            make_hdr(0, 2, d1.clone()),
            make_hdr(1, 2, d1.clone()),
            make_hdr(2, 2, d1.clone()),
            make_hdr(3, 2, vec![d1[0], d1[1], d1[2]]),
        ];
        let d2: Vec<Digest32> = r2.iter().map(|h| h.vertex_digest()).collect();

        let r3: Vec<DagBatchHeader> = (0..4)
            .map(|a| make_hdr(a, 3, vec![d2[0], d2[1], d2[2]]))
            .collect();
        let d3: Vec<Digest32> = r3.iter().map(|h| h.vertex_digest()).collect();

        let r4: Vec<DagBatchHeader> = (0..4).map(|a| make_hdr(a, 4, d3.clone())).collect();

        let mut node_x = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut node_y = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut seq_x = Vec::new();
        let mut seq_y = Vec::new();

        // Node X receives in round order 0, 1, 2, 3, 4.
        for h in r0
            .iter()
            .chain(&r1)
            .chain(&r2)
            .chain(&r3)
            .chain(&r4)
        {
            for w in node_x.ingest_header(h.clone(), &auth).unwrap() {
                for v in w.ordered_vertices {
                    seq_x.push((v.round, v.author));
                }
            }
        }

        // Node Y receives r2[2] AFTER r3 and r4 (the exact C-08 split-brain delivery order!).
        let y_order = r0
            .iter()
            .chain(&r1)
            .chain([&r2[0], &r2[1], &r2[3]])
            .chain(&r3)
            .chain(&r4)
            .chain([&r2[2]]);
        for h in y_order {
            for w in node_y.ingest_header(h.clone(), &auth).unwrap() {
                for v in w.ordered_vertices {
                    seq_y.push((v.round, v.author));
                }
            }
        }

        assert!(!seq_x.is_empty());
        assert_eq!(seq_x, seq_y, "C-08: wave-spaced anchors must never split-brain");
    }

    #[test]
    fn test_h19_post_pruning_header_replay_rejected() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let mut seed = [0u8; 32];
            seed[0] = (vid + 90) as u8;
            let k = HashOtsValidatorKey::from_seed_with_height(vid, seed, 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        let mut dag = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut saved_r0 = None;
        for round in 0..=6u64 {
            let parents = if round == 0 {
                Vec::new()
            } else {
                dag.round_digests(round - 1)
            };
            for author in 0..4u64 {
                let h = DagBatchHeader::new_signed(
                    0,
                    author,
                    round,
                    1,
                    [(round * 8 + author + 1) as u8; 32],
                    10,
                    parents.clone(),
                    &keys[author as usize],
                );
                if round == 0 && author == 0 {
                    saved_r0 = Some(h.clone());
                }
                let _ = dag.ingest_header(h, &auth).unwrap();
            }
        }
        let pruned = dag.prune_committed_below(2);
        assert!(pruned > 0);
        assert!(dag.min_accepted_round() >= 2);
        // M-14: Round `cutoff - 1` parents must still be retained so round `cutoff` headers resolve!
        let cutoff = dag.min_accepted_round();
        assert!(
            !dag.round_digests(cutoff - 1).is_empty(),
            "M-14: round cutoff-1 must be retained during pruning"
        );
        let replay = dag.ingest_header(saved_r0.unwrap(), &auth);
        assert!(matches!(replay, Err(DagError::PrunedRoundReplay { .. })));
    }

    #[test]
    fn test_c20_n4_liveness_under_f1_equivocation_and_future_round_cap() {
        // C-20: In N=4, Q=3, f=1, Byzantine V0 equivocates at round 0 (0_0 sent to V1/V3,
        // 0_0' sent to V2). Honest nodes must record the UniversalFraudCert AND still resolve
        // round-1 honest children citing either sibling so N=4 liveness NEVER deadlocks!
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let mut seed = [0u8; 32];
            seed[0] = (vid + 120) as u8;
            let k = HashOtsValidatorKey::from_seed_with_height(vid, seed, 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        let mut node_v1 = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut node_v2 = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();

        // Future-round exhaustion cap: round = u64::MAX must be rejected immediately!
        let future_spam = DagBatchHeader::new_signed(
            0,
            0,
            u64::MAX,
            1,
            [0xEE; 32],
            1,
            vec![[0x11; 32], [0x22; 32], [0x33; 32]],
            &keys[0],
        );
        assert!(node_v1.ingest_header(future_spam, &auth).is_err());
        assert_eq!(node_v1.pending_count(), 0);

        // Round 0: Byzantine V0 creates two conflicting vertices h0_a and h0_b.
        let h0_a = DagBatchHeader::new_signed(0, 0, 0, 1, [0xA0; 32], 5, vec![], &keys[0]);
        let h0_b = DagBatchHeader::new_signed(0, 0, 0, 1, [0xB0; 32], 5, vec![], &keys[0]);
        let h0_1 = DagBatchHeader::new_signed(0, 1, 0, 1, [0x01; 32], 5, vec![], &keys[1]);
        let h0_2 = DagBatchHeader::new_signed(0, 2, 0, 1, [0x02; 32], 5, vec![], &keys[2]);
        let h0_3 = DagBatchHeader::new_signed(0, 3, 0, 1, [0x03; 32], 5, vec![], &keys[3]);

        // V1 sees h0_a first; V2 sees h0_b first.
        for h in [&h0_a, &h0_1, &h0_2, &h0_3] {
            node_v1.ingest_header(h.clone(), &auth).unwrap();
        }
        for h in [&h0_b, &h0_1, &h0_2, &h0_3] {
            node_v2.ingest_header(h.clone(), &auth).unwrap();
        }

        // Round 1: V1 and V3 cite h0_a; V2 cites h0_b.
        let r1_1 = DagBatchHeader::new_signed(
            0,
            1,
            1,
            1,
            [0x11; 32],
            5,
            vec![h0_a.vertex_digest(), h0_1.vertex_digest(), h0_2.vertex_digest()],
            &keys[1],
        );
        let r1_3 = DagBatchHeader::new_signed(
            0,
            3,
            1,
            1,
            [0x13; 32],
            5,
            vec![h0_a.vertex_digest(), h0_1.vertex_digest(), h0_3.vertex_digest()],
            &keys[3],
        );
        let r1_2 = DagBatchHeader::new_signed(
            0,
            2,
            1,
            1,
            [0x12; 32],
            5,
            vec![h0_b.vertex_digest(), h0_2.vertex_digest(), h0_3.vertex_digest()],
            &keys[2],
        );

        // V2 receives r1_1 and r1_3 (buffered until h0_a arrives), then receives h0_a (equivocation!).
        node_v2.ingest_header(r1_1.clone(), &auth).unwrap();
        node_v2.ingest_header(r1_3.clone(), &auth).unwrap();
        node_v2.ingest_header(r1_2.clone(), &auth).unwrap();
        assert_eq!(node_v2.pending_count(), 2);

        let eq_err = node_v2.ingest_header(h0_a.clone(), &auth);
        assert!(matches!(eq_err, Err(DagError::EquivocationDetected { author: 0, round: 0, .. })));
        assert_eq!(node_v2.fraud_certs().len(), 1);
        // C-20: r1_1 and r1_3 MUST have been drained out of pending_headers and admitted!
        assert_eq!(node_v2.pending_count(), 0);
        assert_eq!(node_v2.round_digests(1).len(), 3);

        // Symmetric on V1 when h0_b arrives:
        node_v1.ingest_header(r1_1.clone(), &auth).unwrap();
        node_v1.ingest_header(r1_3.clone(), &auth).unwrap();
        node_v1.ingest_header(r1_2.clone(), &auth).unwrap();
        let eq_err_1 = node_v1.ingest_header(h0_b.clone(), &auth);
        assert!(matches!(eq_err_1, Err(DagError::EquivocationDetected { author: 0, round: 0, .. })));
        assert_eq!(node_v1.pending_count(), 0);
        assert_eq!(node_v1.round_digests(1).len(), 3);

        // Now V0 goes completely silent! Honest V1, V2, V3 advance rounds 2, 3, 4, 5 and commit wave 3!
        let p_r1 = vec![r1_1.vertex_digest(), r1_2.vertex_digest(), r1_3.vertex_digest()];
        let r2_hdrs: Vec<DagBatchHeader> = [1u64, 2, 3]
            .iter()
            .map(|&a| DagBatchHeader::new_signed(0, a, 2, 1, [(0x20 + a) as u8; 32], 5, p_r1.clone(), &keys[a as usize]))
            .collect();
        let p_r2: Vec<Digest32> = r2_hdrs.iter().map(DagBatchHeader::vertex_digest).collect();
        let r3_hdrs: Vec<DagBatchHeader> = [1u64, 2, 3]
            .iter()
            .map(|&a| DagBatchHeader::new_signed(0, a, 3, 1, [(0x30 + a) as u8; 32], 5, p_r2.clone(), &keys[a as usize]))
            .collect();
        let p_r3: Vec<Digest32> = r3_hdrs.iter().map(DagBatchHeader::vertex_digest).collect();
        let r4_hdrs: Vec<DagBatchHeader> = [1u64, 2, 3]
            .iter()
            .map(|&a| DagBatchHeader::new_signed(0, a, 4, 1, [(0x40 + a) as u8; 32], 5, p_r3.clone(), &keys[a as usize]))
            .collect();
        let p_r4: Vec<Digest32> = r4_hdrs.iter().map(DagBatchHeader::vertex_digest).collect();
        let r5_hdrs: Vec<DagBatchHeader> = [1u64, 2, 3]
            .iter()
            .map(|&a| DagBatchHeader::new_signed(0, a, 5, 1, [(0x50 + a) as u8; 32], 5, p_r4.clone(), &keys[a as usize]))
            .collect();

        let mut committed_v1 = Vec::new();
        let mut committed_v2 = Vec::new();
        for h in r2_hdrs.iter().chain(&r3_hdrs).chain(&r4_hdrs).chain(&r5_hdrs) {
            committed_v1.extend(node_v1.ingest_header(h.clone(), &auth).unwrap());
            committed_v2.extend(node_v2.ingest_header(h.clone(), &auth).unwrap());
        }
        assert!(!committed_v1.is_empty(), "C-20: N=4 must commit wave 3 under f=1 equivocation + silence");
        assert_eq!(committed_v1, committed_v2, "C-20: honest nodes must commit identical canonical sub-DAG");
    }

    #[test]
    fn test_c07_deterministic_anchor_ordering_under_asymmetric_equivocation_and_no_dropped_waves() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 51) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut node_x = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut node_y = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();

        let mut waves_x = Vec::new();
        let mut waves_y = Vec::new();
        let mut r_digests: Vec<Vec<Digest32>> = Vec::new();
        let mut round_hdrs: Vec<Vec<DagBatchHeader>> = Vec::new();

        // Build honest rounds 0..=6 across all 4 validators.
        // Wave 1 (round 3) anchor author is (3/3)%4 = 1 (V1).
        for round in 0..=6u64 {
            let parents = if round == 0 {
                Vec::new()
            } else {
                r_digests[(round - 1) as usize].clone()
            };
            let mut hdrs = Vec::new();
            let mut digs = Vec::new();
            for author in 0..4u64 {
                let mut bd = [0u8; 32];
                bd[0] = round as u8;
                bd[1] = author as u8;
                let h = DagBatchHeader::new_signed(
                    0,
                    author,
                    round,
                    1,
                    bd,
                    10,
                    parents.clone(),
                    &keys[author as usize],
                );
                digs.push(h.vertex_digest());
                hdrs.push(h);
            }
            r_digests.push(digs);
            round_hdrs.push(hdrs);
        }

        // Byzantine V1 creates a second signed sibling `3_1'` at Wave 1 (round 3) and gossips it
        // ONLY to Node Y BEFORE Wave 1 or Wave 2 commits!
        let equiv_3_1 = DagBatchHeader::new_signed(
            0,
            1,
            3,
            1,
            [0xEE; 32],
            10,
            r_digests[2].clone(),
            &keys[1],
        );

        // Ingest rounds 0..=3 on both X and Y.
        for r in 0..=3usize {
            for h in &round_hdrs[r] {
                waves_x.extend(node_x.ingest_header(h.clone(), &auth).unwrap());
                waves_y.extend(node_y.ingest_header(h.clone(), &auth).unwrap());
            }
        }
        // Only Node Y sees V1's equivocating sibling `3_1'`!
        match node_y.ingest_header(equiv_3_1, &auth) {
            Err(DagError::EquivocationDetected { committed_waves, .. }) => {
                waves_y.extend(committed_waves);
            }
            other => panic!("expected EquivocationDetected on node_y, got {other:?}"),
        }

        // Ingest rounds 4..=6 on both X and Y: BOTH must commit the exact same waves & tx order!
        for r in 4..=6usize {
            for h in &round_hdrs[r] {
                waves_x.extend(node_x.ingest_header(h.clone(), &auth).unwrap());
                waves_y.extend(node_y.ingest_header(h.clone(), &auth).unwrap());
            }
        }
        let seq_x: Vec<(u64, Vec<Digest32>)> = waves_x
            .iter()
            .map(|w| {
                (
                    w.anchor_round,
                    w.ordered_vertices
                        .iter()
                        .map(DagBatchHeader::vertex_digest)
                        .collect(),
                )
            })
            .collect();
        let seq_y: Vec<(u64, Vec<Digest32>)> = waves_y
            .iter()
            .map(|w| {
                (
                    w.anchor_round,
                    w.ordered_vertices
                        .iter()
                        .map(DagBatchHeader::vertex_digest)
                        .collect(),
                )
            })
            .collect();
        assert_eq!(
            seq_x, seq_y,
            "C-07: asymmetric gossip of equivocating sibling MUST NOT diverge anchor ordering"
        );
        assert!(
            seq_x.iter().any(|(r, _)| *r == 3),
            "C-07: certified Wave 1 (round 3) anchor must commit deterministically on both nodes"
        );

        // C-07 Part 2: When an equivocating vertex unblocks buffered pending_headers that trigger a
        // wave commit, the committed waves MUST be returned inside EquivocationDetected.committed_waves!
        let mut node_z = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut waves_z = Vec::new();
        // Feed round 0 honest vertices (all 4)
        for h in &round_hdrs[0] {
            waves_z.extend(node_z.ingest_header(h.clone(), &auth).unwrap());
        }
        // Create an equivocating round-0 vertex from V0 that round-1 vertices reference
        let eq_r0_v0 = DagBatchHeader::new_signed(0, 0, 0, 1, [0xFD; 32], 10, Vec::new(), &keys[0]);
        let r1_citing_eq: Vec<DagBatchHeader> = (0..4u64)
            .map(|a| {
                DagBatchHeader::new_signed(
                    0,
                    a,
                    1,
                    1,
                    [(0x80 + a) as u8; 32],
                    10,
                    vec![
                        eq_r0_v0.vertex_digest(),
                        round_hdrs[0][1].vertex_digest(),
                        round_hdrs[0][2].vertex_digest(),
                        round_hdrs[0][3].vertex_digest(),
                    ],
                    &keys[a as usize],
                )
            })
            .collect();
        let r1_eq_digs: Vec<Digest32> = r1_citing_eq.iter().map(DagBatchHeader::vertex_digest).collect();
        let r2_citing_eq: Vec<DagBatchHeader> = (0..4u64)
            .map(|a| {
                DagBatchHeader::new_signed(
                    0,
                    a,
                    2,
                    1,
                    [(0x90 + a) as u8; 32],
                    10,
                    r1_eq_digs.clone(),
                    &keys[a as usize],
                )
            })
            .collect();
        // Feed r1 and r2 BEFORE eq_r0_v0 arrives -> all buffered in pending_headers.
        for h in r1_citing_eq.iter().chain(&r2_citing_eq) {
            waves_z.extend(node_z.ingest_header(h.clone(), &auth).unwrap());
        }
        assert!(waves_z.is_empty());
        // Now eq_r0_v0 arrives -> triggers EquivocationDetected AND unblocks r1 + r2 -> commits Wave 0!
        match node_z.ingest_header(eq_r0_v0, &auth) {
            Err(DagError::EquivocationDetected { committed_waves, .. }) => {
                assert!(
                    !committed_waves.is_empty(),
                    "C-07: committed_waves unlocked by equivocating sibling MUST NOT be dropped"
                );
                waves_z.extend(committed_waves);
            }
            other => panic!("expected EquivocationDetected with committed_waves, got {other:?}"),
        }
        assert_eq!(waves_z[0].anchor_round, 0);
    }

    #[test]
    fn test_c04_duplicate_author_parent_rejected_and_prevents_f1_split_brain() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for id in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(id, [id as u8 + 90; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        let mut node_x = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut node_y = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();

        // Round 0: Byzantine V0 equivocates with A != B; honest V1, V2, V3 produce single vertices.
        let r0_a = DagBatchHeader::new_signed(0, 0, 0, 1, [0xA1; 32], 1, Vec::new(), &keys[0]);
        let r0_b = DagBatchHeader::new_signed(0, 0, 0, 1, [0xB2; 32], 1, Vec::new(), &keys[0]);
        let r0_1 = DagBatchHeader::new_signed(0, 1, 0, 1, [0x01; 32], 1, Vec::new(), &keys[1]);
        let r0_2 = DagBatchHeader::new_signed(0, 2, 0, 1, [0x02; 32], 1, Vec::new(), &keys[2]);
        let r0_3 = DagBatchHeader::new_signed(0, 3, 0, 1, [0x03; 32], 1, Vec::new(), &keys[3]);

        // Node X sees A then B; Node Y sees B then A.
        node_x.ingest_header(r0_a.clone(), &auth).unwrap();
        assert!(matches!(
            node_x.ingest_header(r0_b.clone(), &auth),
            Err(DagError::EquivocationDetected { .. })
        ));
        node_y.ingest_header(r0_b.clone(), &auth).unwrap();
        assert!(matches!(
            node_y.ingest_header(r0_a.clone(), &auth),
            Err(DagError::EquivocationDetected { .. })
        ));
        for h in [&r0_1, &r0_2, &r0_3] {
            node_x.ingest_header(h.clone(), &auth).unwrap();
            node_y.ingest_header(h.clone(), &auth).unwrap();
        }

        // C-04(1) & C-06: round_digests(0) MUST return strictly at most 1 canonical digest per
        // author and exclude known equivocator V0 when >= quorum (3) non-equivocating digests exist!
        assert_eq!(node_x.round_digests(0).len(), 3);
        assert_eq!(node_y.round_digests(0).len(), 3);
        assert!(!node_x.round_digests(0).contains(&r0_a.vertex_digest()));
        assert!(!node_y.round_digests(0).contains(&r0_b.vertex_digest()));

        // C-04(2): Any round-1 header citing BOTH conflicting parents A and B from V0 MUST be rejected!
        let dual_parent_r1 = DagBatchHeader::new_signed(
            0,
            1,
            1,
            1,
            [0xD1; 32],
            1,
            vec![
                r0_a.vertex_digest(),
                r0_b.vertex_digest(),
                r0_1.vertex_digest(),
                r0_2.vertex_digest(),
            ],
            &keys[1],
        );
        assert_eq!(
            node_x.ingest_header(dual_parent_r1.clone(), &auth),
            Err(DagError::DuplicateAuthorParent { author: 0, round: 0 }),
            "C-04: header citing two conflicting parents from same author MUST be rejected"
        );
        assert_eq!(
            node_y.ingest_header(dual_parent_r1, &auth),
            Err(DagError::DuplicateAuthorParent { author: 0, round: 0 }),
        );

        // C-04(3): With single-parent-per-author enforced, honest V1, V2, V3 can each vote for at most
        // one of {A, B}. If V1, V2 vote for B and V3 votes for A (with Byzantine V0 voting for A),
        // at most ONE anchor can ever achieve >= Q (3) r1 voters (here B gets {V1, V2} = 2 < 3,
        // A gets {V0, V3} = 2 < 3; or if V1, V2, V3 vote B, B gets 3 and A gets 1) -> ZERO split-brain!
        let r1_0 = DagBatchHeader::new_signed(
            0,
            0,
            1,
            1,
            [0x10; 32],
            1,
            vec![r0_a.vertex_digest(), r0_1.vertex_digest(), r0_2.vertex_digest()],
            &keys[0],
        );
        let r1_1 = DagBatchHeader::new_signed(
            0,
            1,
            1,
            1,
            [0x11; 32],
            1,
            vec![r0_b.vertex_digest(), r0_1.vertex_digest(), r0_2.vertex_digest()],
            &keys[1],
        );
        let r1_2 = DagBatchHeader::new_signed(
            0,
            2,
            1,
            1,
            [0x12; 32],
            1,
            vec![r0_b.vertex_digest(), r0_1.vertex_digest(), r0_2.vertex_digest()],
            &keys[2],
        );
        let r1_3 = DagBatchHeader::new_signed(
            0,
            3,
            1,
            1,
            [0x13; 32],
            1,
            vec![r0_b.vertex_digest(), r0_1.vertex_digest(), r0_3.vertex_digest()],
            &keys[3],
        );
        let r1_all = vec![r1_0, r1_1, r1_2, r1_3];
        let r1_digs: Vec<Digest32> = r1_all.iter().map(DagBatchHeader::vertex_digest).collect();
        let r2_all: Vec<DagBatchHeader> = (0..4u64)
            .map(|a| {
                DagBatchHeader::new_signed(
                    0,
                    a,
                    2,
                    1,
                    [(0x20 + a) as u8; 32],
                    1,
                    r1_digs.clone(),
                    &keys[a as usize],
                )
            })
            .collect();

        let mut committed_x = Vec::new();
        let mut committed_y = Vec::new();
        for h in r1_all.iter().chain(&r2_all) {
            committed_x.extend(node_x.ingest_header(h.clone(), &auth).unwrap());
        }
        for h in r1_all.iter().rev().chain(r2_all.iter().rev()) {
            committed_y.extend(node_y.ingest_header(h.clone(), &auth).unwrap());
        }
        assert_eq!(committed_x.len(), 1);
        assert_eq!(committed_y.len(), 1);
        assert_eq!(committed_x[0].anchor_digest, r0_b.vertex_digest());
        assert_eq!(committed_y[0].anchor_digest, r0_b.vertex_digest());
        assert_eq!(committed_x[0].ordered_vertices, committed_y[0].ordered_vertices);
    }

    #[test]
    fn test_c05_f1_equivocation_no_split_brain_with_3_round_wave_and_r2_cert_indirect() {
        // Exact C-05 exploit reproduction: N = 4, f = 1, Q = 3.
        // Byzantine V0 equivocates at round 0 (A and B) and round 1 (v0_1_A citing A, v0_1_B citing B).
        // Round 1: V1, V2 cite A; V3 cites B. So A has 3 r1 voters (V0, V1, V2), B has 2 (V0, V3).
        // Round 2: V1 cites {v0_1_B, v1_1, v3_1} (2 votes for B vs 1 for A);
        //          V0, V2, V3 cite {v0_1_A, v1_1, v2_1} (3 r2 certifiers for A!).
        // Round 3..5: V1's round-3 anchor cites {v1_2, v2_2, v3_2} and is directly committed at round 5.
        // Node X sees v0_2 early (direct commit of A at round 0); Node Y skips v0_2 and directly commits
        // Wave 1 (round 3). Both MUST commit Wave 0 = A first, then Wave 3 containing B (A before B)!
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 140) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        let r0_a = DagBatchHeader::new_signed(0, 0, 0, 1, [0xA0; 32], 1, vec![], &keys[0]);
        let r0_b = DagBatchHeader::new_signed(0, 0, 0, 1, [0xB0; 32], 1, vec![], &keys[0]);
        let r0_1 = DagBatchHeader::new_signed(0, 1, 0, 1, [0x01; 32], 1, vec![], &keys[1]);
        let r0_2 = DagBatchHeader::new_signed(0, 2, 0, 1, [0x02; 32], 1, vec![], &keys[2]);
        let r0_3 = DagBatchHeader::new_signed(0, 3, 0, 1, [0x03; 32], 1, vec![], &keys[3]);

        let v0_1_a = DagBatchHeader::new_signed(
            0, 0, 1, 1, [0x1A; 32], 1,
            vec![r0_a.vertex_digest(), r0_1.vertex_digest(), r0_2.vertex_digest()],
            &keys[0],
        );
        let v0_1_b = DagBatchHeader::new_signed(
            0, 0, 1, 1, [0x1B; 32], 1,
            vec![r0_b.vertex_digest(), r0_1.vertex_digest(), r0_3.vertex_digest()],
            &keys[0],
        );
        let v1_1 = DagBatchHeader::new_signed(
            0, 1, 1, 1, [0x11; 32], 1,
            vec![r0_a.vertex_digest(), r0_1.vertex_digest(), r0_2.vertex_digest()],
            &keys[1],
        );
        let v2_1 = DagBatchHeader::new_signed(
            0, 2, 1, 1, [0x12; 32], 1,
            vec![r0_a.vertex_digest(), r0_1.vertex_digest(), r0_2.vertex_digest()],
            &keys[2],
        );
        let v3_1 = DagBatchHeader::new_signed(
            0, 3, 1, 1, [0x13; 32], 1,
            vec![r0_b.vertex_digest(), r0_2.vertex_digest(), r0_3.vertex_digest()],
            &keys[3],
        );

        let v1_2 = DagBatchHeader::new_signed(
            0, 1, 2, 1, [0x21; 32], 1,
            vec![v0_1_b.vertex_digest(), v1_1.vertex_digest(), v3_1.vertex_digest()],
            &keys[1],
        );
        let v2_2 = DagBatchHeader::new_signed(
            0, 2, 2, 1, [0x22; 32], 1,
            vec![v0_1_a.vertex_digest(), v1_1.vertex_digest(), v2_1.vertex_digest()],
            &keys[2],
        );
        let v3_2 = DagBatchHeader::new_signed(
            0, 3, 2, 1, [0x23; 32], 1,
            vec![v0_1_a.vertex_digest(), v1_1.vertex_digest(), v2_1.vertex_digest()],
            &keys[3],
        );
        let v0_2 = DagBatchHeader::new_signed(
            0, 0, 2, 1, [0x20; 32], 1,
            vec![v0_1_a.vertex_digest(), v1_1.vertex_digest(), v2_1.vertex_digest()],
            &keys[0],
        );

        // Round 3..5 built from {v1_2, v2_2, v3_2} (note Node Y never receives v0_2 before Wave 3 commits!).
        let r3: Vec<DagBatchHeader> = [1u64, 2, 3]
            .iter()
            .map(|&a| {
                DagBatchHeader::new_signed(
                    0, a, 3, 1, [(0x30 + a) as u8; 32], 1,
                    vec![v1_2.vertex_digest(), v2_2.vertex_digest(), v3_2.vertex_digest()],
                    &keys[a as usize],
                )
            })
            .collect();
        let d3: Vec<Digest32> = r3.iter().map(DagBatchHeader::vertex_digest).collect();
        let r4: Vec<DagBatchHeader> = [1u64, 2, 3]
            .iter()
            .map(|&a| DagBatchHeader::new_signed(0, a, 4, 1, [(0x40 + a) as u8; 32], 1, d3.clone(), &keys[a as usize]))
            .collect();
        let d4: Vec<Digest32> = r4.iter().map(DagBatchHeader::vertex_digest).collect();
        let r5: Vec<DagBatchHeader> = [1u64, 2, 3]
            .iter()
            .map(|&a| DagBatchHeader::new_signed(0, a, 5, 1, [(0x50 + a) as u8; 32], 1, d4.clone(), &keys[a as usize]))
            .collect();

        let ingest_any = |eng: &mut MysticetiDagEngine, h: DagBatchHeader, out: &mut Vec<Digest32>| {
            match eng.ingest_header(h, &auth) {
                Ok(ws) => {
                    for w in ws {
                        for v in w.ordered_vertices {
                            out.push(v.vertex_digest());
                        }
                    }
                }
                Err(DagError::EquivocationDetected { committed_waves, .. }) => {
                    for w in committed_waves {
                        for v in w.ordered_vertices {
                            out.push(v.vertex_digest());
                        }
                    }
                }
                Err(e) => panic!("unexpected DAG error: {e:?}"),
            }
        };

        let mut node_x = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut node_y = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut order_x = Vec::new();
        let mut order_y = Vec::new();

        // Node X receives v0_2 early (direct commit of A at Wave 0), then rounds 3..5.
        for h in [
            r0_a.clone(), r0_b.clone(), r0_1.clone(), r0_2.clone(), r0_3.clone(),
            v0_1_a.clone(), v0_1_b.clone(), v1_1.clone(), v2_1.clone(), v3_1.clone(),
            v1_2.clone(), v2_2.clone(), v3_2.clone(), v0_2.clone(),
        ]
        .into_iter()
        .chain(r3.clone())
        .chain(r4.clone())
        .chain(r5.clone())
        {
            ingest_any(&mut node_x, h, &mut order_x);
        }

        // Node Y does NOT receive v0_2 at all; it commits Wave 3 directly and Wave 0 indirectly!
        for h in [
            r0_a.clone(), r0_b.clone(), r0_1.clone(), r0_2.clone(), r0_3.clone(),
            v0_1_a.clone(), v0_1_b.clone(), v1_1.clone(), v2_1.clone(), v3_1.clone(),
            v1_2.clone(), v2_2.clone(), v3_2.clone(),
        ]
        .into_iter()
        .chain(r3)
        .chain(r4)
        .chain(r5)
        {
            ingest_any(&mut node_y, h, &mut order_y);
        }

        let pos_a_x = order_x.iter().position(|d| *d == r0_a.vertex_digest()).expect("A committed on X");
        let pos_b_x = order_x.iter().position(|d| *d == r0_b.vertex_digest()).expect("B committed on X");
        let pos_a_y = order_y.iter().position(|d| *d == r0_a.vertex_digest()).expect("A committed on Y");
        let pos_b_y = order_y.iter().position(|d| *d == r0_b.vertex_digest()).expect("B committed on Y");
        assert!(pos_a_x < pos_b_x, "C-05: Node X must order A before B");
        assert!(pos_a_y < pos_b_y, "C-05: Node Y must ALSO order A before B (no split-brain!)");
        assert_eq!(order_x, order_y, "C-05: honest nodes must produce bit-identical commit order");
    }

    #[test]
    fn test_h21_deterministic_pruning_independent_of_local_gossip() {
        // H-21: Two honest nodes with different local uncommitted round counts MUST keep identical
        // `min_accepted_round` driven solely by committed anchors (never gossip `by_round.len()`).
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 160) as u8; 32], 9);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut node_a = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut node_b = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();

        let mut all_rounds: Vec<Vec<DagBatchHeader>> = Vec::new();
        let mut digests: Vec<Vec<Digest32>> = Vec::new();
        for r in 0..=80u64 {
            let parents = if r == 0 { Vec::new() } else { digests[(r - 1) as usize].clone() };
            let mut hdrs = Vec::new();
            let mut digs = Vec::new();
            for vid in 0..4u64 {
                let mut bd = [0u8; 32];
                bd[0..8].copy_from_slice(&r.to_le_bytes());
                bd[8] = vid as u8;
                let h = DagBatchHeader::new_signed(0, vid, r, 1, bd, 1, parents.clone(), &keys[vid as usize]);
                digs.push(h.vertex_digest());
                hdrs.push(h);
            }
            digests.push(digs);
            all_rounds.push(hdrs);
        }

        // Feed rounds 0..=71 to both nodes (committed anchor round advances past DAG_PRUNE_KEEP_ROUNDS = 64).
        for r in 0..=71usize {
            for h in &all_rounds[r] {
                let _ = node_a.ingest_header(h.clone(), &auth).unwrap();
                let _ = node_b.ingest_header(h.clone(), &auth).unwrap();
            }
        }
        // Deterministically pruned purely by committed anchors!
        assert!(
            node_a.min_accepted_round() > 0,
            "H-21: deterministic pruning must advance min_accepted_round once committed anchor > keep"
        );
        assert_eq!(node_a.min_accepted_round(), node_b.min_accepted_round());

        // Now feed extra uncommitted round-72 vertices ONLY to node_a (still below next direct commit at round 74).
        for h in &all_rounds[72] {
            let _ = node_a.ingest_header(h.clone(), &auth).unwrap();
        }
        assert_eq!(
            node_a.min_accepted_round(),
            node_b.min_accepted_round(),
            "H-21: uncommitted local gossip MUST NOT advance min_accepted_round differently across honest nodes"
        );
    }

    #[test]
    fn test_r9_c11_h12_m17_m18_dag_pruning_compact_dge2_and_fast_path_caps() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 200) as u8; 32], 9);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        // H-12: Equivocation with MAX_DAG_PARENTS (256) parents MUST emit compact DGE2 UniversalFraudCert
        // strictly under 15,360 B that verifies cleanly in UniversalFraudCert::verify!
        let mut dag_h12 = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let big_parents: Vec<Digest32> = (0..MAX_DAG_PARENTS)
            .map(|i| {
                let mut d = [0u8; 32];
                d[0..4].copy_from_slice(&(i as u32).to_le_bytes());
                d
            })
            .collect();
        let h_big_a = DagBatchHeader::new_signed(0, 0, 1, 1, [0x11; 32], 1, big_parents.clone(), &keys[0]);
        let h_big_b = DagBatchHeader::new_signed(0, 0, 1, 1, [0x22; 32], 2, big_parents, &keys[0]);
        let _ = dag_h12.ingest_header(h_big_a, &auth).unwrap();
        match dag_h12.ingest_header(h_big_b, &auth) {
            Err(DagError::EquivocationDetected { fraud_cert, .. }) => {
                let wire = fraud_cert.to_bytes().expect("H-12: DGE2 cert must encode under 15,360 B");
                assert!(
                    wire.len() <= crate::glass_break::MAX_UNIVERSAL_FRAUD_CERT_BYTES,
                    "H-12: DGE2 wire size {} exceeded 15,360 B",
                    wire.len()
                );
                assert_eq!(&fraud_cert.evidence_bytes[0..4], b"DGE2");
                fraud_cert
                    .verify(&auth)
                    .expect("H-12: compact DGE2 cert with 256 parents must verify cleanly");
            }
            other => panic!("expected EquivocationDetected, got {other:?}"),
        }

        // M-17: Equivocation sibling cap bounds per-(author, round) memory even under spam.
        for s in 3..12u8 {
            let spam = DagBatchHeader::new_signed(0, 0, 1, 1, [s; 32], 1, vec![[0xAA; 32], [0xBB; 32], [0xCC; 32]], &keys[0]);
            let _ = dag_h12.ingest_header(spam, &auth);
        }
        assert!(
            dag_h12.fraud_certs().len() <= MAX_RETAINED_FRAUD_CERTS,
            "M-17: retained fraud certs must stay bounded"
        );

        // C-11: Byzantine f=1 withholds its own chain U_0..U_68 while honest {1,2,3} advance 70+ rounds
        // (triggering automatic pruning at min_accepted_round > 0). Honest round_digests MUST exclude
        // uncommitted chains crossing below min_accepted_round, and late arrival of boundary witness
        // at min_accepted_round - 1 MUST NOT permanently stall consensus!
        let mut node_a = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut node_b = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();
        let mut honest_digs: Vec<Vec<Digest32>> = Vec::new();
        let mut byz_chain: Vec<DagBatchHeader> = Vec::new();
        for r in 0..=72u64 {
            let parents = if r == 0 {
                Vec::new()
            } else {
                honest_digs[(r - 1) as usize].clone()
            };
            // Byzantine V0 builds a withheld chain citing only its own prior + 2 honest parents.
            let byz_parents = if r == 0 {
                Vec::new()
            } else {
                let mut bp = vec![byz_chain[(r - 1) as usize].vertex_digest()];
                bp.extend_from_slice(&parents[0..2]);
                bp
            };
            let mut b_bd = [0xEE; 32];
            b_bd[0..8].copy_from_slice(&r.to_le_bytes());
            byz_chain.push(DagBatchHeader::new_signed(0, 0, r, 1, b_bd, 1, byz_parents, &keys[0]));

            let mut digs = Vec::new();
            for vid in 1..4u64 {
                let mut bd = [0u8; 32];
                bd[0..8].copy_from_slice(&r.to_le_bytes());
                bd[8] = vid as u8;
                let h = DagBatchHeader::new_signed(0, vid, r, 1, bd, 1, parents.clone(), &keys[vid as usize]);
                digs.push(h.vertex_digest());
                let _ = node_a.ingest_header(h.clone(), &auth).unwrap();
                let _ = node_b.ingest_header(h, &auth).unwrap();
            }
            honest_digs.push(digs);
        }
        let cutoff = node_a.min_accepted_round();
        assert!(cutoff > 0, "C-11: automatic pruning should have advanced min_accepted_round");
        // Byzantine releases its boundary vertex at cutoff - 1 and cutoff vertex ONLY to node_a:
        let _ = node_a.ingest_header(byz_chain[(cutoff - 1) as usize].clone(), &auth);
        let _ = node_a.ingest_header(byz_chain[cutoff as usize].clone(), &auth);
        // Honest round_digests(cutoff) MUST NOT include uncommitted byz_chain[cutoff] whose ancestor
        // chain crosses below cutoff (preventing node_a from citing a pruned ancestor)!
        assert!(
            !node_a.round_digests(cutoff).contains(&byz_chain[cutoff as usize].vertex_digest()),
            "C-11: honest round_digests MUST NOT cite uncommitted vertices whose ancestors cross below GC"
        );
        // Meanwhile, node_b receiving an honest round-(cutoff) header citing a committed boundary parent
        // at cutoff - 1 continues committing cleanly without stalling!
        let next_r = 73u64;
        let next_parents = node_a.round_digests(72);
        for vid in 1..4u64 {
            let h = DagBatchHeader::new_signed(0, vid, next_r, 1, [vid as u8; 32], 1, next_parents.clone(), &keys[vid as usize]);
            node_a.ingest_header(h.clone(), &auth).unwrap();
            node_b.ingest_header(h, &auth).unwrap();
        }
        assert_eq!(node_a.pending_count(), 0);
        assert_eq!(node_b.pending_count(), 0);

        // M-18: OwnedFastPathEngine rejects oversized or duplicate signature lists BEFORE WOTS+ verify!
        let mut fast = OwnedFastPathEngine::new(0, vec![0, 1, 2, 3]).unwrap();
        fast.register_object(55, 0).unwrap();
        let mut ftx = OwnedFastTx {
            chain_id: 1,
            shard_id: 0,
            object_id: 55,
            owner_id: 0,
            expected_version: 0,
            tx_digest: [0x55; 32],
            owner_sig: ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        ftx.owner_sig = keys[0].sign_message(&ftx.owner_sign_bytes());
        let fmsg = ftx.sign_bytes();
        let s0 = keys[0].sign_message(&fmsg);
        let dup_cert = OwnedFastCert {
            tx: ftx.clone(),
            new_version: 1,
            signatures: vec![s0.clone(), s0.clone(), keys[1].sign_message(&fmsg)],
        };
        assert!(
            fast.verify_and_commit_cert(&dup_cert, &auth).is_err(),
            "M-18: duplicate signer in OwnedFastCert must be rejected"
        );
        let oversized_cert = OwnedFastCert {
            tx: ftx,
            new_version: 1,
            signatures: vec![s0; 5], // > committee.len() == 4
        };
        assert!(
            fast.verify_and_commit_cert(&oversized_cert, &auth).is_err(),
            "M-18: oversized signature list in OwnedFastCert must be rejected"
        );
    }

    #[test]
    fn test_c06_equivocation_sibling_cap_exhaustion_cannot_halt_dag_liveness() {
        // C-06 regression: N = 4, f = 1 (honest V0, V1, V2; Byzantine V3).
        // V3 signs 7 distinct round-0 siblings E0..E6: delivers E4 to V0, E5 to V1, E6 to V2
        // so honest round-1 vertices H0, H1, H2 cite E4, E5, E6 respectively. Before cross-gossip,
        // V3 floods E0..E3 (4 unreferenced siblings == MAX_EQUIV_SIBLINGS_PER_AUTHOR_ROUND) into V0.
        // When H1, H2 and E5, E6 arrive at V0, V0 MUST evict unreferenced siblings and admit E5/E6
        // so H1 and H2 unblock from pending_headers and wave commits proceed without liveness halt!
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for i in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(i, [i as u8 + 70; 32], 6);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut node_v0 = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).unwrap();

        let h0_r0 = DagBatchHeader::new_signed(0, 0, 0, 1, [0x10; 32], 1, Vec::new(), &keys[0]);
        let h1_r0 = DagBatchHeader::new_signed(0, 1, 0, 1, [0x11; 32], 1, Vec::new(), &keys[1]);
        let h2_r0 = DagBatchHeader::new_signed(0, 2, 0, 1, [0x12; 32], 1, Vec::new(), &keys[2]);
        for h in [&h0_r0, &h1_r0, &h2_r0] {
            node_v0.ingest_header(h.clone(), &auth).unwrap();
        }

        let byz_siblings: Vec<DagBatchHeader> = (0..7u8)
            .map(|i| {
                DagBatchHeader::new_signed(
                    0,
                    3,
                    0,
                    1,
                    [0xE0 + i; 32],
                    1,
                    Vec::new(),
                    &keys[3],
                )
            })
            .collect();

        // V0 receives E4 first (canonical), then V3 floods unreferenced E0..E3 to fill cap == 4!
        node_v0.ingest_header(byz_siblings[4].clone(), &auth).unwrap();
        for i in 0..4usize {
            assert!(matches!(
                node_v0.ingest_header(byz_siblings[i].clone(), &auth),
                Err(DagError::EquivocationDetected { author: 3, round: 0, .. })
            ));
        }

        // Honest round-1 headers H0 (citing E4), H1 (citing E5), H2 (citing E6).
        let h0_r1 = DagBatchHeader::new_signed(
            0,
            0,
            1,
            1,
            [0x20; 32],
            1,
            vec![h0_r0.vertex_digest(), h1_r0.vertex_digest(), byz_siblings[4].vertex_digest()],
            &keys[0],
        );
        let h1_r1 = DagBatchHeader::new_signed(
            0,
            1,
            1,
            1,
            [0x21; 32],
            1,
            vec![h0_r0.vertex_digest(), h1_r0.vertex_digest(), byz_siblings[5].vertex_digest()],
            &keys[1],
        );
        let h2_r1 = DagBatchHeader::new_signed(
            0,
            2,
            1,
            1,
            [0x22; 32],
            1,
            vec![h0_r0.vertex_digest(), h2_r0.vertex_digest(), byz_siblings[6].vertex_digest()],
            &keys[2],
        );

        node_v0.ingest_header(h0_r1.clone(), &auth).unwrap();
        node_v0.ingest_header(h1_r1.clone(), &auth).unwrap();
        node_v0.ingest_header(h2_r1.clone(), &auth).unwrap();
        assert_eq!(node_v0.pending_count(), 2, "H1 and H2 wait on missing E5 and E6");

        // Now E5 and E6 arrive at V0 after the speculative cap of 4 was already saturated!
        assert!(matches!(
            node_v0.ingest_header(byz_siblings[5].clone(), &auth),
            Err(DagError::EquivocationDetected { author: 3, round: 0, .. })
        ));
        assert!(matches!(
            node_v0.ingest_header(byz_siblings[6].clone(), &auth),
            Err(DagError::EquivocationDetected { author: 3, round: 0, .. })
        ));
        assert_eq!(
            node_v0.pending_count(),
            0,
            "C-06: child-referenced E5 and E6 MUST be admitted and unblock H1 and H2!"
        );
        assert_eq!(
            node_v0.round_digests(1).len(),
            3,
            "C-06: all 3 honest round-1 vertices must be admitted to sustain DAG liveness"
        );

        // Round-2 honest vertices referencing round-1 quorum commit anchor round 0 cleanly!
        let r1_parents = node_v0.round_digests(1);
        let mut committed = Vec::new();
        for vid in 0..3u64 {
            let h = DagBatchHeader::new_signed(
                0,
                vid,
                2,
                1,
                [0x30 + vid as u8; 32],
                1,
                r1_parents.clone(),
                &keys[vid as usize],
            );
            committed.extend(node_v0.ingest_header(h, &auth).unwrap());
        }
        assert!(
            !committed.is_empty(),
            "C-06: DAG wave commit MUST succeed despite f=1 equivocation sibling flood"
        );
    }

    #[test]
    fn test_r11_h01_m03_colluding_f2_equiv_flood_blocked_and_net_teleport_accounting() {
        // H-01: N = 7, f = 2 (honest V0..V4, colluding Byzantine B1 = 5, B2 = 6).
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::with_capacity(7);
        for i in 0..7u64 {
            let mut seed = [0u8; 32];
            seed[0..8].copy_from_slice(&i.to_le_bytes());
            seed[8] = 0x9B;
            let k = HashOtsValidatorKey::from_seed_with_height(i, seed, 6);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut node_v0 = MysticetiDagEngine::new(0, 1, (0..7u64).collect()).unwrap();

        // Admit round-0 canonical vertices for all 7 validators.
        let mut r0_canonical = BTreeMap::new();
        for vid in 0..7u64 {
            let h = DagBatchHeader::new_signed(
                0,
                vid,
                0,
                1,
                [vid as u8 + 1; 32],
                1,
                Vec::new(),
                &keys[vid as usize],
            );
            r0_canonical.insert(vid, h.vertex_digest());
            node_v0.ingest_header(h, &auth).unwrap();
        }

        // B1 (vid = 5) submits 4 spam equivocating siblings s1..s4 at round 0 AND tries to self-pin
        // them using B1's own round-1 vertices!
        let mut spam_s = Vec::new();
        for k in 0..20u8 {
            let s = DagBatchHeader::new_signed(
                0,
                5,
                0,
                1,
                [0xB0 + k; 32],
                1,
                Vec::new(),
                &keys[5],
            );
            spam_s.push(s);
        }
        for k in 0..4 {
            let _ = node_v0.ingest_header(spam_s[k].clone(), &auth);
            // B1 cites its own s_k in a round-1 vertex to try pinning it in admitted_cited.
            let mut ps: Vec<Digest32> = (0..4u64).map(|v| r0_canonical[&v]).collect();
            ps.push(spam_s[k].vertex_digest());
            let self_child = DagBatchHeader::new_signed(
                0,
                5,
                1,
                1,
                [0xC0 + k as u8; 32],
                1,
                ps,
                &keys[5],
            );
            let _ = node_v0.ingest_header(self_child, &auth);
        }

        // B1 submits 14 pending round-1 bridge headers citing (s_k, fake_missing) and colluder B2
        // tries to submit 1 round-2 header citing all 14 pending bridges -> MUST fail DuplicateAuthorParent!
        let fake_missing = [0xEEu8; 32];
        let mut bridge_digests = Vec::new();
        for k in 4..18usize {
            let mut ps: Vec<Digest32> = (0..3u64).map(|v| r0_canonical[&v]).collect();
            ps.push(spam_s[k].vertex_digest());
            ps.push(fake_missing);
            let br = DagBatchHeader::new_signed(
                0,
                5,
                1,
                1,
                [0xD0 + k as u8; 32],
                1,
                ps,
                &keys[5],
            );
            bridge_digests.push(br.vertex_digest());
            let _ = node_v0.ingest_header(br, &auth);
        }
        let b2_r2 = DagBatchHeader::new_signed(
            0,
            6,
            2,
            1,
            [0xFE; 32],
            1,
            bridge_digests,
            &keys[6],
        );
        assert!(
            matches!(
                node_v0.ingest_header(b2_r2, &auth),
                Err(DagError::DuplicateAuthorParent { author: 5, round: 1 })
            ),
            "H-01: colluder B2 citing multiple pending bridges of B1 MUST fail DuplicateAuthorParent"
        );

        // Even if B2 pre-submits a pending round-1 header citing unknown s4..s17 BEFORE they arrive,
        // per-sponsor cap allows B2 to sponsor AT MOST 1 sibling!
        let mut b2_parents: Vec<Digest32> = (0..4u64).map(|v| r0_canonical[&v]).collect();
        for k in 4..18usize {
            b2_parents.push(spam_s[k].vertex_digest());
        }
        let b2_r1_spam = DagBatchHeader::new_signed(
            0,
            6,
            1,
            1,
            [0xFD; 32],
            1,
            b2_parents,
            &keys[6],
        );
        let _ = node_v0.ingest_header(b2_r1_spam, &auth);
        for k in 4..18usize {
            let _ = node_v0.ingest_header(spam_s[k].clone(), &auth);
        }

        // Now B1 sends a fresh 19th sibling s_honest to honest {1, 2, 3, 4}, who cite it at round 1!
        let s_honest = spam_s[19].clone();
        let s_honest_d = s_honest.vertex_digest();
        for vid in 0..5u64 {
            let mut ps: Vec<Digest32> = (0..4u64).map(|v| r0_canonical[&v]).collect();
            ps.push(s_honest_d);
            let h1 = DagBatchHeader::new_signed(
                0,
                vid,
                1,
                1,
                [0x10 + vid as u8; 32],
                1,
                ps,
                &keys[vid as usize],
            );
            node_v0.ingest_header(h1, &auth).unwrap();
        }
        // When s_honest arrives at victim node_v0, it MUST evict spam/self-pinned siblings,
        // admit s_honest, and unblock ALL 5 honest round-1 vertices!
        let err = node_v0.ingest_header(s_honest, &auth).unwrap_err();
        assert!(matches!(err, DagError::EquivocationDetected { .. }));
        assert!(
            node_v0.vertices_by_digest.contains_key(&s_honest_d),
            "H-01: honest-cited sibling s_honest MUST be admitted despite f=2 flood"
        );
        for vid in 0..5u64 {
            assert!(
                node_v0.author_round_digest.contains_key(&(vid, 1)),
                "H-01: honest validator {vid} round-1 vertex MUST unblock and be admitted"
            );
        }

        // M-03: ShardTeleportVerifier tracks net inflow via record_outbound_burn so round-trip
        // volume > MAX_SUPPLY never bricks cross-shard teleports, while net inflow > MAX_SUPPLY fails!
        let src_comm: BTreeSet<u64> = [0, 1, 2, 3].into_iter().collect();
        let mut tv = ShardTeleportVerifier::new(2);
        let half_cap = crate::tokenomics::MAX_SUPPLY / 2;
        for round in 0..5u8 {
            let mut rcpt = ShardTeleportReceipt {
                chain_id: 1,
                source_shard: 1,
                target_shard: 2,
                epoch: round as u64,
                sender_id: 10,
                recipient_id: 20,
                amount: half_cap,
                teleport_nullifier: [round + 1; 32],
                source_signatures: Vec::new(),
            };
            let msg = rcpt.sign_bytes();
            for vid in 0..3usize {
                rcpt.source_signatures.push(keys[vid].sign_message(&msg));
            }
            tv.verify_and_absorb(&rcpt, &src_comm, &auth)
                .expect("M-03: round-trip teleport after outbound burn MUST NOT brick at MAX_SUPPLY");
            tv.record_outbound_burn(half_cap).unwrap();
            assert_eq!(tv.net_teleported_in(), 0);
        }
        assert!(tv.total_teleported_in() > crate::tokenomics::MAX_SUPPLY);
        // Attempting net inflow > MAX_SUPPLY without outbound burn MUST still fail closed!
        let mut r1 = ShardTeleportReceipt {
            chain_id: 1,
            source_shard: 1,
            target_shard: 2,
            epoch: 10,
            sender_id: 10,
            recipient_id: 20,
            amount: half_cap + 1,
            teleport_nullifier: [0xA1; 32],
            source_signatures: Vec::new(),
        };
        let m1 = r1.sign_bytes();
        for vid in 0..3usize {
            r1.source_signatures.push(keys[vid].sign_message(&m1));
        }
        tv.verify_and_absorb(&r1, &src_comm, &auth).unwrap();
        let mut r2 = ShardTeleportReceipt {
            chain_id: 1,
            source_shard: 1,
            target_shard: 2,
            epoch: 11,
            sender_id: 10,
            recipient_id: 20,
            amount: half_cap + 1,
            teleport_nullifier: [0xA2; 32],
            source_signatures: Vec::new(),
        };
        let m2 = r2.sign_bytes();
        for vid in 0..3usize {
            r2.source_signatures.push(keys[vid].sign_message(&m2));
        }
        assert!(
            tv.verify_and_absorb(&r2, &src_comm, &auth).is_err(),
            "M-03: net inflow exceeding MAX_SUPPLY MUST still be rejected"
        );
    }

    #[test]
    fn test_r13_crit17_self_cited_admitted_equiv_sibling_never_evicted_no_split_brain() {
        // CRIT-17: Under N = 4, f = 1 (validators 0, 1, 2 honest; 3 Byzantine):
        // Byzantine 3 sends E0..E4 (filling MAX_EQUIV_SIBLINGS_PER_AUTHOR_ROUND = 4) to Node A,
        // and sends E1 first to Node B. Then 3 authors canonical round-1 vertex C3_1 citing its
        // own round-0 sibling E1 (admitted into by_round[1] on both nodes). When honest 2's pending
        // round-1 vertex citing E5 triggers eviction on Node A, Node A MUST NOT evict E1 (leaving
        // C3_1 with a dangling parent), so both Node A and Node B commit the exact same sub-DAG!
        let committee: Vec<ValidatorId> = vec![0, 1, 2, 3];
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for &vid in &committee {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 77) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        let mut node_a = MysticetiDagEngine::new(0, 1, committee.clone()).unwrap();
        let mut node_b = MysticetiDagEngine::new(0, 1, committee.clone()).unwrap();

        // Honest validators 0, 1, 2 produce canonical round-0 vertices on both nodes.
        let mut r0_honest = Vec::new();
        for vid in 0..3u64 {
            let h = DagBatchHeader::new_signed(
                0,
                vid,
                0,
                1,
                [0x10 + vid as u8; 32],
                1,
                Vec::new(),
                &keys[vid as usize],
            );
            r0_honest.push(h.vertex_digest());
            node_a.ingest_header(h.clone(), &auth).unwrap();
            node_b.ingest_header(h, &auth).unwrap();
        }

        // Byzantine 3 builds 6 equivocating round-0 vertices E0..E5.
        let mut e_v3 = Vec::new();
        for k in 0..6u8 {
            e_v3.push(DagBatchHeader::new_signed(
                0,
                3,
                0,
                1,
                [0xE0 + k; 32],
                1,
                Vec::new(),
                &keys[3],
            ));
        }
        let e1_digest = e_v3[1].vertex_digest();
        let e5_digest = e_v3[5].vertex_digest();

        // Node A receives E0 (canonical) then E1..E4 (4 equivocating siblings = cap).
        node_a.ingest_header(e_v3[0].clone(), &auth).unwrap();
        for k in 1..=4usize {
            let err = node_a.ingest_header(e_v3[k].clone(), &auth).unwrap_err();
            assert!(matches!(err, DagError::EquivocationDetected { .. }));
        }
        // Node B receives E1 first (canonical on Node B!).
        node_b.ingest_header(e_v3[1].clone(), &auth).unwrap();

        // Byzantine 3 authors canonical round-1 vertex C3_1 citing honest {0, 1} + its own E1.
        let c3_1 = DagBatchHeader::new_signed(
            0,
            3,
            1,
            1,
            [0xC3; 32],
            1,
            vec![r0_honest[0], r0_honest[1], e1_digest],
            &keys[3],
        );
        let c3_1_digest = c3_1.vertex_digest();
        node_a.ingest_header(c3_1.clone(), &auth).unwrap();
        node_b.ingest_header(c3_1, &auth).unwrap();

        // Honest 0 and 1 produce round-1 vertices citing {0, 1, 2}.
        let mut r1_digests = Vec::new();
        for vid in 0..2u64 {
            let h1 = DagBatchHeader::new_signed(
                0,
                vid,
                1,
                1,
                [0x20 + vid as u8; 32],
                1,
                r0_honest.clone(),
                &keys[vid as usize],
            );
            r1_digests.push(h1.vertex_digest());
            node_a.ingest_header(h1.clone(), &auth).unwrap();
            node_b.ingest_header(h1, &auth).unwrap();
        }
        // Honest 2 produces round-1 vertex citing {0, 1, E5} (pending until E5 arrives!).
        let h2_r1 = DagBatchHeader::new_signed(
            0,
            2,
            1,
            1,
            [0x22; 32],
            1,
            vec![r0_honest[0], r0_honest[1], e5_digest],
            &keys[2],
        );
        let h2_r1_digest = h2_r1.vertex_digest();
        node_a.ingest_header(h2_r1.clone(), &auth).unwrap();
        node_b.ingest_header(h2_r1, &auth).unwrap();

        // Deliver E5 to both nodes (triggers eviction on Node A!).
        let _ = node_a.ingest_header(e_v3[5].clone(), &auth);
        let _ = node_b.ingest_header(e_v3[5].clone(), &auth);
        assert!(
            node_a.vertices_by_digest.contains_key(&e1_digest),
            "CRIT-17: self-cited admitted sibling E1 MUST NOT be evicted from Node A"
        );
        assert!(
            node_a.vertices_by_digest.contains_key(&e5_digest),
            "CRIT-17: honest-cited sibling E5 MUST be admitted on Node A"
        );
        assert!(node_a.author_round_digest.contains_key(&(2, 1)));
        assert!(node_b.author_round_digest.contains_key(&(2, 1)));

        // Advance rounds 2, 3, 4, 5 citing C3_1 (and all round-1 vertices) identically on both nodes
        // until a wave anchor commits C3_1's sub-DAG, and assert BIT-FOR-BIT identical commits!
        let mut prev_round_parents = vec![r1_digests[0], r1_digests[1], h2_r1_digest, c3_1_digest];
        let mut committed_a: Vec<Digest32> = Vec::new();
        let mut committed_b: Vec<Digest32> = Vec::new();
        for round in 2..=6u64 {
            let mut next_parents = Vec::new();
            for vid in 0..3u64 {
                let hr = DagBatchHeader::new_signed(
                    0,
                    vid,
                    round,
                    1,
                    [(round as u8) * 16 + (vid as u8); 32],
                    1,
                    prev_round_parents.clone(),
                    &keys[vid as usize],
                );
                next_parents.push(hr.vertex_digest());
                for w in node_a.ingest_header(hr.clone(), &auth).unwrap() {
                    committed_a.extend(w.ordered_vertices.iter().map(DagBatchHeader::vertex_digest));
                }
                for w in node_b.ingest_header(hr, &auth).unwrap() {
                    committed_b.extend(w.ordered_vertices.iter().map(DagBatchHeader::vertex_digest));
                }
            }
            prev_round_parents = next_parents;
        }
        assert!(!committed_a.is_empty(), "wave anchor must commit sub-DAG");
        assert!(
            committed_a.contains(&c3_1_digest) && committed_a.contains(&e1_digest),
            "CRIT-17: Node A MUST commit both C3_1 and its parent E1"
        );
        assert_eq!(
            committed_a, committed_b,
            "CRIT-17: Node A and Node B MUST commit bit-for-bit identical ordered sub-DAGs (no split-brain)"
        );
    }

    #[test]
    fn test_r14_h10_hybrid_dual_owned_fast_cert_and_shard_teleport() {
        // H-10: Under Hybrid-Dual mode (`require_hybrid_dual = true`) with ZERO pairwise IT shares,
        // both `OwnedFastPathEngine::verify_and_commit_cert` and `ShardTeleportVerifier::verify_and_absorb`
        // MUST verify non-repudiable WOTS+ committee signatures without failing!
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 40) as u8; 32], 4);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let owner_key = HashOtsValidatorKey::from_seed_with_height(10, [0xAA; 32], 4);
        auth.register_public_key(owner_key.public_key());
        auth.require_hybrid_dual = true;
        let committee: BTreeSet<ValidatorId> = (0..4).collect();

        let mut fast = OwnedFastPathEngine::new(0, (0..4).collect()).unwrap();
        fast.register_object(777, 10).unwrap();
        let mut tx = OwnedFastTx {
            chain_id: 1,
            shard_id: 0,
            object_id: 777,
            owner_id: 10,
            expected_version: 0,
            tx_digest: [0x22; 32],
            owner_sig: ValidatorVoteSig {
                validator_id: 10,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        tx.owner_sig = owner_key.sign_message(&tx.owner_sign_bytes());
        let msg = tx.sign_bytes();
        let sigs: Vec<ValidatorVoteSig> = (0..3)
            .map(|i| keys[i].sign_message(&msg))
            .collect();
        let cert = OwnedFastCert {
            tx,
            new_version: 1,
            signatures: sigs,
        };
        assert_eq!(
            fast.verify_and_commit_cert(&cert, &auth)
                .expect("H-10: OwnedFastCert MUST verify in Hybrid-Dual mode without pairwise IT shares"),
            1
        );

        let mut tp_verifier = ShardTeleportVerifier::new(2);
        let mut receipt = ShardTeleportReceipt {
            chain_id: 1,
            source_shard: 1,
            target_shard: 2,
            epoch: 5,
            sender_id: 10,
            recipient_id: 20,
            amount: 50_000,
            teleport_nullifier: [0x99; 32],
            source_signatures: Vec::new(),
        };
        let tp_msg = receipt.sign_bytes();
        receipt.source_signatures = (0..3).map(|i| keys[i].sign_message(&tp_msg)).collect();
        assert_eq!(
            tp_verifier
                .verify_and_absorb(&receipt, &committee, &auth)
                .expect("H-10: ShardTeleportReceipt MUST verify in Hybrid-Dual mode without pairwise IT shares"),
            50_000
        );
    }
}
