//! Three-Tier One-Time Signature Suite (`AuthTier::ItUss`, `AuthTier::OtsHash`, `AuthTier::HybridDual`),
//! RFC 8391-Style WOTS+ Merkle Tree (`VOTS-MT`), Canonical Transactions, and On-Chain Anti-Replay
//! (`SpentLeafRegistry`) for Vernam (`VRNM`).
//!
//! Zero external crates, zero `unsafe` code.
//!
//! # Honest Three-Tier Cryptographic Threat Model
//! 1. **`AuthTier::ItUss` (Pure Information-Theoretic, `P = NP`-Proof)**:
//!    - Uses [`crate::uss_it`] split-verifier degree-`(N - 1)` polynomial signatures over
//!      `F_(2^127 - 1)` with strictly injective 150-byte transaction limb packing (zero hashing).
//!    - Survives **`P = NP`**, unbounded quantum compute, AND **`N - 1` of `N` (99.9%) colluding
//!      validators** ($\Pr[\text{forgery}] = 1 / (2^{127} - 1)$).
//!    - Trade-off: requires delivering each verifier's independent `vk_j` share out-of-band / via
//!      pairwise QKD / TieredKeyMesh before spending.
//! 2. **`AuthTier::OtsHash` (Minicrypt / Post-Quantum Zero-Setup Offline Keygen)**:
//!    - Uses pure-Rust `SHA3-256` (`crate::keccak`) WOTS+ (`n = 32`, `w = 16`, `67` chains) +
//!      Stateful Merkle Signature Tree (`height` in `4..=20`) + Bech32m `vrnm1...` addresses.
//!    - Enables **100% air-gapped offline keygen and receiving with zero prior network contact**;
//!      immune to Shor/quantum and **100% malicious validators** under hash second-preimage resistance.
//!    - Explicitly labeled **Minicrypt** (NOT `P = NP`-proof; zero-setup public-key derivation
//!      mathematically requires a one-way function).
//! 3. **`AuthTier::HybridDual` (Defense-in-Depth Best of Both Worlds)**:
//!    - Binds BOTH an `ItUss` signature AND a `WOTS+` Merkle signature to the exact same
//!      [`UnsignedTx`]. Even if `P = NP` breaks SHA-3, `ItUss` holds unconditionally against `N - 1`
//!      corrupt validators; even with zero prior setup or 100% malicious verifiers, `OtsHash`
//!      prevents forgery and account squatting.

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;

use crate::address::{AddressError, Network, VernamAddress};
use crate::field::zeroize_slice;
use crate::hw_entropy::discover_best_entropy_source;
use crate::keccak::{Sha3_256, ct_eq_32, sha3_256};
use crate::qkd::EntropySource;
use crate::uss_it::{UssError, UssMessageLimbs, UssSignature, UssVerifierKeyStore};

/// WOTS+ digest & chain element size in bytes (`256` bits).
pub const WOTS_N: usize = 32;

/// WOTS+ Winternitz parameter `w = 16` (`4` bits per nibble, `15` chain hash steps).
pub const WOTS_W: usize = 16;

/// Number of base-16 message nibble chains (`256 / 4 = 64`).
pub const WOTS_LEN1: usize = 64;

/// Number of base-16 checksum nibble chains (`floor(log_16(64 * 15)) + 1 = 3`).
pub const WOTS_LEN2: usize = 3;

/// Total number of WOTS+ hash chains per one-time signature (`64 + 3 = 67`).
pub const WOTS_LEN: usize = WOTS_LEN1 + WOTS_LEN2;

/// Minimum supported Merkle tree height (`2^4 = 16` one-time signatures, ideal for tests/ephemeral).
pub const MIN_TREE_HEIGHT: u8 = 4;

/// Maximum supported Merkle tree height (`2^20 = 1,048,576` one-time signatures).
pub const MAX_TREE_HEIGHT: u8 = 20;

/// Default recommended Merkle tree height (`2^10 = 1,024` one-time signatures; ~0.3s offline keygen).
pub const DEFAULT_TREE_HEIGHT: u8 = 10;

/// Current canonical version byte for `OtsPublicKey`, `OtsSignature`, and `UnsignedTx`.
pub const OTS_FORMAT_VERSION: u8 = 1;

/// Exact serialized size of an [`OtsPublicKey`]: `version(1) + height(1) + root(32) + pub_seed(32) = 66` B.
pub const OTS_PUBKEY_BYTES: usize = 66;

/// Exact canonical signing byte length of an [`UnsignedTx`] (`138` bytes, fitting directly inside
/// `UssMessageLimbs` with an 8-byte `slot_id` -> `146 <= 148` bytes with ZERO hashing!).
pub const UNSIGNED_TX_SIGNING_BYTES: usize = 138;

// Domain tags inside 32-byte `OtsAdrs` (RFC 8391 / SPHINCS+-style strict domain separation).
const ADRS_TAG_PRF_KEYGEN: u32 = 0;
const ADRS_TAG_WOTS_CHAIN: u32 = 1;
const ADRS_TAG_WOTS_LTREE: u32 = 2;
const ADRS_TAG_MERKLE_NODE: u32 = 3;

const HASH_PREFIX_PRF: u8 = 0x00;
const HASH_PREFIX_TH: u8 = 0x01;
const HASH_PREFIX_LTREE: u8 = 0x02;
const HASH_PREFIX_MSG: u8 = 0x04;
const HASH_PREFIX_PRF_MSG: u8 = 0x05;

const SPENT_REGISTRY_MAGIC: &[u8; 8] = b"VRNMSL01";
const SPENT_REGISTRY_MAGIC_V2: &[u8; 8] = b"VRNMSL02";

// ============================================================================
// Errors & Unified Enums
// ============================================================================

/// Errors returned by OTS/USS transaction signing, verification, and anti-replay checks.
#[derive(Debug)]
pub enum OtsError {
    /// Tree height outside `MIN_TREE_HEIGHT..=MAX_TREE_HEIGHT`.
    InvalidTreeHeight(u8),
    /// Leaf index `>= 2^tree_height`.
    LeafIndexOutOfRange { leaf_index: u32, max_leaves: u32 },
    /// One-time leaf index has already been spent (replay rejected).
    LeafAlreadySpent {
        sender: VernamAddress,
        leaf_index: u32,
        equivocation: Option<LeafEquivocationAlert>,
    },
    /// Merkle tree has zero unused one-time leaves left (rotate key or sweep to fresh address).
    TreeExhausted,
    /// WOTS+ Merkle root verification failed (forged or tampered signature).
    InvalidSignature,
    /// `sender_pubkey` does not hash to `tx.sender`.
    AddressMismatch,
    /// `tx.chain_id` does not match the verifier's network `chain_id`.
    ChainIdMismatch { expected: u64, got: u64 },
    /// Transaction expired (`expiry_height != 0 && current_height > expiry_height`).
    ExpiredTransaction {
        expiry_height: u64,
        current_height: u64,
    },
    /// Pure-IT `AuthTier::ItUss` verification requires the verifier's [`UssVerifierKeyStore`].
    VerifierShareRequired,
    /// Account policy or enrolled USS store rejected an `AuthTier` downgrade attempt (C-17).
    AuthTierDowngrade {
        required: AuthTier,
        provided: AuthTier,
    },
    /// Underlying Pure-IT USS error.
    Uss(UssError),
    /// Address encoding/decoding error.
    Address(AddressError),
    /// Malformed binary or JSON encoding.
    InvalidEncoding(String),
    /// Corrupt on-disk keystore, WAL, or wrong passphrase.
    CorruptKeystore(String),
    /// Exclusive lockfile contention on keystore directory.
    LockContention(String),
    /// Underlying I/O error.
    Io(std::io::Error),
}

impl fmt::Display for OtsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidTreeHeight(h) => write!(
                f,
                "invalid OTS Merkle tree height {h} (must be in {MIN_TREE_HEIGHT}..={MAX_TREE_HEIGHT})"
            ),
            Self::LeafIndexOutOfRange {
                leaf_index,
                max_leaves,
            } => write!(f, "OTS leaf_index {leaf_index} out of range (max {max_leaves})"),
            Self::LeafAlreadySpent {
                sender,
                leaf_index,
                equivocation,
            } => {
                if equivocation.is_some() {
                    write!(
                        f,
                        "CRITICAL EQUIVOCATION: OTS leaf #{leaf_index} for {sender} signed two distinct transactions"
                    )
                } else {
                    write!(f, "OTS leaf #{leaf_index} for {sender} already spent (replay rejected)")
                }
            }
            Self::TreeExhausted => {
                write!(f, "OTS Merkle tree exhausted: rotate key or sweep to a new address")
            }
            Self::InvalidSignature => write!(f, "WOTS+ Merkle signature verification failed"),
            Self::AddressMismatch => write!(f, "sender public key does not match sender address"),
            Self::ChainIdMismatch { expected, got } => {
                write!(f, "chain_id mismatch: expected {expected}, got {got}")
            }
            Self::ExpiredTransaction {
                expiry_height,
                current_height,
            } => write!(
                f,
                "transaction expired at height {expiry_height} (current {current_height})"
            ),
            Self::VerifierShareRequired => write!(
                f,
                "Pure-IT ItUss transaction requires verifier's UssVerifierKeyStore for verification"
            ),
            Self::AuthTierDowngrade { required, provided } => write!(
                f,
                "AuthTier downgrade rejected: account requires {required:?}, transaction provided {provided:?}"
            ),
            Self::Uss(e) => write!(f, "USS error: {e}"),
            Self::Address(e) => write!(f, "address error: {e}"),
            Self::InvalidEncoding(msg) => write!(f, "invalid OTS encoding: {msg}"),
            Self::CorruptKeystore(msg) => write!(f, "corrupt OTS keystore: {msg}"),
            Self::LockContention(msg) => write!(f, "OTS keystore lock contention: {msg}"),
            Self::Io(e) => write!(f, "OTS I/O error: {e}"),
        }
    }
}

impl Error for OtsError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Uss(e) => Some(e),
            Self::Address(e) => Some(e),
            Self::Io(e) => Some(e),
            _ => None,
        }
    }
}

impl From<UssError> for OtsError {
    fn from(e: UssError) -> Self {
        Self::Uss(e)
    }
}

impl From<AddressError> for OtsError {
    fn from(e: AddressError) -> Self {
        Self::Address(e)
    }
}

impl From<std::io::Error> for OtsError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e)
    }
}

/// Strictly disjoint cryptographic domain separators across all Vernam lanes and protocols.
///
/// Permanently eliminates the historical `AUTH_DOMAIN_P2P_TX (4) == AUTH_DOMAIN_REGISTER (4)` collision!
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TxDomain {
    /// Express Lane public transfer (`1`).
    Express = 1,
    /// Shielded IT-MPC confidential transfer (`payload_hash` commits to blinded proof/shares) (`2`).
    Shielded = 2,
    /// Authenticated private balance / view challenge (`3`).
    BalanceChallenge = 3,
    /// Legacy symmetric key refill (deprecated; kept distinct at `4`).
    RegisterLegacy = 4,
    /// P2P gossiped transaction (`5`, strictly distinct from `RegisterLegacy = 4`).
    P2pTx = 5,
    /// On-chain OTS Merkle tree key-rotation certificate (`payload_hash = new_pubkey_addr`) (`6`).
    KeyRotate = 6,
    /// Validator BFT header / vote / accountable-safety equivocation signing (`7`).
    ValidatorConsensus = 7,
    /// Proof-of-Pad miner commitment & submission authentication (`8`).
    PopCommitment = 8,
}

impl TxDomain {
    #[inline]
    pub const fn to_u8(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::Express),
            2 => Some(Self::Shielded),
            3 => Some(Self::BalanceChallenge),
            4 => Some(Self::RegisterLegacy),
            5 => Some(Self::P2pTx),
            6 => Some(Self::KeyRotate),
            7 => Some(Self::ValidatorConsensus),
            8 => Some(Self::PopCommitment),
            _ => None,
        }
    }
}

/// Explicit security tier for transaction authorization (honest threat-model labeling).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum AuthTier {
    /// Pure Information-Theoretic (`P = NP`-proof) split-verifier polynomial USS over `F_(2^127 - 1)`.
    /// Survives `N - 1` of `N` (99.9%) colluding verifiers with ZERO computational assumptions.
    ItUss = 1,
    /// Minicrypt post-quantum zero-setup offline keygen WOTS+ Merkle OTS over `SHA3-256`.
    /// Survives 100% malicious network under hash second-preimage resistance; zero prior registration.
    OtsHash = 2,
    /// Defense-in-depth combining BOTH `ItUss` (`P = NP`-proof) AND `OtsHash` (zero-setup offline).
    HybridDual = 3,
}

impl AuthTier {
    #[inline]
    pub const fn to_u8(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::ItUss),
            2 => Some(Self::OtsHash),
            3 => Some(Self::HybridDual),
            _ => None,
        }
    }

    /// Short human-readable threat-model label for CLI/UI display.
    #[inline]
    pub const fn threat_model_label(self) -> &'static str {
        match self {
            Self::ItUss => "Pure-IT (P=NP-proof, F_{2^127-1} N-1/N split-verifier USS)",
            Self::OtsHash => "Minicrypt PQ-OTS (Zero-setup offline WOTS+ Merkle / SHA3-256)",
            Self::HybridDual => "Hybrid-Dual (Pure-IT USS + PQ WOTS+ Merkle defense-in-depth)",
        }
    }
}

// ============================================================================
// Structured Domain-Separated OTS Address (`OtsAdrs`) & WOTS+ Core
// ============================================================================

/// 32-byte RFC 8391-style tweakable domain address preventing multi-target and tree-swap attacks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct OtsAdrs {
    pub domain_tag: u32,
    pub layer: u32,
    pub tree_id: u64,
    pub leaf_index: u32,
    pub chain_index: u32,
    pub hash_step: u32,
    pub tree_height_or_node: u32,
}

impl OtsAdrs {
    #[inline]
    pub fn to_bytes(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0..4].copy_from_slice(&self.domain_tag.to_be_bytes());
        out[4..8].copy_from_slice(&self.layer.to_be_bytes());
        out[8..16].copy_from_slice(&self.tree_id.to_be_bytes());
        out[16..20].copy_from_slice(&self.leaf_index.to_be_bytes());
        out[20..24].copy_from_slice(&self.chain_index.to_be_bytes());
        out[24..28].copy_from_slice(&self.hash_step.to_be_bytes());
        out[28..32].copy_from_slice(&self.tree_height_or_node.to_be_bytes());
        out
    }
}

#[inline]
fn prf_secret_chain(sk_seed: &[u8; 32], adrs: &OtsAdrs) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(&[HASH_PREFIX_PRF]);
    h.update(sk_seed);
    h.update(&adrs.to_bytes());
    h.finalize()
}

#[inline]
fn tweakable_hash(pub_seed: &[u8; 32], adrs: &OtsAdrs, data: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(&[HASH_PREFIX_TH]);
    h.update(pub_seed);
    h.update(&adrs.to_bytes());
    h.update(data);
    h.finalize()
}

/// Volatile RAII zeroizing wrapper for transient 32-byte stack secret buffers inside WOTS+ chains
/// (zero `unsafe` in this module; delegates volatile write + SeqCst fence to `crate::field::zeroize_slice`).
struct ZeroizeBuf32([u8; 32]);

impl ZeroizeBuf32 {
    #[inline]
    fn new(val: [u8; 32]) -> Self {
        Self(val)
    }
}

impl Drop for ZeroizeBuf32 {
    #[inline]
    fn drop(&mut self) {
        zeroize_slice(&mut self.0);
    }
}

/// Evaluate WOTS+ chain function starting at step `start` for `steps` iterations.
///
/// All intermediate chain values are held in [`ZeroizeBuf32`] so transient preimage states on the
/// stack are deterministically volatile-zeroized on every iteration and function exit.
fn wots_chain(
    input: &[u8; 32],
    start: u32,
    steps: u32,
    pub_seed: &[u8; 32],
    leaf_index: u32,
    chain_index: u32,
) -> [u8; 32] {
    let mut tmp = ZeroizeBuf32::new(*input);
    for s in start..(start + steps) {
        let adrs = OtsAdrs {
            domain_tag: ADRS_TAG_WOTS_CHAIN,
            leaf_index,
            chain_index,
            hash_step: s,
            ..OtsAdrs::default()
        };
        let next = ZeroizeBuf32::new(tweakable_hash(pub_seed, &adrs, &tmp.0));
        tmp.0 = next.0;
        // `next` drops here and is volatile-zeroized before the next chain step.
    }
    tmp.0
}

/// Split a 32-byte digest into `64` base-16 nibbles + `3` big-endian checksum nibbles (`67` total).
fn wots_digest_to_steps(digest: &[u8; 32]) -> [u32; WOTS_LEN] {
    let mut steps = [0u32; WOTS_LEN];
    let mut csum: u32 = 0;
    for (i, &byte) in digest.iter().enumerate() {
        let hi = (byte >> 4) as u32;
        let lo = (byte & 0x0F) as u32;
        steps[2 * i] = hi;
        steps[2 * i + 1] = lo;
        csum += (15 - hi) + (15 - lo);
    }
    // Maximum csum = 64 * 15 = 960 < 4096 = 16^3 -> fits in 3 base-16 nibbles.
    steps[64] = (csum >> 8) & 0x0F;
    steps[65] = (csum >> 4) & 0x0F;
    steps[66] = csum & 0x0F;
    steps
}

/// Compress 67 WOTS+ chain public endpoints into one 32-byte Merkle leaf digest.
fn compress_wots_pk_leaf(
    pub_seed: &[u8; 32],
    leaf_index: u32,
    endpoints: &[[u8; 32]; WOTS_LEN],
) -> [u8; 32] {
    let adrs = OtsAdrs {
        domain_tag: ADRS_TAG_WOTS_LTREE,
        leaf_index,
        ..OtsAdrs::default()
    };
    let mut h = Sha3_256::new();
    h.update(&[HASH_PREFIX_LTREE]);
    h.update(pub_seed);
    h.update(&adrs.to_bytes());
    for ep in endpoints {
        h.update(ep);
    }
    h.finalize()
}

/// Hash two 32-byte sibling Merkle nodes at level `level` (0 = leaf children) and parent index `parent_idx`.
#[inline]
fn merkle_parent_hash(
    pub_seed: &[u8; 32],
    level: u32,
    parent_idx: u32,
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let adrs = OtsAdrs {
        domain_tag: ADRS_TAG_MERKLE_NODE,
        leaf_index: parent_idx,
        tree_height_or_node: level,
        ..OtsAdrs::default()
    };
    let mut buf = [0u8; 64];
    buf[..32].copy_from_slice(left);
    buf[32..].copy_from_slice(right);
    tweakable_hash(pub_seed, &adrs, &buf)
}

/// Randomized, domain-separated, chain-ID-bound message digest for WOTS+.
fn compute_ots_msg_digest(
    sig_rand: &[u8; 32],
    root: &[u8; 32],
    leaf_index: u32,
    chain_id: u64,
    domain: TxDomain,
    msg: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(&[HASH_PREFIX_MSG]);
    h.update(sig_rand);
    h.update(root);
    h.update(&leaf_index.to_be_bytes());
    h.update(&chain_id.to_be_bytes());
    h.update(&[domain.to_u8()]);
    h.update(msg);
    h.finalize()
}

// ============================================================================
// Keys, Merkle Tree & Signatures
// ============================================================================

/// 66-byte public verification key for a `VOTS-MT` Merkle Signature Tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OtsPublicKey {
    pub version: u8,
    pub tree_height: u8,
    pub root: [u8; 32],
    pub pub_seed: [u8; 32],
}

impl OtsPublicKey {
    /// Total one-time signatures supported by this Merkle tree (`2^tree_height`).
    ///
    /// Returns `0` if `tree_height` is outside `[MIN_TREE_HEIGHT, MAX_TREE_HEIGHT]` to prevent
    /// shift overflow on untrusted public struct fields (L-04).
    #[inline]
    pub const fn max_signatures(&self) -> u32 {
        if self.tree_height < MIN_TREE_HEIGHT || self.tree_height > MAX_TREE_HEIGHT {
            return 0;
        }
        1u32 << self.tree_height
    }

    /// Derive the deterministic offline [`VernamAddress`] committed to this public key.
    pub fn address(&self) -> VernamAddress {
        VernamAddress::from_pubkey_bytes(&self.to_bytes())
    }

    /// Canonical 66-byte big-endian encoding.
    pub fn to_bytes(&self) -> [u8; OTS_PUBKEY_BYTES] {
        let mut out = [0u8; OTS_PUBKEY_BYTES];
        out[0] = self.version;
        out[1] = self.tree_height;
        out[2..34].copy_from_slice(&self.root);
        out[34..66].copy_from_slice(&self.pub_seed);
        out
    }

    /// Deserialize and validate a canonical 66-byte public key.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, OtsError> {
        if bytes.len() != OTS_PUBKEY_BYTES {
            return Err(OtsError::InvalidEncoding(format!(
                "OtsPublicKey len {} != expected {OTS_PUBKEY_BYTES}",
                bytes.len()
            )));
        }
        let version = bytes[0];
        if version != OTS_FORMAT_VERSION {
            return Err(OtsError::InvalidEncoding(format!(
                "unsupported OtsPublicKey version {version}"
            )));
        }
        let tree_height = bytes[1];
        if !(MIN_TREE_HEIGHT..=MAX_TREE_HEIGHT).contains(&tree_height) {
            return Err(OtsError::InvalidTreeHeight(tree_height));
        }
        let mut root = [0u8; 32];
        let mut pub_seed = [0u8; 32];
        root.copy_from_slice(&bytes[2..34]);
        pub_seed.copy_from_slice(&bytes[34..66]);
        Ok(Self {
            version,
            tree_height,
            root,
            pub_seed,
        })
    }
}

/// Air-gapped master secret seed (`sk_seed` + `sk_prf`) for deterministic `VOTS-MT` key derivation.
///
/// Redacted in `Debug`, volatile-zeroized on `Drop`, and non-`Clone` in production/`mainnet` builds
/// (`HIGH-03`) so callers cannot duplicate secret signing material across independent leaf counters.
/// Also derives a cryptographically isolated [`Self::view_key`] so watch-only wallets can scan/query
/// shielded state without burning spend leaves.
#[cfg_attr(all(feature = "bench-sim", not(feature = "mainnet")), derive(Clone))]
pub struct OtsSecretSeed {
    sk_seed: [u8; 32],
    sk_prf: [u8; 32],
}

impl OtsSecretSeed {
    /// Generate fresh 64 bytes of master secret entropy **100% offline** using the best available
    /// hardware QRNG (`/dev/hwrng` / `VRNM_QRNG_DEVICE` + NIST SP 800-90B health test) or OS CSPRNG.
    pub fn generate_offline() -> Self {
        let mut raw = [0u8; 64];
        let mut source = discover_best_entropy_source();
        if source.fill_random(&mut raw).is_err() {
            crate::field::fill_os_random(&mut raw);
        }
        let mut sk_seed = [0u8; 32];
        let mut sk_prf = [0u8; 32];
        sk_seed.copy_from_slice(&raw[..32]);
        sk_prf.copy_from_slice(&raw[32..]);
        zeroize_slice(&mut raw);
        Self { sk_seed, sk_prf }
    }

    /// Deterministically derive `(sk_seed, sk_prf)` from a single 32-byte recovery master seed.
    pub fn from_master_seed(master_seed: &[u8; 32]) -> Self {
        let mut h1 = Sha3_256::new();
        h1.update(b"VRNM_OTS_SK_SEED_V1");
        h1.update(master_seed);
        let sk_seed = h1.finalize();

        let mut h2 = Sha3_256::new();
        h2.update(b"VRNM_OTS_SK_PRF_V1");
        h2.update(master_seed);
        let sk_prf = h2.finalize();

        Self { sk_seed, sk_prf }
    }

    /// Construct from explicit `(sk_seed, sk_prf)` (restricted to test/bench-sim externally;
    /// mainnet builds restrict construction to `pub(crate)` for `OtsKeystoreWal`, `HIGH-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub const fn from_parts(sk_seed: [u8; 32], sk_prf: [u8; 32]) -> Self {
        Self { sk_seed, sk_prf }
    }

    /// Crate-internal constructor for `OtsKeystoreWal` decryption on mainnet builds (`HIGH-03`).
    #[cfg(not(any(test, all(feature = "bench-sim", not(feature = "mainnet")))))]
    pub(crate) const fn from_parts(sk_seed: [u8; 32], sk_prf: [u8; 32]) -> Self {
        Self { sk_seed, sk_prf }
    }

    /// Borrow `sk_seed` (crate-internal for `OtsKeystoreWal` persistence only, `HIGH-03`).
    #[inline]
    pub(crate) fn sk_seed(&self) -> &[u8; 32] {
        &self.sk_seed
    }

    /// Borrow `sk_prf` (crate-internal for `OtsKeystoreWal` persistence only, `HIGH-03`).
    #[inline]
    pub(crate) fn sk_prf(&self) -> &[u8; 32] {
        &self.sk_prf
    }

    /// Derive the deterministic public randomizer `pub_seed` from `sk_seed` (safe to publish).
    pub fn derive_pub_seed(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_OTS_PUB_SEED_V1");
        h.update(&self.sk_seed);
        h.finalize()
    }

    /// Derive a domain-isolated 32-byte view key for watch-only shielded scanning/queries.
    ///
    /// Compromising `view_key` reveals ZERO spend authority and burns ZERO one-time leaves.
    pub fn view_key(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_VIEW_KEY_V1");
        h.update(&self.sk_seed);
        h.finalize()
    }

    /// Deterministic hedge randomizer `sig_rand` for `(leaf_index, chain_id, domain, msg)`.
    ///
    /// Deterministic per `(sk_prf, leaf_index, msg)` so idempotent crash-retries over the EXACT
    /// same `tx_hash` emit the bit-identical signature without leaking a second preimage set!
    pub fn derive_sig_rand(
        &self,
        leaf_index: u32,
        chain_id: u64,
        domain: TxDomain,
        msg: &[u8],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(&[HASH_PREFIX_PRF_MSG]);
        h.update(&self.sk_prf);
        h.update(&leaf_index.to_be_bytes());
        h.update(&chain_id.to_be_bytes());
        h.update(&[domain.to_u8()]);
        h.update(msg);
        h.finalize()
    }
}

impl fmt::Debug for OtsSecretSeed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("OtsSecretSeed([REDACTED])")
    }
}

impl Drop for OtsSecretSeed {
    fn drop(&mut self) {
        zeroize_slice(&mut self.sk_seed);
        zeroize_slice(&mut self.sk_prf);
    }
}

/// Precomputed Stateful Merkle Signature Tree (`VOTS-MT`) enabling $O(H)$ offline signing.
///
/// Stores `2^(H + 1) - 1` public 32-byte nodes in flat heap-indexed layout (`levels[0]` = leaves,
/// `levels[H]` = `[root]`). Contains ZERO secret material (public tree nodes only!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OtsMerkleTree {
    pubkey: OtsPublicKey,
    /// `levels[level]` has length `2^(tree_height - level)`.
    levels: Vec<Vec<[u8; 32]>>,
}

impl OtsMerkleTree {
    /// Build a full Merkle Signature Tree of height `tree_height` (`4..=20`) **100% offline**
    /// from `seed` and `pub_seed`.
    pub fn from_seed(
        seed: &OtsSecretSeed,
        pub_seed: [u8; 32],
        tree_height: u8,
    ) -> Result<Self, OtsError> {
        if !(MIN_TREE_HEIGHT..=MAX_TREE_HEIGHT).contains(&tree_height) {
            return Err(OtsError::InvalidTreeHeight(tree_height));
        }
        let num_leaves = 1usize << tree_height;
        let mut leaves = Vec::with_capacity(num_leaves);

        for leaf_idx in 0..(num_leaves as u32) {
            let mut endpoints = [[0u8; 32]; WOTS_LEN];
            for (chain_idx, ep) in endpoints.iter_mut().enumerate() {
                let adrs = OtsAdrs {
                    domain_tag: ADRS_TAG_PRF_KEYGEN,
                    leaf_index: leaf_idx,
                    chain_index: chain_idx as u32,
                    ..OtsAdrs::default()
                };
                let mut sk_i = prf_secret_chain(&seed.sk_seed, &adrs);
                *ep = wots_chain(&sk_i, 0, (WOTS_W - 1) as u32, &pub_seed, leaf_idx, chain_idx as u32);
                zeroize_slice(&mut sk_i);
            }
            leaves.push(compress_wots_pk_leaf(&pub_seed, leaf_idx, &endpoints));
        }

        let mut levels = Vec::with_capacity(tree_height as usize + 1);
        levels.push(leaves);
        for level in 0..(tree_height as usize) {
            let prev = &levels[level];
            let mut next = Vec::with_capacity(prev.len() / 2);
            for (parent_idx, pair) in prev.chunks_exact(2).enumerate() {
                next.push(merkle_parent_hash(
                    &pub_seed,
                    level as u32,
                    parent_idx as u32,
                    &pair[0],
                    &pair[1],
                ));
            }
            levels.push(next);
        }

        let root = levels[tree_height as usize][0];
        let pubkey = OtsPublicKey {
            version: OTS_FORMAT_VERSION,
            tree_height,
            root,
            pub_seed,
        };
        Ok(Self { pubkey, levels })
    }

    /// Borrow this tree's 66-byte [`OtsPublicKey`].
    #[inline]
    pub fn public_key(&self) -> OtsPublicKey {
        self.pubkey
    }

    /// Deterministic offline [`VernamAddress`] of this tree.
    #[inline]
    pub fn address(&self) -> VernamAddress {
        self.pubkey.address()
    }

    /// Extract the `tree_height` sibling hashes authenticating `leaf_index` up to `root`.
    pub fn auth_path(&self, leaf_index: u32) -> Result<Vec<[u8; 32]>, OtsError> {
        let max_leaves = self.pubkey.max_signatures();
        if leaf_index >= max_leaves {
            return Err(OtsError::LeafIndexOutOfRange {
                leaf_index,
                max_leaves,
            });
        }
        let mut path = Vec::with_capacity(self.pubkey.tree_height as usize);
        let mut idx = leaf_index as usize;
        for level in 0..(self.pubkey.tree_height as usize) {
            let sibling = idx ^ 1;
            path.push(self.levels[level][sibling]);
            idx >>= 1;
        }
        Ok(path)
    }

    /// Sign `msg` by consuming a durably `fsync`-burned [`vernam_persist::OneTimeOtsLeaf`]
    /// capability token minted exclusively by [`vernam_persist::OtsWalStore::burn_leaf_and_fsync`].
    ///
    /// This is the canonical production signing entrypoint (`CRIT-01`): the Rust type system
    /// guarantees that the leaf index was durably persisted before any WOTS+ chain preimage is
    /// revealed, and the move-only token is volatile-zeroized on consumption.
    pub fn sign_with_verified_leaf(
        &self,
        seed: &OtsSecretSeed,
        leaf: vernam_persist::OneTimeOtsLeaf,
        domain: TxDomain,
        chain_id: u64,
        msg: &[u8],
    ) -> Result<OtsSignature, OtsError> {
        leaf.consume_for_signing(|leaf_index_u64, _msg_digest, _tier| {
            let leaf_index = u32::try_from(leaf_index_u64).map_err(|_| OtsError::TreeExhausted)?;
            self.sign_leaf_inner(seed, leaf_index, domain, chain_id, msg)
        })
    }

    /// Idempotent crash-retry signing exclusively for `OtsKeystoreWal` when re-deriving the
    /// exact bit-identical deterministic signature for the immediately preceding WAL-burned
    /// `(leaf_index, tier-bound wal_digest)` pair (`HIGH-03`).
    pub(crate) fn sign_idempotent_wal_retry(
        &self,
        seed: &OtsSecretSeed,
        prev_burned_leaf: u32,
        domain: TxDomain,
        chain_id: u64,
        msg: &[u8],
    ) -> Result<OtsSignature, OtsError> {
        self.sign_leaf_inner(seed, prev_burned_leaf, domain, chain_id, msg)
    }

    /// Sign `msg` using raw `leaf_index` (restricted to test/bench-sim builds externally;
    /// mainnet builds restrict this method to `pub(crate)` so external callers MUST burn via
    /// [`vernam_persist::OtsWalStore`] and call [`Self::sign_with_verified_leaf`]).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn sign_leaf_raw(
        &self,
        seed: &OtsSecretSeed,
        leaf_index: u32,
        domain: TxDomain,
        chain_id: u64,
        msg: &[u8],
    ) -> Result<OtsSignature, OtsError> {
        self.sign_leaf_inner(seed, leaf_index, domain, chain_id, msg)
    }

    /// Crate-internal raw leaf signing for mainnet builds (external callers MUST use
    /// [`Self::sign_with_verified_leaf`] with a [`vernam_persist::OneTimeOtsLeaf`]).
    #[cfg(not(any(test, all(feature = "bench-sim", not(feature = "mainnet")))))]
    pub(crate) fn sign_leaf_raw(
        &self,
        seed: &OtsSecretSeed,
        leaf_index: u32,
        domain: TxDomain,
        chain_id: u64,
        msg: &[u8],
    ) -> Result<OtsSignature, OtsError> {
        self.sign_leaf_inner(seed, leaf_index, domain, chain_id, msg)
    }

    fn sign_leaf_inner(
        &self,
        seed: &OtsSecretSeed,
        leaf_index: u32,
        domain: TxDomain,
        chain_id: u64,
        msg: &[u8],
    ) -> Result<OtsSignature, OtsError> {
        let auth_path = self.auth_path(leaf_index)?;
        let sig_rand = seed.derive_sig_rand(leaf_index, chain_id, domain, msg);
        let digest = compute_ots_msg_digest(
            &sig_rand,
            &self.pubkey.root,
            leaf_index,
            chain_id,
            domain,
            msg,
        );
        let steps = wots_digest_to_steps(&digest);

        let mut wots_sig = [[0u8; 32]; WOTS_LEN];
        for (chain_idx, (&step, dst)) in steps.iter().zip(wots_sig.iter_mut()).enumerate() {
            let adrs = OtsAdrs {
                domain_tag: ADRS_TAG_PRF_KEYGEN,
                leaf_index,
                chain_index: chain_idx as u32,
                ..OtsAdrs::default()
            };
            let mut sk_i = prf_secret_chain(&seed.sk_seed, &adrs);
            *dst = wots_chain(&sk_i, 0, step, &self.pubkey.pub_seed, leaf_index, chain_idx as u32);
            zeroize_slice(&mut sk_i);
        }

        Ok(OtsSignature {
            version: OTS_FORMAT_VERSION,
            tree_height: self.pubkey.tree_height,
            leaf_index,
            sig_rand,
            wots_sig,
            auth_path,
        })
    }

    /// Serialize cached public Merkle nodes for instant reload on restart.
    pub fn to_cache_bytes(&self) -> Vec<u8> {
        let total_nodes: usize = self.levels.iter().map(Vec::len).sum();
        let mut out = Vec::with_capacity(OTS_PUBKEY_BYTES + total_nodes * 32);
        out.extend_from_slice(&self.pubkey.to_bytes());
        for level in &self.levels {
            for node in level {
                out.extend_from_slice(node);
            }
        }
        out
    }

    /// Restore cached Merkle tree nodes, verifying root integrity.
    pub fn from_cache_bytes(bytes: &[u8]) -> Result<Self, OtsError> {
        if bytes.len() < OTS_PUBKEY_BYTES {
            return Err(OtsError::InvalidEncoding("tree cache truncated".into()));
        }
        let pubkey = OtsPublicKey::from_bytes(&bytes[..OTS_PUBKEY_BYTES])?;
        let total_nodes = (1usize << (pubkey.tree_height as usize + 1)) - 1;
        let expected_len = OTS_PUBKEY_BYTES + total_nodes * 32;
        if bytes.len() != expected_len {
            return Err(OtsError::InvalidEncoding(format!(
                "tree cache len {} != expected {expected_len}",
                bytes.len()
            )));
        }
        let mut levels = Vec::with_capacity(pubkey.tree_height as usize + 1);
        let mut cursor = OTS_PUBKEY_BYTES;
        for level in 0..=(pubkey.tree_height as usize) {
            let count = 1usize << (pubkey.tree_height as usize - level);
            let mut nodes = Vec::with_capacity(count);
            for _ in 0..count {
                let mut n = [0u8; 32];
                n.copy_from_slice(&bytes[cursor..cursor + 32]);
                cursor += 32;
                nodes.push(n);
            }
            levels.push(nodes);
        }
        if !ct_eq_32(&levels[pubkey.tree_height as usize][0], &pubkey.root) {
            return Err(OtsError::CorruptKeystore("cached Merkle root mismatch".into()));
        }
        // Authenticate every internal Merkle parent node against its children (L-04) so tampered
        // cache nodes can never produce corrupt auth paths while passing a root-only check.
        for level in 0..(pubkey.tree_height as usize) {
            let parents = &levels[level + 1];
            let children = &levels[level];
            for (parent_idx, parent_node) in parents.iter().enumerate() {
                let expected = merkle_parent_hash(
                    &pubkey.pub_seed,
                    level as u32,
                    parent_idx as u32,
                    &children[parent_idx * 2],
                    &children[parent_idx * 2 + 1],
                );
                if !ct_eq_32(&expected, parent_node) {
                    return Err(OtsError::CorruptKeystore(format!(
                        "cached Merkle internal node mismatch at level {level} idx {parent_idx}"
                    )));
                }
            }
        }
        Ok(Self { pubkey, levels })
    }
}

/// Complete WOTS+ Merkle one-time signature (`2,502` B for `H=10`, `2,694` B for `H=16`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OtsSignature {
    pub version: u8,
    pub tree_height: u8,
    pub leaf_index: u32,
    pub sig_rand: [u8; 32],
    pub wots_sig: [[u8; 32]; WOTS_LEN],
    pub auth_path: Vec<[u8; 32]>,
}

impl OtsSignature {
    /// Expected binary wire size for a given `tree_height`.
    #[inline]
    pub const fn byte_len_for_height(tree_height: u8) -> usize {
        // version(1) + height(1) + leaf_index(4) + sig_rand(32) + 67*32 + height*32
        38 + WOTS_LEN * 32 + (tree_height as usize) * 32
    }

    /// Canonical binary serialization.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::byte_len_for_height(self.tree_height));
        out.push(self.version);
        out.push(self.tree_height);
        out.extend_from_slice(&self.leaf_index.to_be_bytes());
        out.extend_from_slice(&self.sig_rand);
        for chunk in &self.wots_sig {
            out.extend_from_slice(chunk);
        }
        for node in &self.auth_path {
            out.extend_from_slice(node);
        }
        out
    }

    /// Deserialize and strictly validate structural bounds.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, OtsError> {
        if bytes.len() < 38 {
            return Err(OtsError::InvalidEncoding("OtsSignature truncated".into()));
        }
        let version = bytes[0];
        if version != OTS_FORMAT_VERSION {
            return Err(OtsError::InvalidEncoding(format!(
                "unsupported OtsSignature version {version}"
            )));
        }
        let tree_height = bytes[1];
        if !(MIN_TREE_HEIGHT..=MAX_TREE_HEIGHT).contains(&tree_height) {
            return Err(OtsError::InvalidTreeHeight(tree_height));
        }
        let expected_len = Self::byte_len_for_height(tree_height);
        if bytes.len() != expected_len {
            return Err(OtsError::InvalidEncoding(format!(
                "OtsSignature len {} != expected {expected_len}",
                bytes.len()
            )));
        }
        let leaf_index = u32::from_be_bytes(bytes[2..6].try_into().unwrap());
        let max_leaves = 1u32 << tree_height;
        if leaf_index >= max_leaves {
            return Err(OtsError::LeafIndexOutOfRange {
                leaf_index,
                max_leaves,
            });
        }
        let mut sig_rand = [0u8; 32];
        sig_rand.copy_from_slice(&bytes[6..38]);

        let mut cursor = 38;
        let mut wots_sig = [[0u8; 32]; WOTS_LEN];
        for dst in &mut wots_sig {
            dst.copy_from_slice(&bytes[cursor..cursor + 32]);
            cursor += 32;
        }
        let mut auth_path = Vec::with_capacity(tree_height as usize);
        for _ in 0..(tree_height as usize) {
            let mut node = [0u8; 32];
            node.copy_from_slice(&bytes[cursor..cursor + 32]);
            cursor += 32;
            auth_path.push(node);
        }

        Ok(Self {
            version,
            tree_height,
            leaf_index,
            sig_rand,
            wots_sig,
            auth_path,
        })
    }
}

/// Publicly verify a WOTS+ Merkle signature against `pubkey` without any secret key material.
pub fn verify_ots_signature(
    pubkey: &OtsPublicKey,
    domain: TxDomain,
    chain_id: u64,
    msg: &[u8],
    sig: &OtsSignature,
) -> Result<(), OtsError> {
    if sig.version != OTS_FORMAT_VERSION
        || pubkey.version != OTS_FORMAT_VERSION
        || !(MIN_TREE_HEIGHT..=MAX_TREE_HEIGHT).contains(&pubkey.tree_height)
        || sig.tree_height != pubkey.tree_height
        || sig.auth_path.len() != pubkey.tree_height as usize
    {
        return Err(OtsError::InvalidSignature);
    }
    let max_leaves = pubkey.max_signatures();
    if sig.leaf_index >= max_leaves {
        return Err(OtsError::LeafIndexOutOfRange {
            leaf_index: sig.leaf_index,
            max_leaves,
        });
    }

    let digest = compute_ots_msg_digest(
        &sig.sig_rand,
        &pubkey.root,
        sig.leaf_index,
        chain_id,
        domain,
        msg,
    );
    let steps = wots_digest_to_steps(&digest);

    let mut endpoints = [[0u8; 32]; WOTS_LEN];
    for (chain_idx, ((&step, sig_part), ep)) in steps
        .iter()
        .zip(sig.wots_sig.iter())
        .zip(endpoints.iter_mut())
        .enumerate()
    {
        let remaining = (WOTS_W as u32 - 1) - step;
        *ep = wots_chain(
            sig_part,
            step,
            remaining,
            &pubkey.pub_seed,
            sig.leaf_index,
            chain_idx as u32,
        );
    }

    let mut node = compress_wots_pk_leaf(&pubkey.pub_seed, sig.leaf_index, &endpoints);
    let mut idx = sig.leaf_index;
    for (level, sibling) in sig.auth_path.iter().enumerate() {
        let parent_idx = idx >> 1;
        node = if (idx & 1) == 0 {
            merkle_parent_hash(&pubkey.pub_seed, level as u32, parent_idx, &node, sibling)
        } else {
            merkle_parent_hash(&pubkey.pub_seed, level as u32, parent_idx, sibling, &node)
        };
        idx = parent_idx;
    }

    if ct_eq_32(&node, &pubkey.root) {
        Ok(())
    } else {
        Err(OtsError::InvalidSignature)
    }
}

// ============================================================================
// Canonical Unsigned & Signed Transactions (Unified Across All 3 AuthTiers)
// ============================================================================

/// Canonical replay-protected unsigned transaction bound to `chain_id`, `TxDomain`, `sender`,
/// `recipient`, `amount`, `fee`, `nonce`, `expiry_height`, and `payload_hash`.
///
/// For `TxDomain::Shielded`, `amount` is `0` and `payload_hash` commits to the client's blinded
/// IT-MPC proof/shares so authorization never leaks plaintext shielded amounts or recipients.
/// For `TxDomain::KeyRotate`, `recipient` holds the new `VernamAddress` and `payload_hash` commits
/// to the new `OtsPublicKey` / USS commitment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnsignedTx {
    pub version: u8,
    pub chain_id: u64,
    pub domain: TxDomain,
    pub sender: VernamAddress,
    pub recipient: VernamAddress,
    pub amount: u64,
    pub fee: u64,
    pub nonce: u64,
    pub expiry_height: u64,
    pub payload_hash: [u8; 32],
}

impl UnsignedTx {
    /// Construct a standard Express Lane unsigned transaction.
    pub fn express(
        network: Network,
        sender: VernamAddress,
        recipient: VernamAddress,
        amount: u64,
        fee: u64,
        nonce: u64,
        expiry_height: u64,
    ) -> Self {
        Self {
            version: OTS_FORMAT_VERSION,
            chain_id: network.chain_id(),
            domain: TxDomain::Express,
            sender,
            recipient,
            amount,
            fee,
            nonce,
            expiry_height,
            payload_hash: [0u8; 32],
        }
    }

    /// Construct a Shielded Lane unsigned transaction committing to a blinded MPC payload digest
    /// (`amount` set to `0` so zero plaintext amount leaks in the public envelope).
    ///
    /// Note (`C-15`): Because `amount` is hardcoded to `0`, delegated hot sessions cannot track
    /// `max_spend_cap` from this outer envelope alone; `SessionCapTracker` strictly rejects
    /// unproved `UnsignedTx::shielded` spends unless accompanied by a verified MPC spend-cap proof.
    pub fn shielded(
        network: Network,
        sender: VernamAddress,
        blinded_payload_hash: [u8; 32],
        fee: u64,
        nonce: u64,
        expiry_height: u64,
    ) -> Self {
        Self {
            version: OTS_FORMAT_VERSION,
            chain_id: network.chain_id(),
            domain: TxDomain::Shielded,
            sender,
            recipient: VernamAddress::ZERO,
            amount: 0,
            fee,
            nonce,
            expiry_height,
            payload_hash: blinded_payload_hash,
        }
    }

    /// Construct an on-chain key-rotation transaction binding `old_sender` to `new_pubkey`.
    pub fn key_rotate(
        network: Network,
        old_sender: VernamAddress,
        new_pubkey: &OtsPublicKey,
        fee: u64,
        nonce: u64,
        expiry_height: u64,
    ) -> Self {
        let new_addr = new_pubkey.address();
        let pk_hash = sha3_256(&new_pubkey.to_bytes());
        Self {
            version: OTS_FORMAT_VERSION,
            chain_id: network.chain_id(),
            domain: TxDomain::KeyRotate,
            sender: old_sender,
            recipient: new_addr,
            amount: 0,
            fee,
            nonce,
            expiry_height,
            payload_hash: pk_hash,
        }
    }

    /// Canonical 138-byte big-endian representation signed by both `OtsHash` and `ItUss`.
    pub fn canonical_signing_bytes(&self) -> [u8; UNSIGNED_TX_SIGNING_BYTES] {
        let mut out = [0u8; UNSIGNED_TX_SIGNING_BYTES];
        out[0] = self.version;
        out[1] = self.domain.to_u8();
        out[2..10].copy_from_slice(&self.chain_id.to_be_bytes());
        out[10..42].copy_from_slice(self.sender.as_bytes());
        out[42..74].copy_from_slice(self.recipient.as_bytes());
        out[74..82].copy_from_slice(&self.amount.to_be_bytes());
        out[82..90].copy_from_slice(&self.fee.to_be_bytes());
        out[90..98].copy_from_slice(&self.nonce.to_be_bytes());
        out[98..106].copy_from_slice(&self.expiry_height.to_be_bytes());
        out[106..138].copy_from_slice(&self.payload_hash);
        out
    }

    /// Deserialize from canonical 138-byte encoding.
    pub fn from_signing_bytes(bytes: &[u8]) -> Result<Self, OtsError> {
        if bytes.len() != UNSIGNED_TX_SIGNING_BYTES {
            return Err(OtsError::InvalidEncoding(format!(
                "UnsignedTx len {} != expected {UNSIGNED_TX_SIGNING_BYTES}",
                bytes.len()
            )));
        }
        let version = bytes[0];
        if version != OTS_FORMAT_VERSION {
            return Err(OtsError::InvalidEncoding(format!(
                "unsupported UnsignedTx version {version}"
            )));
        }
        let domain = TxDomain::from_u8(bytes[1])
            .ok_or_else(|| OtsError::InvalidEncoding(format!("invalid TxDomain {}", bytes[1])))?;
        let chain_id = u64::from_be_bytes(bytes[2..10].try_into().unwrap());
        let mut sender = [0u8; 32];
        let mut recipient = [0u8; 32];
        let mut payload_hash = [0u8; 32];
        sender.copy_from_slice(&bytes[10..42]);
        recipient.copy_from_slice(&bytes[42..74]);
        let amount = u64::from_be_bytes(bytes[74..82].try_into().unwrap());
        let fee = u64::from_be_bytes(bytes[82..90].try_into().unwrap());
        let nonce = u64::from_be_bytes(bytes[90..98].try_into().unwrap());
        let expiry_height = u64::from_be_bytes(bytes[98..106].try_into().unwrap());
        payload_hash.copy_from_slice(&bytes[106..138]);
        Ok(Self {
            version,
            chain_id,
            domain,
            sender: VernamAddress::from_bytes(sender),
            recipient: VernamAddress::from_bytes(recipient),
            amount,
            fee,
            nonce,
            expiry_height,
            payload_hash,
        })
    }

    /// Canonical signing bytes bound to a specific [`AuthTier`] (closes C-17 AuthTier stripping).
    ///
    /// - `AuthTier::OtsHash` uses the canonical 138-byte encoding.
    /// - `AuthTier::HybridDual` prepends `b"VRNM_HYBRID_DUAL_V1"` so an attacker or relay can
    ///   NEVER strip `uss_sig` from an in-flight `HybridDual` tx and replay the OTS signature
    ///   as a standalone `OtsHash` transaction!
    pub fn canonical_signing_bytes_for_tier(&self, tier: AuthTier) -> Vec<u8> {
        let base = self.canonical_signing_bytes();
        match tier {
            AuthTier::HybridDual => {
                let mut out = Vec::with_capacity(19 + UNSIGNED_TX_SIGNING_BYTES);
                out.extend_from_slice(b"VRNM_HYBRID_DUAL_V1");
                out.extend_from_slice(&base);
                out
            }
            AuthTier::OtsHash | AuthTier::ItUss => base.to_vec(),
        }
    }

    /// Pack `(canonical_signing_bytes || slot_id_be || auth_tier)` = `147` bytes strictly
    /// injectively into [`UssMessageLimbs`] (`10` canonical `F_(2^127 - 1)` elements, ZERO
    /// hashing, `P = NP`-proof!) binding `tier` so `HybridDual` cannot be downgraded to `ItUss`.
    pub fn to_uss_limbs_for_tier(&self, slot_id: u64, tier: AuthTier) -> UssMessageLimbs {
        let mut raw = [0u8; UNSIGNED_TX_SIGNING_BYTES + 9];
        raw[..UNSIGNED_TX_SIGNING_BYTES].copy_from_slice(&self.canonical_signing_bytes());
        raw[UNSIGNED_TX_SIGNING_BYTES..UNSIGNED_TX_SIGNING_BYTES + 8]
            .copy_from_slice(&slot_id.to_be_bytes());
        raw[UNSIGNED_TX_SIGNING_BYTES + 8] = tier.to_u8();
        UssMessageLimbs::pack_bytes_injective(&raw)
            .expect("147 bytes strictly <= USS_MAX_INJECTIVE_BYTES (148)")
    }

    /// Pack `(canonical_signing_bytes || slot_id_be || AuthTier::ItUss)` into [`UssMessageLimbs`].
    pub fn to_uss_limbs(&self, slot_id: u64) -> UssMessageLimbs {
        self.to_uss_limbs_for_tier(slot_id, AuthTier::ItUss)
    }

    /// Deterministic 32-byte transaction identifier (`SHA3_256(b"VRNM_TX_V1" || signing_bytes)`).
    pub fn tx_hash(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_TX_V1");
        h.update(&self.canonical_signing_bytes());
        h.finalize()
    }
}

/// Cryptographic authorization proof attached to a [`SignedTx`] covering all 3 security tiers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TxAuthProof {
    /// Tier 1 (`AuthTier::ItUss`): Pure-IT (`P = NP`-proof) split-verifier polynomial USS over `F_(2^127 - 1)`.
    ItUss { sig: UssSignature },
    /// Tier 2 (`AuthTier::OtsHash`): Minicrypt post-quantum zero-setup WOTS+ Merkle signature.
    OtsHash {
        sender_pubkey: OtsPublicKey,
        sig: OtsSignature,
    },
    /// Tier 3 (`AuthTier::HybridDual`): Both `ItUss` AND `OtsHash` bound to the same `UnsignedTx`.
    HybridDual {
        uss_sig: UssSignature,
        sender_pubkey: OtsPublicKey,
        ots_sig: OtsSignature,
    },
}

impl TxAuthProof {
    #[inline]
    pub const fn tier(&self) -> AuthTier {
        match self {
            Self::ItUss { .. } => AuthTier::ItUss,
            Self::OtsHash { .. } => AuthTier::OtsHash,
            Self::HybridDual { .. } => AuthTier::HybridDual,
        }
    }

    /// Canonical binary encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.push(self.tier().to_u8());
        match self {
            Self::ItUss { sig } => {
                let sb = sig.to_bytes();
                out.extend_from_slice(&(sb.len() as u32).to_be_bytes());
                out.extend_from_slice(&sb);
            }
            Self::OtsHash { sender_pubkey, sig } => {
                out.extend_from_slice(&sender_pubkey.to_bytes());
                let sb = sig.to_bytes();
                out.extend_from_slice(&(sb.len() as u32).to_be_bytes());
                out.extend_from_slice(&sb);
            }
            Self::HybridDual {
                uss_sig,
                sender_pubkey,
                ots_sig,
            } => {
                let ub = uss_sig.to_bytes();
                out.extend_from_slice(&(ub.len() as u32).to_be_bytes());
                out.extend_from_slice(&ub);
                out.extend_from_slice(&sender_pubkey.to_bytes());
                let ob = ots_sig.to_bytes();
                out.extend_from_slice(&(ob.len() as u32).to_be_bytes());
                out.extend_from_slice(&ob);
            }
        }
        out
    }

    /// Deserialize from bytes produced by [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, OtsError> {
        if bytes.is_empty() {
            return Err(OtsError::InvalidEncoding("empty TxAuthProof".into()));
        }
        let tier = AuthTier::from_u8(bytes[0])
            .ok_or_else(|| OtsError::InvalidEncoding(format!("unknown AuthTier {}", bytes[0])))?;
        let mut cursor = 1usize;

        let read_len_prefixed = |cursor: &mut usize| -> Result<&[u8], OtsError> {
            let hdr_end = cursor
                .checked_add(4)
                .ok_or_else(|| OtsError::InvalidEncoding("proof length cursor overflow".into()))?;
            if hdr_end > bytes.len() {
                return Err(OtsError::InvalidEncoding("truncated proof length".into()));
            }
            let len_u32 = u32::from_be_bytes(bytes[*cursor..hdr_end].try_into().unwrap());
            let len = usize::try_from(len_u32)
                .map_err(|_| OtsError::InvalidEncoding("proof length exceeds usize".into()))?;
            *cursor = hdr_end;
            let payload_end = cursor
                .checked_add(len)
                .ok_or_else(|| OtsError::InvalidEncoding("proof payload length overflow".into()))?;
            if payload_end > bytes.len() {
                return Err(OtsError::InvalidEncoding("truncated proof payload".into()));
            }
            let slice = &bytes[*cursor..payload_end];
            *cursor = payload_end;
            Ok(slice)
        };

        let proof = match tier {
            AuthTier::ItUss => {
                let ub = read_len_prefixed(&mut cursor)?;
                let sig = UssSignature::from_bytes(ub)?;
                Self::ItUss { sig }
            }
            AuthTier::OtsHash => {
                let pk_end = cursor
                    .checked_add(OTS_PUBKEY_BYTES)
                    .ok_or_else(|| OtsError::InvalidEncoding("OtsPublicKey offset overflow".into()))?;
                if pk_end > bytes.len() {
                    return Err(OtsError::InvalidEncoding("truncated OtsPublicKey".into()));
                }
                let sender_pubkey = OtsPublicKey::from_bytes(&bytes[cursor..pk_end])?;
                cursor = pk_end;
                let ob = read_len_prefixed(&mut cursor)?;
                let sig = OtsSignature::from_bytes(ob)?;
                Self::OtsHash { sender_pubkey, sig }
            }
            AuthTier::HybridDual => {
                let ub = read_len_prefixed(&mut cursor)?;
                let uss_sig = UssSignature::from_bytes(ub)?;
                let pk_end = cursor
                    .checked_add(OTS_PUBKEY_BYTES)
                    .ok_or_else(|| OtsError::InvalidEncoding("OtsPublicKey offset overflow".into()))?;
                if pk_end > bytes.len() {
                    return Err(OtsError::InvalidEncoding("truncated OtsPublicKey".into()));
                }
                let sender_pubkey = OtsPublicKey::from_bytes(&bytes[cursor..pk_end])?;
                cursor = pk_end;
                let ob = read_len_prefixed(&mut cursor)?;
                let ots_sig = OtsSignature::from_bytes(ob)?;
                Self::HybridDual {
                    uss_sig,
                    sender_pubkey,
                    ots_sig,
                }
            }
        };

        if cursor != bytes.len() {
            return Err(OtsError::InvalidEncoding("trailing bytes in TxAuthProof".into()));
        }
        Ok(proof)
    }
}

/// Complete, transferable, self-authenticating signed Vernam transaction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedTx {
    pub tx: UnsignedTx,
    pub auth: TxAuthProof,
}

impl SignedTx {
    /// Security tier of this signed transaction.
    #[inline]
    pub const fn auth_tier(&self) -> AuthTier {
        self.auth.tier()
    }

    /// Transaction hash (`SHA3-256` of canonical unsigned bytes).
    #[inline]
    pub fn tx_hash(&self) -> [u8; 32] {
        self.tx.tx_hash()
    }

    /// Stateless public verification (for any honest full node or light client without USS shares).
    ///
    /// Succeeds for `AuthTier::OtsHash` and the public `OtsHash` half of `AuthTier::HybridDual`.
    /// For `AuthTier::ItUss`-only transactions, returns `Err(OtsError::VerifierShareRequired)`
    /// because Pure-IT USS verification must check the verifier's private share via
    /// [`Self::verify_full`].
    pub fn verify_public(
        &self,
        expected_chain_id: u64,
        current_height: u64,
    ) -> Result<(), OtsError> {
        self.check_envelope_bounds(expected_chain_id, current_height)?;
        match &self.auth {
            TxAuthProof::ItUss { .. } => Err(OtsError::VerifierShareRequired),
            TxAuthProof::OtsHash { sender_pubkey, sig } => {
                self.verify_ots_part(sender_pubkey, sig, AuthTier::OtsHash)
            }
            TxAuthProof::HybridDual {
                sender_pubkey,
                ots_sig: sig,
                ..
            } => self.verify_ots_part(sender_pubkey, sig, AuthTier::HybridDual),
        }
    }

    /// Full multi-tier verification enforcing:
    /// - `chain_id`, `expiry_height`, and anti-downgrade `AuthTier` policy (C-17),
    /// - `OtsHash` public-key commitment + tier-bound WOTS+ Merkle signature + `SpentLeafRegistry` burn,
    /// - Pure-IT `ItUss` tier-bound polynomial verification + `UssVerifierKeyStore` burn.
    pub fn verify_full(
        &self,
        expected_chain_id: u64,
        current_height: u64,
        uss_store: Option<&mut UssVerifierKeyStore>,
        leaf_registry: Option<&mut SpentLeafRegistry>,
    ) -> Result<(), OtsError> {
        self.verify_full_with_policy(
            expected_chain_id,
            current_height,
            None,
            uss_store,
            leaf_registry,
        )
    }

    /// Full multi-tier verification with an explicit on-chain `required_tier` policy (C-17).
    pub fn verify_full_with_policy(
        &self,
        expected_chain_id: u64,
        current_height: u64,
        required_tier: Option<AuthTier>,
        uss_store: Option<&mut UssVerifierKeyStore>,
        leaf_registry: Option<&mut SpentLeafRegistry>,
    ) -> Result<(), OtsError> {
        self.check_envelope_bounds(expected_chain_id, current_height)?;

        // Enforce explicit account-level required AuthTier policy (forbid downgrade on HybridDual).
        if let Some(req) = required_tier
            && self.auth.tier() != req
        {
            return Err(OtsError::AuthTierDowngrade {
                required: req,
                provided: self.auth.tier(),
            });
        }
        // Also enforce any required tier recorded in the on-chain SpentLeafRegistry.
        if let Some(ref reg) = leaf_registry
            && let Some(req) = reg.required_auth_tier(&self.tx.sender)
            && self.auth.tier() != req
        {
            return Err(OtsError::AuthTierDowngrade {
                required: req,
                provided: self.auth.tier(),
            });
        }
        // H-03: Also enforce any required AuthTier persisted in UssVerifierKeyStore (closing
        // pre-first-spend HybridDual -> ItUss downgrade for air-gapped wallets provisioned via
        // UssVerifierExportBundle).
        if let Some(ref store) = uss_store
            && let Some(req_u8) = store.required_auth_tier_u8(*self.tx.sender.as_bytes())
            && let Some(req) = AuthTier::from_u8(req_u8)
            && self.auth.tier() != req
        {
            return Err(OtsError::AuthTierDowngrade {
                required: req,
                provided: self.auth.tier(),
            });
        }

        match &self.auth {
            TxAuthProof::ItUss { sig } => {
                // C-08: Reject pre-first-spend HybridDual -> ItUss downgrade whenever the on-chain
                // SpentLeafRegistry already records OTS activity for this account (e.g., an
                // OTS-authenticated USS enrollment leaf), forcing HybridDual dual-auth!
                if let Some(ref reg) = leaf_registry
                    && reg.min_unused_leaf(&self.tx.sender) > 0
                {
                    return Err(OtsError::AuthTierDowngrade {
                        required: AuthTier::HybridDual,
                        provided: AuthTier::ItUss,
                    });
                }
                let store = uss_store.ok_or(OtsError::VerifierShareRequired)?;
                let limbs = self.tx.to_uss_limbs_for_tier(sig.slot_id, AuthTier::ItUss);
                store.verify_and_burn(*self.tx.sender.as_bytes(), &limbs, sig)?;
                Ok(())
            }
            TxAuthProof::OtsHash { sender_pubkey, sig } => {
                // C-17: If this validator's USS store has enrolled USS shares for this account,
                // forbid silently downgrading to OtsHash-only (which would bypass Pure-IT USS).
                if let Some(ref store) = uss_store
                    && store.has_enrolled_account(*self.tx.sender.as_bytes())
                {
                    return Err(OtsError::AuthTierDowngrade {
                        required: AuthTier::HybridDual,
                        provided: AuthTier::OtsHash,
                    });
                }
                self.verify_ots_part(sender_pubkey, sig, AuthTier::OtsHash)?;
                if let Some(reg) = leaf_registry {
                    reg.mark_spent(self.tx.sender, sig.leaf_index, self.tx.tx_hash())?;
                }
                Ok(())
            }
            TxAuthProof::HybridDual {
                uss_sig,
                sender_pubkey,
                ots_sig,
            } => {
                // Step 1: Verify Minicrypt OTS signature & address binding bound to HybridDual tier.
                self.verify_ots_part(sender_pubkey, ots_sig, AuthTier::HybridDual)?;
                // Step 2: Check leaf not already spent before mutating USS store.
                if let Some(ref reg) = leaf_registry {
                    reg.check_unspent(self.tx.sender, ots_sig.leaf_index, self.tx.tx_hash())?;
                }
                // Step 3: Strictly FAIL CLOSED when `uss_store` is `None` (closing H-02: a
                // `HybridDual` transaction MUST ALWAYS verify its Pure-IT USS share, never fall
                // back silently to OTS-only!).
                let store = uss_store.ok_or(OtsError::VerifierShareRequired)?;
                let limbs = self
                    .tx
                    .to_uss_limbs_for_tier(uss_sig.slot_id, AuthTier::HybridDual);
                store.verify_and_burn(*self.tx.sender.as_bytes(), &limbs, uss_sig)?;
                // Step 4: Mark OTS leaf permanently spent AND pin `HybridDual` in `leaf_registry`
                // so post-exhaustion `HybridDual -> OtsHash` downgrade is permanently blocked (H-02).
                if let Some(reg) = leaf_registry {
                    reg.mark_spent(self.tx.sender, ots_sig.leaf_index, self.tx.tx_hash())?;
                    reg.set_required_auth_tier(self.tx.sender, AuthTier::HybridDual)?;
                }
                Ok(())
            }
        }
    }

    fn check_envelope_bounds(
        &self,
        expected_chain_id: u64,
        current_height: u64,
    ) -> Result<(), OtsError> {
        // L-16: Reject invalid/unsupported format version on in-memory SignedTx structs too.
        if self.tx.version != OTS_FORMAT_VERSION {
            return Err(OtsError::InvalidEncoding(format!(
                "L-16: unsupported SignedTx version {} (expected {OTS_FORMAT_VERSION})",
                self.tx.version
            )));
        }
        if self.tx.chain_id != expected_chain_id {
            return Err(OtsError::ChainIdMismatch {
                expected: expected_chain_id,
                got: self.tx.chain_id,
            });
        }
        if self.tx.expiry_height != 0 && current_height > self.tx.expiry_height {
            return Err(OtsError::ExpiredTransaction {
                expiry_height: self.tx.expiry_height,
                current_height,
            });
        }
        Ok(())
    }

    fn verify_ots_part(
        &self,
        sender_pubkey: &OtsPublicKey,
        sig: &OtsSignature,
        tier: AuthTier,
    ) -> Result<(), OtsError> {
        if !ct_eq_32(sender_pubkey.address().as_bytes(), self.tx.sender.as_bytes()) {
            return Err(OtsError::AddressMismatch);
        }
        let msg = self.tx.canonical_signing_bytes_for_tier(tier);
        verify_ots_signature(sender_pubkey, self.tx.domain, self.tx.chain_id, &msg, sig)
    }

    /// Canonical binary encoding (`UnsignedTx(138) || TxAuthProof(...)`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let proof_bytes = self.auth.to_bytes();
        let mut out = Vec::with_capacity(UNSIGNED_TX_SIGNING_BYTES + proof_bytes.len());
        out.extend_from_slice(&self.tx.canonical_signing_bytes());
        out.extend_from_slice(&proof_bytes);
        out
    }

    /// Deserialize from bytes produced by [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, OtsError> {
        if bytes.len() <= UNSIGNED_TX_SIGNING_BYTES {
            return Err(OtsError::InvalidEncoding("SignedTx truncated".into()));
        }
        let tx = UnsignedTx::from_signing_bytes(&bytes[..UNSIGNED_TX_SIGNING_BYTES])?;
        let auth = TxAuthProof::from_bytes(&bytes[UNSIGNED_TX_SIGNING_BYTES..])?;
        Ok(Self { tx, auth })
    }
}

// ============================================================================
// On-Chain Spent-Leaf Bitmap & Anti-Replay Registry (`SpentLeafRegistry`)
// ============================================================================

/// Alert emitted if a wallet ever reuses an OTS leaf across two distinct transaction hashes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeafEquivocationAlert {
    pub sender: VernamAddress,
    pub leaf_index: u32,
    pub existing_tx_hash: [u8; 32],
    pub conflicting_tx_hash: [u8; 32],
}

/// Sparse 64-bit-word paged spent-leaf bitmap for a single [`VernamAddress`].
///
/// Only allocates 8 bytes per active block of 64 leaves, keeping steady-state RAM tiny even for
/// `H = 20` (1M-leaf) trees.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SpentLeafBitmap {
    /// `chunk_index (leaf_index / 64) -> 64-bit bitmask of spent leaves`.
    chunks: BTreeMap<u32, u64>,
    /// Highest spent leaf index + 1 (fast-forward hint for offline backup recovery!).
    high_water_mark: u32,
    /// Optional record of `leaf_index -> tx_hash` for equivocation detection.
    tx_hashes: BTreeMap<u32, [u8; 32]>,
}

impl SpentLeafBitmap {
    /// Returns `true` if `leaf_index` is marked spent.
    #[inline]
    pub fn is_spent(&self, leaf_index: u32) -> bool {
        let chunk = leaf_index / 64;
        let bit = leaf_index % 64;
        self.chunks
            .get(&chunk)
            .is_some_and(|&mask| ((mask >> bit) & 1) != 0)
    }

    /// Lowest guaranteed-unspent leaf index strictly above all previously observed leaves.
    #[inline]
    pub fn min_unused_leaf(&self) -> u32 {
        self.high_water_mark
    }

    /// Total number of spent leaves for this address.
    pub fn spent_count(&self) -> u64 {
        self.chunks.values().map(|m| m.count_ones() as u64).sum()
    }

    fn check_unspent(
        &self,
        sender: VernamAddress,
        leaf_index: u32,
        tx_hash: [u8; 32],
    ) -> Result<(), OtsError> {
        if self.is_spent(leaf_index) {
            let equivocation = self.tx_hashes.get(&leaf_index).and_then(|&existing| {
                if !ct_eq_32(&existing, &tx_hash) {
                    Some(LeafEquivocationAlert {
                        sender,
                        leaf_index,
                        existing_tx_hash: existing,
                        conflicting_tx_hash: tx_hash,
                    })
                } else {
                    None
                }
            });
            return Err(OtsError::LeafAlreadySpent {
                sender,
                leaf_index,
                equivocation,
            });
        }
        Ok(())
    }

    fn mark_spent(
        &mut self,
        sender: VernamAddress,
        leaf_index: u32,
        tx_hash: [u8; 32],
    ) -> Result<(), OtsError> {
        self.check_unspent(sender, leaf_index, tx_hash)?;
        let chunk = leaf_index / 64;
        let bit = leaf_index % 64;
        *self.chunks.entry(chunk).or_insert(0) |= 1u64 << bit;
        let next = leaf_index.saturating_add(1);
        if next > self.high_water_mark {
            self.high_water_mark = next;
        }
        self.tx_hashes.insert(leaf_index, tx_hash);
        Ok(())
    }
}

/// On-chain anti-replay registry mapping every [`VernamAddress`] to its [`SpentLeafBitmap`].
///
/// Persists deterministically via [`Self::to_bytes`] / [`Self::from_bytes`] so node restarts
/// NEVER wipe spent-leaf state.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SpentLeafRegistry {
    accounts: BTreeMap<VernamAddress, SpentLeafBitmap>,
    /// Optional per-account minimum required [`AuthTier`] policy (prevents `HybridDual` downgrade).
    required_tiers: BTreeMap<VernamAddress, AuthTier>,
}

impl SpentLeafRegistry {
    /// Pin a mandatory [`AuthTier`] policy for `sender` with strict monotonic non-downgrade
    /// (`L-14`: once pinned to `HybridDual`, refuses downgrade to `OtsHash` or `ItUss`; once
    /// pinned to `ItUss`, refuses downgrade to `OtsHash`; once pinned to `OtsHash`, allows
    /// upgrading to `HybridDual` only).
    pub fn set_required_auth_tier(
        &mut self,
        sender: VernamAddress,
        tier: AuthTier,
    ) -> Result<(), OtsError> {
        if let Some(&existing) = self.required_tiers.get(&sender) {
            let allowed = existing == tier || tier == AuthTier::HybridDual;
            if !allowed {
                return Err(OtsError::AuthTierDowngrade {
                    required: existing,
                    provided: tier,
                });
            }
        }
        self.required_tiers.insert(sender, tier);
        Ok(())
    }

    /// Query the pinned [`AuthTier`] policy for `sender`, if any.
    pub fn required_auth_tier(&self, sender: &VernamAddress) -> Option<AuthTier> {
        self.required_tiers.get(sender).copied()
    }
    /// Returns `true` if `(sender, leaf_index)` has already been permanently spent on-chain.
    pub fn is_spent(&self, sender: &VernamAddress, leaf_index: u32) -> bool {
        self.accounts
            .get(sender)
            .is_some_and(|bm| bm.is_spent(leaf_index))
    }

    /// Return the safe `min_unused_leaf` high-water mark for `sender` (exported in unsigned tx
    /// envelopes so offline cold wallets auto-fast-forward after backup restores!).
    pub fn min_unused_leaf(&self, sender: &VernamAddress) -> u32 {
        self.accounts
            .get(sender)
            .map_or(0, SpentLeafBitmap::min_unused_leaf)
    }

    /// Check that `(sender, leaf_index)` is unspent without mutating state.
    pub fn check_unspent(
        &self,
        sender: VernamAddress,
        leaf_index: u32,
        tx_hash: [u8; 32],
    ) -> Result<(), OtsError> {
        if let Some(bm) = self.accounts.get(&sender) {
            bm.check_unspent(sender, leaf_index, tx_hash)?;
        }
        Ok(())
    }

    /// Mark `(sender, leaf_index)` permanently spent, rejecting replays and flagging equivocation.
    pub fn mark_spent(
        &mut self,
        sender: VernamAddress,
        leaf_index: u32,
        tx_hash: [u8; 32],
    ) -> Result<(), OtsError> {
        self.accounts
            .entry(sender)
            .or_default()
            .mark_spent(sender, leaf_index, tx_hash)
    }

    /// Verify a public `OtsHash` / `HybridDual` [`SignedTx`] and atomically mark its leaf spent.
    pub fn verify_and_mark_spent(
        &mut self,
        signed: &SignedTx,
        expected_chain_id: u64,
        current_height: u64,
    ) -> Result<(), OtsError> {
        signed.verify_full(expected_chain_id, current_height, None, Some(self))
    }

    /// Deterministic binary serialization for crash-safe snapshot persistence (v2 includes
    /// per-account `required_tiers` policies, closing H-03).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(SPENT_REGISTRY_MAGIC_V2);
        out.extend_from_slice(&(self.accounts.len() as u32).to_be_bytes());
        for (addr, bm) in &self.accounts {
            out.extend_from_slice(addr.as_bytes());
            out.extend_from_slice(&bm.high_water_mark.to_be_bytes());
            out.extend_from_slice(&(bm.chunks.len() as u32).to_be_bytes());
            for (&chunk_idx, &mask) in &bm.chunks {
                out.extend_from_slice(&chunk_idx.to_be_bytes());
                out.extend_from_slice(&mask.to_be_bytes());
            }
            out.extend_from_slice(&(bm.tx_hashes.len() as u32).to_be_bytes());
            for (&leaf_idx, hash) in &bm.tx_hashes {
                out.extend_from_slice(&leaf_idx.to_be_bytes());
                out.extend_from_slice(hash);
            }
        }
        out.extend_from_slice(&(self.required_tiers.len() as u32).to_be_bytes());
        for (addr, tier) in &self.required_tiers {
            out.extend_from_slice(addr.as_bytes());
            out.push(tier.to_u8());
        }
        out
    }

    /// Restore from bytes produced by [`Self::to_bytes`] (strict v2 format with `required_tiers`;
    /// rejects legacy v1 `VRNMSL01` blobs without tier pins, `L-15`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, OtsError> {
        if bytes.len() < 12 {
            return Err(OtsError::InvalidEncoding("invalid SpentLeafRegistry header".into()));
        }
        if &bytes[0..8] == SPENT_REGISTRY_MAGIC {
            return Err(OtsError::InvalidEncoding(
                "L-15: legacy VRNMSL01 SpentLeafRegistry format without required_tiers is rejected"
                    .into(),
            ));
        }
        if &bytes[0..8] != SPENT_REGISTRY_MAGIC_V2 {
            return Err(OtsError::InvalidEncoding("invalid SpentLeafRegistry header".into()));
        }
        let is_v2 = true;
        let acct_count = u32::from_be_bytes(bytes[8..12].try_into().unwrap()) as usize;
        let mut cursor = 12usize;
        let mut accounts = BTreeMap::new();

        for _ in 0..acct_count {
            if cursor + 40 > bytes.len() {
                return Err(OtsError::InvalidEncoding("truncated SpentLeafRegistry account".into()));
            }
            let mut raw_addr = [0u8; 32];
            raw_addr.copy_from_slice(&bytes[cursor..cursor + 32]);
            cursor += 32;
            let high_water_mark =
                u32::from_be_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
            cursor += 4;
            let chunk_count =
                u32::from_be_bytes(bytes[cursor..cursor + 4].try_into().unwrap()) as usize;
            cursor += 4;

            let mut chunks = BTreeMap::new();
            let mut max_spent_plus_one = 0u32;
            for _ in 0..chunk_count {
                if cursor + 12 > bytes.len() {
                    return Err(OtsError::InvalidEncoding("truncated bitmap chunk".into()));
                }
                let c_idx = u32::from_be_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
                let mask = u64::from_be_bytes(bytes[cursor + 4..cursor + 12].try_into().unwrap());
                cursor += 12;
                if chunks.insert(c_idx, mask).is_some() {
                    return Err(OtsError::InvalidEncoding(
                        "duplicate chunk index in SpentLeafRegistry".into(),
                    ));
                }
                if mask != 0 {
                    let top_bit = 63 - mask.leading_zeros();
                    let top_leaf = c_idx
                        .checked_mul(64)
                        .and_then(|base| base.checked_add(top_bit))
                        .ok_or_else(|| {
                            OtsError::InvalidEncoding("spent leaf index overflow".into())
                        })?;
                    let needed = top_leaf.saturating_add(1);
                    if needed > max_spent_plus_one {
                        max_spent_plus_one = needed;
                    }
                }
            }

            if cursor + 4 > bytes.len() {
                return Err(OtsError::InvalidEncoding("truncated tx_hashes count".into()));
            }
            let hash_count =
                u32::from_be_bytes(bytes[cursor..cursor + 4].try_into().unwrap()) as usize;
            cursor += 4;
            let mut tx_hashes = BTreeMap::new();
            for _ in 0..hash_count {
                if cursor + 36 > bytes.len() {
                    return Err(OtsError::InvalidEncoding("truncated tx_hash entry".into()));
                }
                let l_idx = u32::from_be_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
                let mut h = [0u8; 32];
                h.copy_from_slice(&bytes[cursor + 4..cursor + 36]);
                cursor += 36;
                if tx_hashes.insert(l_idx, h).is_some() {
                    return Err(OtsError::InvalidEncoding(
                        "duplicate leaf index in SpentLeafRegistry tx_hashes".into(),
                    ));
                }
                // L-15: Cross-verify that every leaf index in `tx_hashes` is set in `chunks` bitmap.
                let chunk_bits = chunks.get(&(l_idx / 64)).copied().unwrap_or(0);
                if (chunk_bits & (1u64 << (l_idx % 64))) == 0 {
                    return Err(OtsError::InvalidEncoding(format!(
                        "L-15: SpentLeafRegistry tx_hashes leaf {l_idx} is not marked spent in chunks bitmap"
                    )));
                }
                let needed = l_idx.saturating_add(1);
                if needed > max_spent_plus_one {
                    max_spent_plus_one = needed;
                }
            }

            // L-05: Enforce high_water_mark >= max_spent_leaf + 1 and reject duplicate accounts.
            if high_water_mark < max_spent_plus_one {
                return Err(OtsError::InvalidEncoding(format!(
                    "SpentLeafRegistry high_water_mark {high_water_mark} < max_spent_leaf + 1 ({max_spent_plus_one})"
                )));
            }
            let addr = VernamAddress::from_bytes(raw_addr);
            if accounts
                .insert(
                    addr,
                    SpentLeafBitmap {
                        chunks,
                        high_water_mark,
                        tx_hashes,
                    },
                )
                .is_some()
            {
                return Err(OtsError::InvalidEncoding(
                    "duplicate address in SpentLeafRegistry".into(),
                ));
            }
        }

        let mut required_tiers = BTreeMap::new();
        if is_v2 {
            if cursor + 4 > bytes.len() {
                return Err(OtsError::InvalidEncoding("truncated required_tiers count".into()));
            }
            let tier_count =
                u32::from_be_bytes(bytes[cursor..cursor + 4].try_into().unwrap()) as usize;
            cursor += 4;
            for _ in 0..tier_count {
                if cursor + 33 > bytes.len() {
                    return Err(OtsError::InvalidEncoding("truncated required_tiers entry".into()));
                }
                let mut raw_addr = [0u8; 32];
                raw_addr.copy_from_slice(&bytes[cursor..cursor + 32]);
                let tier = AuthTier::from_u8(bytes[cursor + 32]).ok_or_else(|| {
                    OtsError::InvalidEncoding("invalid AuthTier in required_tiers".into())
                })?;
                cursor += 33;
                if required_tiers
                    .insert(VernamAddress::from_bytes(raw_addr), tier)
                    .is_some()
                {
                    return Err(OtsError::InvalidEncoding(
                        "duplicate address in SpentLeafRegistry required_tiers".into(),
                    ));
                }
            }
        }

        if cursor != bytes.len() {
            return Err(OtsError::InvalidEncoding("trailing bytes in SpentLeafRegistry".into()));
        }
        Ok(Self {
            accounts,
            required_tiers,
        })
    }
}

// ============================================================================
// Uniform Signer / Verifier Integration Traits (Aligned with MPC & Consensus)
// ============================================================================

/// Uniform signing trait implemented by crash-safe offline keystores.
pub trait VernamSigner {
    fn auth_tier(&self) -> AuthTier;
    fn address(&self) -> VernamAddress;
    fn remaining_signatures(&self) -> u32;
    fn sign_tx(&mut self, tx: &UnsignedTx, min_onchain_leaf: Option<u32>) -> Result<SignedTx, OtsError>;
}

/// Uniform transaction authorization verifier trait for Express BFT, Shielded MPC, P2P, and RPC.
pub trait VernamAuthVerifier {
    fn verify_signed_tx(
        &mut self,
        tx: &SignedTx,
        expected_chain_id: u64,
        current_height: u64,
    ) -> Result<(), OtsError>;
}

/// Ready-to-wire multi-tier verifier combining an on-chain [`SpentLeafRegistry`] with an optional
/// per-verifier Pure-IT [`UssVerifierKeyStore`].
#[derive(Debug, Default)]
pub struct MultiTierAuthVerifier {
    pub leaf_registry: SpentLeafRegistry,
    pub uss_store: Option<UssVerifierKeyStore>,
}

impl MultiTierAuthVerifier {
    /// Create a stateless-public OTS verifier (holds zero USS shares).
    pub fn public_ots_only() -> Self {
        Self {
            leaf_registry: SpentLeafRegistry::default(),
            uss_store: None,
        }
    }

    /// Create a full validator verifier holding this validator's independent Pure-IT USS share store.
    pub fn with_uss_store(uss_store: UssVerifierKeyStore) -> Self {
        Self {
            leaf_registry: SpentLeafRegistry::default(),
            uss_store: Some(uss_store),
        }
    }
}

impl VernamAuthVerifier for MultiTierAuthVerifier {
    fn verify_signed_tx(
        &mut self,
        tx: &SignedTx,
        expected_chain_id: u64,
        current_height: u64,
    ) -> Result<(), OtsError> {
        tx.verify_full(
            expected_chain_id,
            current_height,
            self.uss_store.as_mut(),
            Some(&mut self.leaf_registry),
        )
    }
}

/// Canonical domain-separated message bytes signed by an account owner (`TxDomain::KeyRotate`)
/// to cryptographically authorize installing a Pure-IT [`crate::uss_it::UssVerifierShare`] on
/// target verifier `verifier_x`.
///
/// Prevents unauthenticated `POST /uss/share` hijacking or slot-squatting DoS against any
/// `vrnm1...` address.
pub fn uss_share_enrollment_message(verifier_x: u64, share_bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(18 + 8 + share_bytes.len());
    out.extend_from_slice(b"VRNM_USS_ENROLL_V1");
    out.extend_from_slice(&verifier_x.to_be_bytes());
    out.extend_from_slice(share_bytes);
    out
}

/// Verify an owner's `TxDomain::KeyRotate` WOTS+ authorization proof for enrolling a Pure-IT
/// [`crate::uss_it::UssVerifierShare`], burn the enrollment OTS leaf in `leaf_registry`, and
/// immediately pin `AuthTier::HybridDual` for the account (closing C-08 pre-first-spend
/// `HybridDual -> ItUss` downgrade).
pub fn verify_and_record_uss_share_enrollment(
    owner_pubkey: &OtsPublicKey,
    owner_sig: &OtsSignature,
    chain_id: u64,
    verifier_x: u64,
    share_bytes: &[u8],
    leaf_registry: &mut SpentLeafRegistry,
) -> Result<VernamAddress, OtsError> {
    let msg = uss_share_enrollment_message(verifier_x, share_bytes);
    verify_ots_signature(owner_pubkey, TxDomain::KeyRotate, chain_id, &msg, owner_sig)?;
    let sender = owner_pubkey.address();
    let enroll_digest = sha3_256(&msg);
    leaf_registry.mark_spent(sender, owner_sig.leaf_index, enroll_digest)?;
    leaf_registry.set_required_auth_tier(sender, AuthTier::HybridDual)?;
    Ok(sender)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::uss_it::{UssParams, UssSigningSlot};

    #[test]
    fn test_wots_chain_zeroize_buf_clears_stack_buffer_and_is_deterministic() {
        let mut raw = [0xA5u8; 32];
        zeroize_slice(&mut raw);
        assert_eq!(raw, [0u8; 32]);

        let mut buf = ZeroizeBuf32::new([0x5Au8; 32]);
        assert_eq!(buf.0, [0x5Au8; 32]);
        zeroize_slice(&mut buf.0);
        assert_eq!(buf.0, [0u8; 32]);

        let pub_seed = [0x33u8; 32];
        let input = [0x77u8; 32];
        let full = wots_chain(&input, 0, 15, &pub_seed, 0, 0);
        let mid = wots_chain(&input, 0, 7, &pub_seed, 0, 0);
        let resumed = wots_chain(&mid, 7, 8, &pub_seed, 0, 0);
        assert_eq!(full, resumed, "RAII zeroized wots_chain must preserve exact chain composition");
    }

    #[test]
    fn test_wots_merkle_offline_keygen_sign_verify_and_tamper_rejection() {
        let seed = OtsSecretSeed::from_master_seed(&[0x11u8; 32]);
        let pub_seed = seed.derive_pub_seed();
        let tree = OtsMerkleTree::from_seed(&seed, pub_seed, 4).expect("build H=4 tree");
        let pk = tree.public_key();
        let sender = tree.address();
        let recipient = VernamAddress::from_bytes([0x22u8; 32]);

        // View key must be non-zero and distinct from sk_seed/pub_seed.
        let vk = seed.view_key();
        assert_ne!(vk, *seed.sk_seed());
        assert_ne!(vk, pub_seed);

        let tx = UnsignedTx::express(Network::Mainnet, sender, recipient, 500, 10_000, 1, 1_000);
        let msg = tx.canonical_signing_bytes();
        let sig = tree
            .sign_leaf_raw(&seed, 3, tx.domain, tx.chain_id, &msg)
            .expect("sign leaf 3");
        assert_eq!(sig.to_bytes().len(), OtsSignature::byte_len_for_height(4));

        // Valid verification passes.
        verify_ots_signature(&pk, tx.domain, tx.chain_id, &msg, &sig).expect("verify ok");

        // Binary roundtrip of SignedTx passes.
        let signed = SignedTx {
            tx: tx.clone(),
            auth: TxAuthProof::OtsHash {
                sender_pubkey: pk,
                sig: sig.clone(),
            },
        };
        let wire = signed.to_bytes();
        let decoded = SignedTx::from_bytes(&wire).expect("decode SignedTx");
        assert_eq!(decoded, signed);
        decoded.verify_public(Network::Mainnet.chain_id(), 500).unwrap();

        // Wrong chain_id rejected (testnet vs mainnet replay protection!).
        assert!(matches!(
            decoded.verify_public(Network::Testnet.chain_id(), 500),
            Err(OtsError::ChainIdMismatch { .. })
        ));

        // Expired tx rejected.
        assert!(matches!(
            decoded.verify_public(Network::Mainnet.chain_id(), 1_001),
            Err(OtsError::ExpiredTransaction { .. })
        ));

        // Wrong domain rejected (strict domain separation!).
        assert!(matches!(
            verify_ots_signature(&pk, TxDomain::P2pTx, tx.chain_id, &msg, &sig),
            Err(OtsError::InvalidSignature)
        ));

        // Tampered amount rejected.
        let mut tampered_tx = tx.clone();
        tampered_tx.amount = 501;
        let tampered_signed = SignedTx {
            tx: tampered_tx,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: pk,
                sig: sig.clone(),
            },
        };
        assert!(matches!(
            tampered_signed.verify_public(Network::Mainnet.chain_id(), 500),
            Err(OtsError::InvalidSignature)
        ));

        // Tampered auth_path bit rejected.
        let mut bad_sig = sig.clone();
        bad_sig.auth_path[0][0] ^= 0x01;
        assert!(matches!(
            verify_ots_signature(&pk, tx.domain, tx.chain_id, &msg, &bad_sig),
            Err(OtsError::InvalidSignature)
        ));

        // Wrong sender address for pubkey rejected with AddressMismatch.
        let mut wrong_sender = tx.clone();
        wrong_sender.sender = recipient;
        let bad_addr_signed = SignedTx {
            tx: wrong_sender,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: pk,
                sig,
            },
        };
        assert!(matches!(
            bad_addr_signed.verify_public(Network::Mainnet.chain_id(), 500),
            Err(OtsError::AddressMismatch)
        ));

        // Cache serialization roundtrip matches exact tree.
        let cache = tree.to_cache_bytes();
        let restored = OtsMerkleTree::from_cache_bytes(&cache).expect("restore cache");
        assert_eq!(restored, tree);
    }

    #[test]
    fn test_h10_production_tree_keygen_and_verify() {
        // Default H=10 (1,024 one-time signatures) offline keygen & verification.
        let seed = OtsSecretSeed::from_master_seed(&[0x99u8; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), DEFAULT_TREE_HEIGHT)
            .expect("build H=10 tree");
        assert_eq!(tree.public_key().max_signatures(), 1_024);

        let tx = UnsignedTx::express(
            Network::Testnet,
            tree.address(),
            VernamAddress::from_bytes([0x55u8; 32]),
            12_345,
            1_000,
            0,
            0,
        );
        let sig = tree
            .sign_leaf_raw(
                &seed,
                1023,
                tx.domain,
                tx.chain_id,
                &tx.canonical_signing_bytes(),
            )
            .expect("sign last leaf");
        verify_ots_signature(
            &tree.public_key(),
            tx.domain,
            tx.chain_id,
            &tx.canonical_signing_bytes(),
            &sig,
        )
        .expect("verify H=10 leaf 1023");
    }

    #[test]
    fn test_spent_leaf_registry_anti_replay_equivocation_and_persistence() {
        let seed = OtsSecretSeed::from_master_seed(&[0x33u8; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
        let pk = tree.public_key();
        let sender = tree.address();
        let recip_a = VernamAddress::from_bytes([0xA1u8; 32]);
        let recip_b = VernamAddress::from_bytes([0xB2u8; 32]);

        let tx1 = UnsignedTx::express(Network::Mainnet, sender, recip_a, 100, 10, 0, 0);
        let sig1 = tree
            .sign_leaf_raw(&seed, 0, tx1.domain, tx1.chain_id, &tx1.canonical_signing_bytes())
            .unwrap();
        let signed1 = SignedTx {
            tx: tx1.clone(),
            auth: TxAuthProof::OtsHash {
                sender_pubkey: pk,
                sig: sig1,
            },
        };

        let mut reg = SpentLeafRegistry::default();
        assert_eq!(reg.min_unused_leaf(&sender), 0);
        reg.verify_and_mark_spent(&signed1, Network::Mainnet.chain_id(), 10)
            .expect("first spend ok");
        assert!(reg.is_spent(&sender, 0));
        assert_eq!(reg.min_unused_leaf(&sender), 1);

        // Exact replay rejected (equivocation = None).
        match reg.verify_and_mark_spent(&signed1, Network::Mainnet.chain_id(), 11) {
            Err(OtsError::LeafAlreadySpent {
                leaf_index: 0,
                equivocation: None,
                ..
            }) => {}
            other => panic!("expected replay rejection, got {other:?}"),
        }

        // Conflicting second spend using the SAME leaf #0 triggers Equivocation alert!
        let tx2 = UnsignedTx::express(Network::Mainnet, sender, recip_b, 999, 10, 0, 0);
        let sig2 = tree
            .sign_leaf_raw(&seed, 0, tx2.domain, tx2.chain_id, &tx2.canonical_signing_bytes())
            .unwrap();
        let signed2 = SignedTx {
            tx: tx2,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: pk,
                sig: sig2,
            },
        };
        match reg.verify_and_mark_spent(&signed2, Network::Mainnet.chain_id(), 12) {
            Err(OtsError::LeafAlreadySpent {
                leaf_index: 0,
                equivocation: Some(alert),
                ..
            }) => {
                assert_eq!(alert.existing_tx_hash, tx1.tx_hash());
            }
            other => panic!("expected equivocation alert, got {other:?}"),
        }

        // Persistence roundtrip preserves spent bitmap + high_water_mark across restarts!
        let raw = reg.to_bytes();
        let restored = SpentLeafRegistry::from_bytes(&raw).expect("restore registry");
        assert_eq!(restored, reg);
        assert!(restored.is_spent(&sender, 0));
        assert_eq!(restored.min_unused_leaf(&sender), 1);
    }

    #[test]
    fn test_hybrid_dual_and_pure_it_uss_end_to_end() {
        // 4 validators with full dishonest-majority k = 3 (3 of 4 corrupt verifiers!).
        let seed = OtsSecretSeed::from_master_seed(&[0x77u8; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
        let pk = tree.public_key();
        let sender = tree.address();
        let recipient = VernamAddress::from_bytes([0x88u8; 32]);

        let params = UssParams::full_dishonest_majority(4).unwrap();
        let uss_slot = UssSigningSlot::generate(0, params).unwrap();
        let shares = uss_slot.derive_all_verifier_shares().unwrap();

        // Validator 3 (x = 4) is the single honest verifier holding ONLY its share!
        let mut honest_store = UssVerifierKeyStore::new(4).unwrap();
        honest_store
            .install_share(*sender.as_bytes(), shares[3].clone())
            .unwrap();

        let tx = UnsignedTx::shielded(Network::Mainnet, sender, [0xCEu8; 32], 250_000, 1, 0);
        assert_eq!(tx.amount, 0, "shielded envelope never leaks plaintext amount");

        let uss_limbs = tx.to_uss_limbs_for_tier(0, AuthTier::HybridDual);
        let uss_sig = uss_slot.sign_and_consume(&uss_limbs);
        let ots_sig = tree
            .sign_leaf_raw(
                &seed,
                0,
                tx.domain,
                tx.chain_id,
                &tx.canonical_signing_bytes_for_tier(AuthTier::HybridDual),
            )
            .unwrap();

        let hybrid = SignedTx {
            tx: tx.clone(),
            auth: TxAuthProof::HybridDual {
                uss_sig: uss_sig.clone(),
                sender_pubkey: pk,
                ots_sig: ots_sig.clone(),
            },
        };
        assert_eq!(hybrid.auth_tier(), AuthTier::HybridDual);

        // C-17 regression: stripping `uss_sig` to downgrade HybridDual -> OtsHash MUST fail!
        let stripped_ots = SignedTx {
            tx: tx.clone(),
            auth: TxAuthProof::OtsHash {
                sender_pubkey: pk,
                sig: ots_sig.clone(),
            },
        };
        assert!(stripped_ots.verify_public(Network::Mainnet.chain_id(), 10).is_err());

        // C-17 regression: stripping `ots_sig` to downgrade HybridDual -> ItUss MUST fail!
        let stripped_uss = SignedTx {
            tx: tx.clone(),
            auth: TxAuthProof::ItUss { sig: uss_sig.clone() },
        };
        let mut verifier_check = MultiTierAuthVerifier::with_uss_store(honest_store);
        assert!(verifier_check
            .verify_signed_tx(&stripped_uss, Network::Mainnet.chain_id(), 10)
            .is_err());
        // Also submitting a fresh OtsHash-signed tx for an account with enrolled USS shares MUST fail!
        let fresh_ots_sig = tree
            .sign_leaf_raw(&seed, 2, tx.domain, tx.chain_id, &tx.canonical_signing_bytes())
            .unwrap();
        let downgrade_ots = SignedTx {
            tx: tx.clone(),
            auth: TxAuthProof::OtsHash {
                sender_pubkey: pk,
                sig: fresh_ots_sig,
            },
        };
        assert!(matches!(
            verifier_check.verify_signed_tx(&downgrade_ots, Network::Mainnet.chain_id(), 10),
            Err(OtsError::AuthTierDowngrade { .. })
        ));

        // Roundtrip binary serialization.
        let decoded = SignedTx::from_bytes(&hybrid.to_bytes()).expect("decode hybrid");
        assert_eq!(decoded, hybrid);

        // Tampering USS coeff MUST fail verification on honest verifier even with valid OTS!
        let mut bad_uss = decoded.clone();
        if let TxAuthProof::HybridDual { ref mut uss_sig, .. } = bad_uss.auth {
            uss_sig.coeffs[0] ^= 1;
        }
        let mut verifier = verifier_check;
        assert!(matches!(
            verifier.verify_signed_tx(&bad_uss, Network::Mainnet.chain_id(), 10),
            Err(OtsError::Uss(UssError::VerificationFailed))
        ));
        // Failed check MUST NOT burn leaf 0!
        assert!(!verifier.leaf_registry.is_spent(&sender, 0));

        // Genuine HybridDual passes BOTH Pure-IT USS and PQ-OTS and burns BOTH atomically!
        verifier
            .verify_signed_tx(&decoded, Network::Mainnet.chain_id(), 10)
            .expect("hybrid dual verified");
        assert!(verifier.leaf_registry.is_spent(&sender, 0));
        assert!(verifier.uss_store.as_ref().unwrap().is_burned(*sender.as_bytes(), 0));

        // H-02 regression #1: HybridDual with `uss_store == None` MUST fail closed (never fall back to OtsHash)!
        let mut no_uss_verifier = MultiTierAuthVerifier::public_ots_only();
        assert!(matches!(
            no_uss_verifier.verify_signed_tx(&decoded, Network::Mainnet.chain_id(), 10),
            Err(OtsError::VerifierShareRequired)
        ));

        // H-02 regression #2: After HybridDual verifies, `sender` is pinned to `AuthTier::HybridDual`,
        // so downgrading to `OtsHash` OR `ItUss` on `sender` MUST fail with `AuthTierDowngrade`!
        let uss_slot2 = UssSigningSlot::generate(1, params).unwrap();
        let share2 = uss_slot2.derive_verifier_share(3).unwrap();
        verifier
            .uss_store
            .as_mut()
            .unwrap()
            .install_share(*sender.as_bytes(), share2)
            .unwrap();
        let tx_downgrade_it =
            UnsignedTx::express(Network::Mainnet, sender, recipient, 777, 10_000, 2, 0);
        let sig_downgrade_it = uss_slot2.sign_and_consume(&tx_downgrade_it.to_uss_limbs(1));
        let signed_downgrade_it = SignedTx {
            tx: tx_downgrade_it,
            auth: TxAuthProof::ItUss {
                sig: sig_downgrade_it,
            },
        };
        assert!(matches!(
            verifier.verify_signed_tx(&signed_downgrade_it, Network::Mainnet.chain_id(), 10),
            Err(OtsError::AuthTierDowngrade {
                required: AuthTier::HybridDual,
                provided: AuthTier::ItUss,
            })
        ));
        let tx_downgrade_ots =
            UnsignedTx::express(Network::Mainnet, sender, recipient, 777, 10_000, 3, 0);
        let ots_downgrade_sig = tree
            .sign_leaf_raw(
                &seed,
                1,
                tx_downgrade_ots.domain,
                tx_downgrade_ots.chain_id,
                &tx_downgrade_ots.canonical_signing_bytes(),
            )
            .unwrap();
        let sig_downgrade_ots = SignedTx {
            tx: tx_downgrade_ots,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: pk,
                sig: ots_downgrade_sig,
            },
        };
        assert!(matches!(
            verifier.verify_signed_tx(&sig_downgrade_ots, Network::Mainnet.chain_id(), 10),
            Err(OtsError::AuthTierDowngrade {
                required: AuthTier::HybridDual,
                provided: AuthTier::OtsHash,
            })
        ));

        // Pure-IT `AuthTier::ItUss` standalone test on a fresh account (zero SHA-3 in verification!).
        let it_sender = VernamAddress::from_bytes([0xC3u8; 32]);
        let uss_slot3 = UssSigningSlot::generate(0, params).unwrap();
        let share3 = uss_slot3.derive_verifier_share(3).unwrap();
        verifier
            .uss_store
            .as_mut()
            .unwrap()
            .install_share(*it_sender.as_bytes(), share3)
            .unwrap();
        let tx_it =
            UnsignedTx::express(Network::Mainnet, it_sender, recipient, 777, 10_000, 1, 0);
        let sig_it = uss_slot3.sign_and_consume(&tx_it.to_uss_limbs(0));
        let signed_it = SignedTx {
            tx: tx_it,
            auth: TxAuthProof::ItUss { sig: sig_it },
        };
        assert!(matches!(
            signed_it.verify_public(Network::Mainnet.chain_id(), 10),
            Err(OtsError::VerifierShareRequired)
        ));
        verifier
            .verify_signed_tx(&signed_it, Network::Mainnet.chain_id(), 10)
            .expect("pure IT-USS verified against honest verifier share");
    }

    #[test]
    fn test_domain_separation_and_key_rotate_tx() {
        // Confirm RegisterLegacy (4) != P2pTx (5) - historical collision permanently eliminated!
        assert_ne!(TxDomain::RegisterLegacy.to_u8(), TxDomain::P2pTx.to_u8());

        let old_seed = OtsSecretSeed::from_master_seed(&[0x01u8; 32]);
        let old_tree = OtsMerkleTree::from_seed(&old_seed, old_seed.derive_pub_seed(), 4).unwrap();
        let new_seed = OtsSecretSeed::from_master_seed(&[0x02u8; 32]);
        let new_tree = OtsMerkleTree::from_seed(&new_seed, new_seed.derive_pub_seed(), 4).unwrap();

        let rot_tx = UnsignedTx::key_rotate(
            Network::Mainnet,
            old_tree.address(),
            &new_tree.public_key(),
            10_000,
            15,
            0,
        );
        assert_eq!(rot_tx.domain, TxDomain::KeyRotate);
        assert_eq!(rot_tx.recipient, new_tree.address());
        assert_eq!(rot_tx.payload_hash, sha3_256(&new_tree.public_key().to_bytes()));

        let rot_sig = old_tree
            .sign_leaf_raw(
                &old_seed,
                15,
                rot_tx.domain,
                rot_tx.chain_id,
                &rot_tx.canonical_signing_bytes(),
            )
            .unwrap();
        let signed_rot = SignedTx {
            tx: rot_tx,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: old_tree.public_key(),
                sig: rot_sig.clone(),
            },
        };
        signed_rot
            .verify_public(Network::Mainnet.chain_id(), 100)
            .expect("key rotation cert verified");

        // L-04 regression: tampered internal Merkle cache node must fail `from_cache_bytes`.
        let mut bad_cache = old_tree.to_cache_bytes();
        // Flip 1 byte in a leaf-level cached node (offset OTS_PUBKEY_BYTES + 1).
        bad_cache[OTS_PUBKEY_BYTES + 1] ^= 0x01;
        assert!(matches!(
            OtsMerkleTree::from_cache_bytes(&bad_cache),
            Err(OtsError::CorruptKeystore(_))
        ));

        // L-04 regression: OtsPublicKey with tree_height > MAX_TREE_HEIGHT must not panic on shift!
        let mut bogus_pk = old_tree.public_key();
        bogus_pk.tree_height = 64;
        assert_eq!(bogus_pk.max_signatures(), 0);
        assert!(matches!(
            verify_ots_signature(&bogus_pk, TxDomain::Express, 1, b"x", &rot_sig),
            Err(OtsError::InvalidSignature)
        ));
    }

    #[test]
    fn test_h03_regression_spent_registry_persists_required_tiers_and_enforces_without_uss_store() {
        let seed = OtsSecretSeed::from_parts([0x41u8; 32], [0x42u8; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
        let sender = tree.address();
        let recipient = crate::address::VernamAddress([0x99u8; 32]);

        let mut reg = SpentLeafRegistry::default();
        reg.set_required_auth_tier(sender, AuthTier::HybridDual).unwrap();
        let bytes = reg.to_bytes();
        let mut reloaded = SpentLeafRegistry::from_bytes(&bytes).expect("v2 registry decode");
        assert_eq!(reloaded.required_auth_tier(&sender), Some(AuthTier::HybridDual));

        let tx = UnsignedTx {
            version: OTS_FORMAT_VERSION,
            domain: TxDomain::Express,
            chain_id: Network::Mainnet.chain_id(),
            sender,
            recipient,
            amount: 500,
            fee: 10,
            nonce: 0,
            expiry_height: 0,
            payload_hash: [0u8; 32],
        };
        let ots_sig = tree
            .sign_leaf_raw(
                &seed,
                0,
                tx.domain,
                tx.chain_id,
                &tx.canonical_signing_bytes_for_tier(AuthTier::HybridDual),
            )
            .unwrap();
        let forged_uss = crate::uss_it::UssSignature {
            slot_id: 0,
            degree_k: 1,
            coeffs: vec![0u128; 2],
        };
        let signed_hybrid = SignedTx {
            tx,
            auth: TxAuthProof::HybridDual {
                sender_pubkey: tree.public_key(),
                ots_sig,
                uss_sig: forged_uss,
            },
        };
        // H-03: Even when `uss_store` is `None` AND `required_tier` param is `None`,
        // `verify_full_with_policy` MUST enforce `reloaded.required_auth_tier(&sender)` and
        // reject a HybridDual tx with a missing USS verifier store!
        assert!(matches!(
            signed_hybrid.verify_full(Network::Mainnet.chain_id(), 10, None, Some(&mut reloaded)),
            Err(OtsError::VerifierShareRequired)
        ));
    }

    #[test]
    fn test_c08_hybrid_dual_to_it_uss_pre_first_spend_downgrade_blocked() {
        let seed = OtsSecretSeed::from_master_seed(&[0xC8u8; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
        let sender = tree.address();
        let recipient = crate::address::VernamAddress([0x77u8; 32]);
        let chain_id = Network::Mainnet.chain_id();

        let params = UssParams::full_dishonest_majority(4).unwrap();
        let slot = UssSigningSlot::generate(0, params).unwrap();
        let v_shares = slot.derive_all_verifier_shares().unwrap();
        let mut uss_store = UssVerifierKeyStore::new(v_shares[0].verifier_x).unwrap();
        uss_store
            .install_share(*sender.as_bytes(), v_shares[0].clone())
            .unwrap();

        // Owner signs USS share enrollment using OTS leaf #0 (0 spends so far!).
        let enroll_msg = uss_share_enrollment_message(v_shares[0].verifier_x, &v_shares[0].to_bytes());
        let enroll_sig = tree
            .sign_leaf_raw(&seed, 0, TxDomain::KeyRotate, chain_id, &enroll_msg)
            .unwrap();

        // Case 1: verify_and_record_uss_share_enrollment pins HybridDual on enrollment.
        let mut reg = SpentLeafRegistry::default();
        verify_and_record_uss_share_enrollment(
            &tree.public_key(),
            &enroll_sig,
            chain_id,
            v_shares[0].verifier_x,
            &v_shares[0].to_bytes(),
            &mut reg,
        )
        .expect("enrollment verification succeeds");
        assert_eq!(reg.required_auth_tier(&sender), Some(AuthTier::HybridDual));

        // Attacker steals USS slot 0 and tries an ItUss-only downgrade tx BEFORE first spend!
        let tx = UnsignedTx::express(Network::Mainnet, sender, recipient, 1_000, 10, 0, 0);
        let limbs = tx.to_uss_limbs_for_tier(0, AuthTier::ItUss);
        let uss_sig = slot.sign_and_consume(&limbs);
        let forged_it_uss = SignedTx {
            tx: tx.clone(),
            auth: TxAuthProof::ItUss { sig: uss_sig.clone() },
        };
        assert!(matches!(
            forged_it_uss.verify_full(chain_id, 1, Some(&mut uss_store), Some(&mut reg)),
            Err(OtsError::AuthTierDowngrade {
                required: AuthTier::HybridDual,
                provided: AuthTier::ItUss,
            })
        ));

        // Case 2: Even if required_auth_tier was NOT explicitly set yet, ANY OTS leaf activity
        // recorded in SpentLeafRegistry (`min_unused_leaf > 0`) MUST block ItUss downgrade!
        let mut reg_leaf_only = SpentLeafRegistry::default();
        reg_leaf_only
            .mark_spent(sender, 0, sha3_256(&enroll_msg))
            .unwrap();
        assert_eq!(reg_leaf_only.required_auth_tier(&sender), None);
        assert!(matches!(
            forged_it_uss.verify_full(chain_id, 1, Some(&mut uss_store), Some(&mut reg_leaf_only)),
            Err(OtsError::AuthTierDowngrade {
                required: AuthTier::HybridDual,
                provided: AuthTier::ItUss,
            })
        ));
    }

    #[test]
    fn test_r11_l14_l15_l16_ots_sig_regressions() {
        let sender = VernamAddress::from_bytes([0x11u8; 32]);
        let recipient = VernamAddress::from_bytes([0x22u8; 32]);

        // L-14: set_required_auth_tier enforces monotonic non-downgrade.
        let mut reg = SpentLeafRegistry::default();
        reg.set_required_auth_tier(sender, AuthTier::ItUss).unwrap();
        assert!(matches!(
            reg.set_required_auth_tier(sender, AuthTier::OtsHash),
            Err(OtsError::AuthTierDowngrade { .. })
        ));
        reg.set_required_auth_tier(sender, AuthTier::HybridDual).unwrap();
        assert!(matches!(
            reg.set_required_auth_tier(sender, AuthTier::OtsHash),
            Err(OtsError::AuthTierDowngrade { .. })
        ));
        assert!(matches!(
            reg.set_required_auth_tier(sender, AuthTier::ItUss),
            Err(OtsError::AuthTierDowngrade { .. })
        ));
        assert_eq!(reg.required_auth_tier(&sender), Some(AuthTier::HybridDual));

        // L-15a: Legacy VRNMSL01 blobs without required_tiers MUST be rejected.
        let mut v1_blob = Vec::new();
        v1_blob.extend_from_slice(SPENT_REGISTRY_MAGIC);
        v1_blob.extend_from_slice(&0u32.to_be_bytes());
        assert!(
            SpentLeafRegistry::from_bytes(&v1_blob).is_err(),
            "L-15: legacy VRNMSL01 blob must be rejected"
        );

        // L-15b: tx_hashes leaf index absent from chunks bitmap MUST be rejected.
        let mut bad_v2 = Vec::new();
        bad_v2.extend_from_slice(SPENT_REGISTRY_MAGIC_V2);
        bad_v2.extend_from_slice(&1u32.to_be_bytes()); // 1 account
        bad_v2.extend_from_slice(sender.as_bytes());
        bad_v2.extend_from_slice(&5u32.to_be_bytes()); // hwm = 5
        bad_v2.extend_from_slice(&0u32.to_be_bytes()); // 0 chunks!
        bad_v2.extend_from_slice(&1u32.to_be_bytes()); // 1 tx_hash entry for leaf 4
        bad_v2.extend_from_slice(&4u32.to_be_bytes());
        bad_v2.extend_from_slice(&[0xAAu8; 32]);
        bad_v2.extend_from_slice(&0u32.to_be_bytes()); // 0 required_tiers
        assert!(
            SpentLeafRegistry::from_bytes(&bad_v2).is_err(),
            "L-15: tx_hashes leaf missing from chunks bitmap must fail closed"
        );

        // L-16: In-memory SignedTx with invalid version MUST fail check_envelope_bounds.
        let seed = OtsSecretSeed::generate_offline();
        let tree = OtsMerkleTree::from_seed(&seed, [0x42u8; 32], 4).unwrap();
        let mut bad_tx = UnsignedTx::express(
            Network::Mainnet,
            tree.address(),
            recipient,
            100,
            10,
            0,
            0,
        );
        bad_tx.version = 99;
        let msg = bad_tx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
        let sig = tree
            .sign_leaf_raw(&seed, 0, bad_tx.domain, bad_tx.chain_id, &msg)
            .unwrap();
        let bad_signed = SignedTx {
            tx: bad_tx,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: tree.public_key(),
                sig,
            },
        };
        assert!(
            matches!(
                bad_signed.verify_full(Network::Mainnet.chain_id(), 1, None, None),
                Err(OtsError::InvalidEncoding(_))
            ),
            "L-16: invalid SignedTx.tx.version must fail closed"
        );
    }
}
