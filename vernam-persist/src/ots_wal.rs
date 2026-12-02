//! Fsync-gated monotonic One-Time Signature (OTS) WAL store and crate-sealed
//! [`OneTimeOtsLeaf`] (`CRIT-R2-01`, `#![forbid(unsafe_code)]`).

use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

use vernam_mem::{ZeroizeSlot, volatile_zero_bytes};
use vernam_primitives::cw_mac::OneTimeCwKey;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{NonZeroSecretField, PRIME_P, SecretField, reduce};
use vernam_primitives::keccak256::{Sha3_256, ct_eq_32};

use crate::durable_kernel::PersistError;

const OTS_WAL_MAGIC: [u8; 8] = *b"VRNMOTS1";
const OTS_WAL_RECORD_LEN: usize = 8 + 8 + 32 + 1 + 16; // magic(8) + next_leaf(8) + digest(32) + tier(1) + mac(16) = 65

/// Linear move-only OTS signing capability minted ONLY by [`OtsWalStore::burn_leaf_and_fsync`]
/// strictly AFTER durable `fsync` + atomic `rename` + parent-directory `fsync` (`CRIT-R2-01`).
///
/// Private fields and crate-private constructor make forging `OneTimeOtsLeaf` outside
/// `vernam-persist` a hard Rust compile error (`rustc E0451 / E0603`).
#[must_use = "OneTimeOtsLeaf represents a permanently burned OTS index"]
pub struct OneTimeOtsLeaf {
    leaf_index: u64,
    msg_digest: [u8; 32],
    tier: u8,
}

impl OneTimeOtsLeaf {
    /// Crate-private constructor callable ONLY by `OtsWalStore` after durable `fsync`.
    pub(crate) const fn mint_after_fsync(leaf_index: u64, msg_digest: [u8; 32], tier: u8) -> Self {
        Self {
            leaf_index,
            msg_digest,
            tier,
        }
    }

    #[inline(always)]
    pub const fn leaf_index(&self) -> u64 {
        self.leaf_index
    }

    /// Consume this burned OTS leaf by value inside a signing closure and volatile-scrub
    /// its fields immediately on drop.
    pub fn consume_for_signing<R>(self, op: impl FnOnce(u64, [u8; 32], u8) -> R) -> R {
        op(self.leaf_index, self.msg_digest, self.tier)
    }
}

impl ZeroizeSlot for OneTimeOtsLeaf {
    fn zeroize_in_place(&mut self) {
        vernam_mem::volatile_zero_u64(&mut self.leaf_index);
        volatile_zero_bytes(&mut self.msg_digest);
        let mut t = [self.tier];
        volatile_zero_bytes(&mut t);
        self.tier = t[0];
    }
}

impl Drop for OneTimeOtsLeaf {
    fn drop(&mut self) {
        self.zeroize_in_place();
    }
}

impl fmt::Debug for OneTimeOtsLeaf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OneTimeOtsLeaf")
            .field("leaf_index", &self.leaf_index)
            .field("tier", &self.tier)
            .field("msg_digest", &"[REDACTED]")
            .finish()
    }
}

fn derive_ots_wal_cw_key(seed: &[u8; 32], seq: u64) -> Result<OneTimeCwKey, PersistError> {
    let mut h1 = Sha3_256::new();
    h1.update(b"VRNM-OTS-WAL-KEY-R-V1");
    h1.update(seed);
    h1.update(&seq.to_le_bytes());
    let mut r_bytes = h1.finalize();

    let mut h2 = Sha3_256::new();
    h2.update(b"VRNM-OTS-WAL-KEY-S-V1");
    h2.update(seed);
    h2.update(&seq.to_le_bytes());
    let mut s_bytes = h2.finalize();

    let mut r_raw = reduce(u128::from_le_bytes(r_bytes[..16].try_into().unwrap()));
    if r_raw == 0 {
        r_raw = 1;
    }
    let s_raw = reduce(u128::from_le_bytes(s_bytes[..16].try_into().unwrap()));
    volatile_zero_bytes(&mut r_bytes);
    volatile_zero_bytes(&mut s_bytes);

    let r = NonZeroSecretField::new(r_raw % PRIME_P).map_err(|_| PersistError::CorruptWal)?;
    let s = SecretField::new(s_raw).map_err(|_| PersistError::CorruptWal)?;
    Ok(OneTimeCwKey::from_secrets(r, s))
}

fn ots_wal_context(chain_id: u64, seq: u64) -> ReplayContext {
    ReplayContext::new(chain_id, 0, seq, 0, DomainTag::OtsWalRecordMac)
}

/// Durable, MAC-authenticated monotonic OTS burn WAL (`ots_state.wal`).
///
/// Guarantees a leaf index is durably `fsync`ed + atomically renamed + directory-synced
/// BEFORE a [`OneTimeOtsLeaf`] can ever exist in memory.
pub struct OtsWalStore {
    dir: PathBuf,
    chain_id: u64,
    key_seed: [u8; 32],
    next_leaf_index: u64,
}

impl OtsWalStore {
    /// Open an existing `ots_state.wal` (verifying its rotating CW-MAC) or initialize at leaf 0.
    pub fn open(dir: impl AsRef<Path>, chain_id: u64, key_seed: [u8; 32]) -> Result<Self, PersistError> {
        let dir = dir.as_ref().to_path_buf();
        fs::create_dir_all(&dir)?;
        let wal_path = dir.join("ots_state.wal");
        if !wal_path.exists() {
            return Ok(Self {
                dir,
                chain_id,
                key_seed,
                next_leaf_index: 0,
            });
        }

        let bytes = fs::read(&wal_path)?;
        let (next_leaf_index, _, _) = Self::verify_wal_bytes(&bytes, chain_id, &key_seed)?;
        Ok(Self {
            dir,
            chain_id,
            key_seed,
            next_leaf_index,
        })
    }

    fn verify_wal_bytes(
        bytes: &[u8],
        chain_id: u64,
        key_seed: &[u8; 32],
    ) -> Result<(u64, [u8; 32], u8), PersistError> {
        if bytes.len() != OTS_WAL_RECORD_LEN || bytes[..8] != OTS_WAL_MAGIC {
            return Err(PersistError::CorruptWal);
        }
        let next_leaf = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&bytes[16..48]);
        let tier = bytes[48];
        let mut mac = [0u8; 16];
        mac.copy_from_slice(&bytes[49..65]);

        let key = derive_ots_wal_cw_key(key_seed, next_leaf)?;
        let ctx = ots_wal_context(chain_id, next_leaf);
        key.verify_context_bytes(&ctx, &bytes[..49], &mac)
            .map_err(|_| PersistError::MacVerificationFailed)?;
        Ok((next_leaf, digest, tier))
    }

    /// Monotonically burn the next OTS leaf index to disk (`tmp -> sync_all -> rename ->
    /// dir sync_all -> read-back verify`) and ONLY THEN mint [`OneTimeOtsLeaf`].
    pub fn burn_leaf_and_fsync(
        &mut self,
        msg_digest: [u8; 32],
        tier: u8,
    ) -> Result<OneTimeOtsLeaf, PersistError> {
        let burned_leaf = self.next_leaf_index;
        let next_leaf = burned_leaf
            .checked_add(1)
            .ok_or(PersistError::SequenceOverflow)?;

        let mut body = [0u8; 49];
        body[..8].copy_from_slice(&OTS_WAL_MAGIC);
        body[8..16].copy_from_slice(&next_leaf.to_le_bytes());
        body[16..48].copy_from_slice(&msg_digest);
        body[48] = tier;

        let key = derive_ots_wal_cw_key(&self.key_seed, next_leaf)?;
        let ctx = ots_wal_context(self.chain_id, next_leaf);
        let mac = key
            .mac_context_bytes(&ctx, &body)
            .map_err(|_| PersistError::CorruptWal)?;

        let mut record = [0u8; OTS_WAL_RECORD_LEN];
        record[..49].copy_from_slice(&body);
        record[49..65].copy_from_slice(&mac);

        let tmp_path = self.dir.join(format!("ots_state.wal.tmp.{next_leaf}"));
        let final_path = self.dir.join("ots_state.wal");
        {
            let mut f = OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(true)
                .open(&tmp_path)?;
            f.write_all(&record)?;
            f.sync_all()?;
        }
        fs::rename(&tmp_path, &final_path)?;
        File::open(&self.dir)?.sync_all()?;

        // Read-back verification BEFORE minting OneTimeOtsLeaf!
        let read_back = fs::read(&final_path)?;
        let (rb_next, rb_digest, rb_tier) =
            Self::verify_wal_bytes(&read_back, self.chain_id, &self.key_seed)?;
        if rb_next != next_leaf || !ct_eq_32(&rb_digest, &msg_digest) || rb_tier != tier {
            return Err(PersistError::ReadBackMismatch);
        }

        self.next_leaf_index = next_leaf;
        Ok(OneTimeOtsLeaf::mint_after_fsync(burned_leaf, msg_digest, tier))
    }

    #[inline(always)]
    pub const fn next_leaf_index(&self) -> u64 {
        self.next_leaf_index
    }
}

impl Drop for OtsWalStore {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.key_seed);
    }
}
