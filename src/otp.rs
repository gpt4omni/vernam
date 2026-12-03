//! Information-theoretically secure One-Time Pad (OTP), Carter-Wegman MAC over F_(2^127 - 1),
//! fixed-size framing, memory-zeroizing pad pages, and crash-safe WAL-backed pad books.
//!
//! Zero external crates, zero computational cryptography (no SHA/AES/RSA/ECDSA).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;

#[cfg(test)]
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::field::{
    PRIME_P, fill_os_random, random_field_elem, random_nonzero_field_elem, reduce, zeroize_slice,
    zeroize_u128,
};
use crate::keccak::{Sha3_256, ct_eq_32, shake256};
pub use vernam_primitives::cw_mac::{CwMacError, OneTimeCwKey};

/// Fixed frame size in bytes (hides plaintext length up to `MAX_PAYLOAD_BYTES`).
pub const FRAME_BYTES: usize = 256;

/// Maximum payload length that fits inside a `FRAME_BYTES` frame (2-byte BE length prefix).
pub const MAX_PAYLOAD_BYTES: usize = FRAME_BYTES - 2;

/// Carter-Wegman MAC tag length in bytes (128-bit big-endian encoding of an F_(2^127 - 1) element).
pub const MAC_TAG_BYTES: usize = 16;

// Binary storage constants for authenticated + encrypted `WalPadBook` v2 (`MED-10`).
const PAD_MAGIC: &[u8; 8] = b"VRNMPAD2";
const PAD_VERSION: u32 = 2;
const PAD_FLAG_EXTERNAL_KEK: u32 = 0x0000_0001;
// magic(8) + version(4) + enc_key_bytes(4) + flags(4) + reserved(4) + salt(32) + hdr_mac(32) = 88 B
const PAD_HEADER_LEN: u64 = 88;
const PAGE_STATE_BURNED: u8 = 0x00;
const PAGE_STATE_ACTIVE: u8 = 0x01;
// page_id(8) + state(1) + enc_mac_r(16) + enc_mac_s(16) + [enc_key_ct] + slot_mac(32)
const PAGE_SLOT_MAC_BYTES: usize = 32;
const PAGE_META_BYTES: usize = 8 + 1 + 16 + 16 + PAGE_SLOT_MAC_BYTES;
const MAX_SANE_ENC_KEY_BYTES: usize = 64 * 1024 * 1024;

const WAL_MAGIC: &[u8; 8] = b"VRNMWAL2";
const WAL_HEADER_LEN: u64 = 8;
const WAL_OP_BURN: u8 = 0xB1;
// op(1) + seq(8) + page_id(8) + !page_id(8) + chain_mac(32) = 57 B
const WAL_RECORD_LEN: usize = 1 + 8 + 8 + 8 + 32;

const HWM_MAGIC: &[u8; 8] = b"VRNMPHW2";
// magic(8) + burn_count(8) + chain_tip(32) + mac(32) = 80 B
const HWM_RECORD_LEN: usize = 8 + 8 + 32 + 32;

#[cfg(test)]
static TEST_DROP_COUNT: AtomicUsize = AtomicUsize::new(0);

/// Errors returned by OTP, framing, MAC, and PadBook operations.
#[derive(Debug)]
pub enum OtpError {
    /// Provided OTP key material is shorter than the message slice.
    KeyTooShort { required: usize, available: usize },
    /// Page encryption key length does not match the book's configured key size.
    KeyLengthMismatch { expected: usize, actual: usize },
    /// Payload exceeds `MAX_PAYLOAD_BYTES`.
    PayloadTooLarge { len: usize, max: usize },
    /// Frame slice length does not equal `FRAME_BYTES`.
    InvalidFrameSize { actual: usize, expected: usize },
    /// Frame's 2-byte length prefix exceeds `MAX_PAYLOAD_BYTES`.
    InvalidFrameLength { declared: usize, max: usize },
    /// Frame padding bytes after the declared payload are non-zero.
    InvalidFramePadding,
    /// Carter-Wegman MAC verification failed (forgery or corruption).
    AuthenticationFailed,
    /// Carter-Wegman evaluation key `mac_r == 0 (mod PRIME_P)` collapses the polynomial MAC to a
    /// message-independent constant `s` and is strictly forbidden.
    DegenerateMacKey,
    /// PadBook has no remaining unused pages.
    PadExhausted,
    /// Page ID has already been burned and can never be reused.
    PageAlreadyBurned(u64),
    /// Requested page ID does not exist in the PadBook.
    PageNotFound(u64),
    /// Attempted to insert a duplicate or already-burned page ID.
    DuplicatePageId(u64),
    /// On-disk pad book or WAL file is corrupted or malformed.
    CorruptStorage(String),
    /// Underlying filesystem I/O error.
    Io(io::Error),
}

impl fmt::Display for OtpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OtpError::KeyTooShort {
                required,
                available,
            } => write!(
                f,
                "OTP key too short: need {required} bytes, only {available} available"
            ),
            OtpError::KeyLengthMismatch { expected, actual } => write!(
                f,
                "page key length mismatch: expected {expected} bytes, got {actual}"
            ),
            OtpError::PayloadTooLarge { len, max } => {
                write!(f, "payload length {len} exceeds frame maximum {max}")
            }
            OtpError::InvalidFrameSize { actual, expected } => {
                write!(f, "invalid frame size: expected {expected} bytes, got {actual}")
            }
            OtpError::InvalidFrameLength { declared, max } => {
                write!(f, "invalid frame length prefix {declared} (max {max})")
            }
            OtpError::InvalidFramePadding => write!(f, "non-zero padding bytes in frame"),
            OtpError::AuthenticationFailed => write!(f, "Carter-Wegman MAC verification failed"),
            OtpError::DegenerateMacKey => write!(
                f,
                "degenerate Carter-Wegman MAC key: mac_r == 0 mod PRIME_P is forbidden"
            ),
            OtpError::PadExhausted => write!(f, "pad book exhausted: no unused pages remaining"),
            OtpError::PageAlreadyBurned(id) => {
                write!(f, "pad page {id} has already been burned (two-time pad forbidden)")
            }
            OtpError::PageNotFound(id) => write!(f, "pad page {id} not found"),
            OtpError::DuplicatePageId(id) => {
                write!(f, "pad page {id} already exists or was previously burned")
            }
            OtpError::CorruptStorage(msg) => write!(f, "corrupt pad storage: {msg}"),
            OtpError::Io(err) => write!(f, "pad storage I/O error: {err}"),
        }
    }
}

impl std::error::Error for OtpError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            OtpError::Io(err) => Some(err),
            _ => None,
        }
    }
}

impl From<io::Error> for OtpError {
    fn from(err: io::Error) -> Self {
        OtpError::Io(err)
    }
}

/// A single one-time pad page containing one-time encryption key bytes and one-time
/// Carter-Wegman MAC key elements `(mac_r, mac_s)` in `F_(2^127 - 1)`.
///
/// Implements `Drop` with volatile zeroization so key material is immediately wiped from RAM
/// whenever a page is burned or goes out of scope.
pub struct PadPage {
    pub page_id: u64,
    enc_key: Vec<u8>,
    mac_r: u128,
    mac_s: u128,
}

impl PadPage {
    /// Generate a fresh `PadPage` using OS cryptographic randomness (`/dev/urandom`).
    ///
    /// Samples `mac_r` strictly in `[1, PRIME_P)` so the Carter-Wegman polynomial key is never zero.
    pub fn generate(page_id: u64, enc_key_bytes: usize) -> Self {
        let mut enc_key = vec![0u8; enc_key_bytes];
        if enc_key_bytes > 0 {
            fill_os_random(&mut enc_key);
        }
        let mac_r = random_nonzero_field_elem();
        let mac_s = random_field_elem();
        Self {
            page_id,
            enc_key,
            mac_r,
            mac_s,
        }
    }

    /// Construct a `PadPage` from raw key material, reducing MAC scalars into `[0, PRIME_P)`.
    ///
    /// Prefer [`Self::from_raw_checked`] for untrusted/external inputs to reject `mac_r == 0`.
    pub fn from_raw(page_id: u64, enc_key: Vec<u8>, mac_r: u128, mac_s: u128) -> Self {
        Self {
            page_id,
            enc_key,
            mac_r: reduce(mac_r),
            mac_s: reduce(mac_s),
        }
    }

    /// Construct a validated `PadPage`, strictly rejecting degenerate `reduce(mac_r) == 0`
    /// (which would collapse `carter_wegman_mac` to constant `s` independent of message bytes).
    pub fn from_raw_checked(
        page_id: u64,
        enc_key: Vec<u8>,
        mac_r: u128,
        mac_s: u128,
    ) -> Result<Self, OtpError> {
        let r = reduce(mac_r);
        if r == 0 {
            return Err(OtpError::DegenerateMacKey);
        }
        Ok(Self {
            page_id,
            enc_key,
            mac_r: r,
            mac_s: reduce(mac_s),
        })
    }

    /// Access the one-time encryption key bytes.
    #[inline]
    pub fn enc_key(&self) -> &[u8] {
        &self.enc_key
    }

    /// Access the length of the one-time encryption key in bytes.
    #[inline]
    pub fn enc_key_len(&self) -> usize {
        self.enc_key.len()
    }

    /// Access the Carter-Wegman evaluation key `r` in `F_(2^127 - 1)`.
    #[inline]
    pub fn mac_r(&self) -> u128 {
        self.mac_r
    }

    /// Access the Carter-Wegman one-time mask `s` in `F_(2^127 - 1)`.
    #[inline]
    pub fn mac_s(&self) -> u128 {
        self.mac_s
    }

    /// Explicitly duplicate this page for provisioning a counterparty's paired book.
    ///
    /// `PadPage` intentionally does not implement `Clone` so callers cannot accidentally
    /// duplicate one-time key material during normal message processing.
    pub fn duplicate_for_peer(&self) -> Self {
        Self {
            page_id: self.page_id,
            enc_key: self.enc_key.clone(),
            mac_r: self.mac_r,
            mac_s: self.mac_s,
        }
    }

    /// Immediately wipe all secret material inside this page using volatile writes.
    #[inline]
    pub fn zeroize(&mut self) {
        zeroize_slice(&mut self.enc_key);
        zeroize_u128(&mut self.mac_r);
        zeroize_u128(&mut self.mac_s);
    }
}

impl Drop for PadPage {
    fn drop(&mut self) {
        self.zeroize();
        #[cfg(test)]
        TEST_DROP_COUNT.fetch_add(1, Ordering::SeqCst);
    }
}

impl fmt::Debug for PadPage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PadPage")
            .field("page_id", &self.page_id)
            .field("enc_key_len", &self.enc_key.len())
            .field("enc_key", &"[REDACTED]")
            .field("mac_r", &"[REDACTED]")
            .field("mac_s", &"[REDACTED]")
            .finish()
    }
}

/// Fast word-level in-place OTP XOR (`data[i] ^= key[i]`).
///
/// Processes 8-byte `u64` chunks first so LLVM can emit wide registers and auto-vectorize
/// (SSE2/AVX2/NEON), then handles the remaining `< 8` tail bytes.
#[inline]
pub fn otp_xor_in_place(data: &mut [u8], key: &[u8]) -> Result<(), OtpError> {
    if key.len() < data.len() {
        return Err(OtpError::KeyTooShort {
            required: data.len(),
            available: key.len(),
        });
    }

    let key = &key[..data.len()];
    let mut data_chunks = data.chunks_exact_mut(8);
    let mut key_chunks = key.chunks_exact(8);

    for (d, k) in data_chunks.by_ref().zip(key_chunks.by_ref()) {
        let dv = u64::from_ne_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]]);
        let kv = u64::from_ne_bytes([k[0], k[1], k[2], k[3], k[4], k[5], k[6], k[7]]);
        d.copy_from_slice(&(dv ^ kv).to_ne_bytes());
    }

    for (d, &k) in data_chunks
        .into_remainder()
        .iter_mut()
        .zip(key_chunks.remainder().iter())
    {
        *d ^= k;
    }

    Ok(())
}

/// Fast word-level OTP XOR returning a newly allocated output buffer.
#[inline]
pub fn otp_xor(data: &[u8], key: &[u8]) -> Result<Vec<u8>, OtpError> {
    if key.len() < data.len() {
        return Err(OtpError::KeyTooShort {
            required: data.len(),
            available: key.len(),
        });
    }
    let mut out = data.to_vec();
    otp_xor_in_place(&mut out, key)?;
    Ok(out)
}

/// Checked Carter-Wegman One-Time MAC over `F_(2^127 - 1)`, delegating directly to
/// `vernam_primitives::cw_mac::OneTimeCwKey::mac_wire_bytes` (`H-01`) and rejecting degenerate
/// `reduce(r) == 0` with `Err(OtpError::DegenerateMacKey)`.
#[inline]
pub fn carter_wegman_mac_checked(
    data: &[u8],
    r: u128,
    s: u128,
) -> Result<[u8; MAC_TAG_BYTES], OtpError> {
    let r = reduce(r);
    if r == 0 {
        return Err(OtpError::DegenerateMacKey);
    }
    let s = reduce(s);
    let key = OneTimeCwKey::new(r, s).map_err(|_| OtpError::DegenerateMacKey)?;
    key.mac_wire_bytes(data).map_err(|_| OtpError::DegenerateMacKey)
}

/// Compute a 128-bit information-theoretically secure Carter-Wegman One-Time MAC over
/// the Mersenne prime field `F_(2^127 - 1)`.
///
/// Fails closed (`M-25`): panics if `reduce(r) == 0` (matching `CwFastKey::new` and
/// `simd_field::cw_mac_bytes_simd`) so a degenerate key can NEVER silently emit an all-zero tag.
/// Prefer [`carter_wegman_mac_checked`] for fallible callers.
#[inline]
pub fn carter_wegman_mac(data: &[u8], r: u128, s: u128) -> [u8; MAC_TAG_BYTES] {
    carter_wegman_mac_checked(data, r, s)
        .expect("M-25: carter_wegman_mac rejected degenerate key reduce(r) == 0")
}

/// Constant-time verification of a Carter-Wegman MAC tag via `vernam_primitives::cw_mac::OneTimeCwKey`
/// (`H-01`). Strictly rejects degenerate `reduce(r) == 0` and non-canonical tags `>= PRIME_P`.
#[inline]
pub fn verify_mac(data: &[u8], r: u128, s: u128, tag: &[u8; MAC_TAG_BYTES]) -> bool {
    let r = reduce(r);
    let s = reduce(s);
    let Ok(key) = OneTimeCwKey::new(r, s) else {
        return false;
    };
    key.verify_wire_bytes(data, tag).is_ok()
}

/// Pack a variable-length payload (`<= MAX_PAYLOAD_BYTES`) into a fixed `FRAME_BYTES` buffer:
/// `[len_hi, len_lo, payload..., 0x00...]`.
///
/// Fixed-size framing prevents traffic-analysis leaks of plaintext length.
pub fn pack_frame(payload: &[u8]) -> Result<[u8; FRAME_BYTES], OtpError> {
    if payload.len() > MAX_PAYLOAD_BYTES {
        return Err(OtpError::PayloadTooLarge {
            len: payload.len(),
            max: MAX_PAYLOAD_BYTES,
        });
    }

    let mut frame = [0u8; FRAME_BYTES];
    let len_be = (payload.len() as u16).to_be_bytes();
    frame[0] = len_be[0];
    frame[1] = len_be[1];
    frame[2..2 + payload.len()].copy_from_slice(payload);
    Ok(frame)
}

/// Unpack a fixed `FRAME_BYTES` buffer created by `pack_frame`, validating length and zero padding.
pub fn unpack_frame(frame: &[u8]) -> Result<Vec<u8>, OtpError> {
    if frame.len() != FRAME_BYTES {
        return Err(OtpError::InvalidFrameSize {
            actual: frame.len(),
            expected: FRAME_BYTES,
        });
    }

    let declared = u16::from_be_bytes([frame[0], frame[1]]) as usize;
    if declared > MAX_PAYLOAD_BYTES {
        return Err(OtpError::InvalidFrameLength {
            declared,
            max: MAX_PAYLOAD_BYTES,
        });
    }

    let mut pad_or: u8 = 0;
    for &b in &frame[2 + declared..] {
        pad_or |= b;
    }
    if pad_or != 0 {
        return Err(OtpError::InvalidFramePadding);
    }

    Ok(frame[2..2 + declared].to_vec())
}

/// Internal encrypt-then-MAC implementation backing [`seal_frame_consuming`] (and non-mainnet test helper).
fn seal_frame_inner(
    page: &PadPage,
    payload: &[u8],
) -> Result<([u8; FRAME_BYTES], [u8; MAC_TAG_BYTES]), OtpError> {
    if reduce(page.mac_r()) == 0 {
        return Err(OtpError::DegenerateMacKey);
    }
    let mut frame = pack_frame(payload)?;
    if let Err(err) = otp_xor_in_place(&mut frame, page.enc_key()) {
        zeroize_slice(&mut frame);
        return Err(err);
    }

    let mut mac_input = [0u8; 8 + FRAME_BYTES];
    mac_input[..8].copy_from_slice(&page.page_id.to_be_bytes());
    mac_input[8..].copy_from_slice(&frame);
    let tag = carter_wegman_mac_checked(&mac_input, page.mac_r(), page.mac_s())?;
    Ok((frame, tag))
}

/// Non-consuming encrypt-then-MAC helper restricted out of `mainnet` builds (`L-23`).
/// Production callers MUST use move-only [`seal_frame_consuming`] so pads cannot be reused.
#[cfg(any(test, not(feature = "mainnet")))]
pub fn seal_frame(
    page: &PadPage,
    payload: &[u8],
) -> Result<([u8; FRAME_BYTES], [u8; MAC_TAG_BYTES]), OtpError> {
    seal_frame_inner(page, payload)
}

/// Move-only single-use `seal_frame` consuming and zeroizing `page` on exit (`L-03`, `L-23`).
pub fn seal_frame_consuming(
    page: PadPage,
    payload: &[u8],
) -> Result<([u8; FRAME_BYTES], [u8; MAC_TAG_BYTES]), OtpError> {
    seal_frame_inner(&page, payload)
}

/// Internal verify-then-decrypt implementation backing [`open_frame_consuming`].
fn open_frame_inner(
    page: &PadPage,
    ciphertext: &[u8],
    tag: &[u8; MAC_TAG_BYTES],
) -> Result<Vec<u8>, OtpError> {
    if reduce(page.mac_r()) == 0 {
        return Err(OtpError::DegenerateMacKey);
    }
    if ciphertext.len() != FRAME_BYTES {
        return Err(OtpError::InvalidFrameSize {
            actual: ciphertext.len(),
            expected: FRAME_BYTES,
        });
    }

    let mut mac_input = [0u8; 8 + FRAME_BYTES];
    mac_input[..8].copy_from_slice(&page.page_id.to_be_bytes());
    mac_input[8..].copy_from_slice(ciphertext);
    if !verify_mac(&mac_input, page.mac_r(), page.mac_s(), tag) {
        return Err(OtpError::AuthenticationFailed);
    }

    let mut plaintext_frame = [0u8; FRAME_BYTES];
    plaintext_frame.copy_from_slice(ciphertext);
    let res = otp_xor_in_place(&mut plaintext_frame, page.enc_key())
        .and_then(|()| unpack_frame(&plaintext_frame));
    zeroize_slice(&mut plaintext_frame);
    res
}

/// Non-consuming verify-then-decrypt helper restricted out of `mainnet` builds (`L-23`).
/// Production callers MUST use move-only [`open_frame_consuming`] so pads cannot be reused.
#[cfg(any(test, not(feature = "mainnet")))]
pub fn open_frame(
    page: &PadPage,
    ciphertext: &[u8],
    tag: &[u8; MAC_TAG_BYTES],
) -> Result<Vec<u8>, OtpError> {
    open_frame_inner(page, ciphertext, tag)
}

/// Move-only single-use `open_frame` consuming and zeroizing `page` on exit (`L-03`, `L-23`).
pub fn open_frame_consuming(
    page: PadPage,
    ciphertext: &[u8],
    tag: &[u8; MAC_TAG_BYTES],
) -> Result<Vec<u8>, OtpError> {
    open_frame_inner(&page, ciphertext, tag)
}

/// Common interface implemented by both `MemPadBook` and `WalPadBook`.
pub trait PadBook {
    fn enc_key_bytes(&self) -> usize;
    fn remaining(&self) -> usize;
    fn next_page_id(&self) -> u64;
    fn is_burned(&self, page_id: u64) -> bool;
    /// Returns `true` if `page_id` is currently available (without exposing secret key bytes).
    fn has_unused(&self, page_id: u64) -> bool;
    /// Returns the lowest-ID unused `page_id` (without exposing secret key bytes).
    fn next_unused_page_id(&self) -> Option<u64>;
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    fn peek_unused(&self, page_id: u64) -> Option<&PadPage>;
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    fn peek_next(&self) -> Option<&PadPage>;
    fn pop_next(&mut self) -> Result<PadPage, OtpError>;
    fn pop_page(&mut self, page_id: u64) -> Result<PadPage, OtpError>;
    fn burn(&mut self, page_id: u64) -> Result<(), OtpError>;
    fn append_pages(&mut self, pages: Vec<PadPage>) -> Result<(), OtpError>;
}

/// Fast in-memory strict one-time pad book.
///
/// Guarantees that once a page is popped or burned, its `page_id` is permanently recorded in
/// `burned` and can never be popped, peeked, or re-appended.
pub struct MemPadBook {
    enc_key_bytes: usize,
    pages: BTreeMap<u64, PadPage>,
    burned: BTreeSet<u64>,
    next_id: u64,
}

impl MemPadBook {
    /// Create an empty in-memory pad book for pages with `enc_key_bytes` key length.
    pub fn new(enc_key_bytes: usize) -> Self {
        Self {
            enc_key_bytes,
            pages: BTreeMap::new(),
            burned: BTreeSet::new(),
            next_id: 0,
        }
    }

    /// Generate a synchronized pair of `MemPadBook`s with `num_pages` pages numbered `0..num_pages`.
    pub fn generate_pair(num_pages: usize, enc_key_bytes: usize) -> (Self, Self) {
        Self::generate_pair_from(0, num_pages, enc_key_bytes)
    }

    /// Generate a synchronized pair of `MemPadBook`s starting at `start_page_id`.
    pub fn generate_pair_from(
        start_page_id: u64,
        num_pages: usize,
        enc_key_bytes: usize,
    ) -> (Self, Self) {
        let mut book_a = Self::new(enc_key_bytes);
        let mut book_b = Self::new(enc_key_bytes);
        book_a.next_id = start_page_id;
        book_b.next_id = start_page_id;

        for i in 0..num_pages {
            let page_id = start_page_id
                .checked_add(i as u64)
                .expect("page_id overflow");
            let page_a = PadPage::generate(page_id, enc_key_bytes);
            let page_b = page_a.duplicate_for_peer();
            book_a.pages.insert(page_id, page_a);
            book_b.pages.insert(page_id, page_b);
            book_a.next_id = page_id.saturating_add(1);
            book_b.next_id = page_id.saturating_add(1);
        }

        (book_a, book_b)
    }

    /// Configured encryption key size in bytes for pages in this book.
    #[inline]
    pub fn enc_key_bytes(&self) -> usize {
        self.enc_key_bytes
    }

    /// Number of unused pages currently available.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.pages.len()
    }

    /// Next monotonic `page_id` to allocate when replenishing this book.
    #[inline]
    pub fn next_page_id(&self) -> u64 {
        self.next_id
    }

    /// Returns `true` if `page_id` has been permanently burned.
    #[inline]
    pub fn is_burned(&self, page_id: u64) -> bool {
        self.burned.contains(&page_id)
    }

    /// Returns `true` if `page_id` is currently available (without exposing secret key bytes).
    #[inline]
    pub fn has_unused(&self, page_id: u64) -> bool {
        self.pages.contains_key(&page_id)
    }

    /// Returns the lowest-ID unused `page_id` (without exposing secret key bytes).
    #[inline]
    pub fn next_unused_page_id(&self) -> Option<u64> {
        self.pages.keys().next().copied()
    }

    /// Returns the lowest-ID unused `page_id >= min_id` (without exposing secret key bytes, `M-20`).
    #[inline]
    pub fn next_unused_page_id_from(&self, min_id: u64) -> Option<u64> {
        self.pages.range(min_id..).next().map(|(&id, _)| id)
    }

    /// Borrow an unused page by `page_id` without burning it (gated to test/bench-sim builds;
    /// mainnet callers MUST use `has_unused` + consuming `pop_page`, `MED-10`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[inline]
    pub fn peek_unused(&self, page_id: u64) -> Option<&PadPage> {
        self.pages.get(&page_id)
    }

    /// Borrow the lowest-ID unused page without burning it (gated to test/bench-sim builds;
    /// mainnet callers MUST use `next_unused_page_id` + consuming `pop_next`, `MED-10`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[inline]
    pub fn peek_next(&self) -> Option<&PadPage> {
        self.pages.values().next()
    }

    /// Pop and mark as burned the lowest-ID unused page.
    pub fn pop_next(&mut self) -> Result<PadPage, OtpError> {
        let Some((page_id, page)) = self.pages.pop_first() else {
            return Err(OtpError::PadExhausted);
        };
        self.burned.insert(page_id);
        Ok(page)
    }

    /// Pop and mark as burned a specific unused page by `page_id`.
    pub fn pop_page(&mut self, page_id: u64) -> Result<PadPage, OtpError> {
        if self.burned.contains(&page_id) {
            return Err(OtpError::PageAlreadyBurned(page_id));
        }
        let Some(page) = self.pages.remove(&page_id) else {
            return Err(OtpError::PageNotFound(page_id));
        };
        self.burned.insert(page_id);
        Ok(page)
    }

    /// Permanently burn and zeroize a specific unused page by `page_id`.
    pub fn burn(&mut self, page_id: u64) -> Result<(), OtpError> {
        let page = self.pop_page(page_id)?;
        drop(page); // Explicitly invokes PadPage::drop -> volatile zeroize.
        Ok(())
    }

    /// Atomically append new pages to this book, rejecting any duplicate or previously burned IDs.
    pub fn append_pages(&mut self, pages: Vec<PadPage>) -> Result<(), OtpError> {
        if pages.is_empty() {
            return Ok(());
        }

        // Validate entire batch before mutating state.
        let mut seen = BTreeSet::new();
        for page in &pages {
            if reduce(page.mac_r()) == 0 {
                return Err(OtpError::DegenerateMacKey);
            }
            if page.enc_key_len() != self.enc_key_bytes {
                return Err(OtpError::KeyLengthMismatch {
                    expected: self.enc_key_bytes,
                    actual: page.enc_key_len(),
                });
            }
            if self.burned.contains(&page.page_id)
                || self.pages.contains_key(&page.page_id)
                || !seen.insert(page.page_id)
            {
                return Err(OtpError::DuplicatePageId(page.page_id));
            }
        }

        for page in pages {
            let next = page.page_id.saturating_add(1);
            if next > self.next_id {
                self.next_id = next;
            }
            self.pages.insert(page.page_id, page);
        }

        Ok(())
    }
}

impl fmt::Debug for MemPadBook {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MemPadBook")
            .field("enc_key_bytes", &self.enc_key_bytes)
            .field("remaining", &self.pages.len())
            .field("burned_count", &self.burned.len())
            .field("next_page_id", &self.next_id)
            .finish()
    }
}

impl PadBook for MemPadBook {
    fn enc_key_bytes(&self) -> usize {
        self.enc_key_bytes()
    }
    fn remaining(&self) -> usize {
        self.remaining()
    }
    fn next_page_id(&self) -> u64 {
        self.next_page_id()
    }
    fn is_burned(&self, page_id: u64) -> bool {
        self.is_burned(page_id)
    }
    fn has_unused(&self, page_id: u64) -> bool {
        self.has_unused(page_id)
    }
    fn next_unused_page_id(&self) -> Option<u64> {
        self.next_unused_page_id()
    }
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    fn peek_unused(&self, page_id: u64) -> Option<&PadPage> {
        self.peek_unused(page_id)
    }
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    fn peek_next(&self) -> Option<&PadPage> {
        self.peek_next()
    }
    fn pop_next(&mut self) -> Result<PadPage, OtpError> {
        self.pop_next()
    }
    fn pop_page(&mut self, page_id: u64) -> Result<PadPage, OtpError> {
        self.pop_page(page_id)
    }
    fn burn(&mut self, page_id: u64) -> Result<(), OtpError> {
        self.burn(page_id)
    }
    fn append_pages(&mut self, pages: Vec<PadPage>) -> Result<(), OtpError> {
        self.append_pages(pages)
    }
}

fn derive_wal_book_keys(salt: &[u8; 32], kek: Option<&[u8; 32]>) -> ([u8; 32], [u8; 32]) {
    let mut he = Sha3_256::new();
    he.update(b"VRNM_PAD_BOOK_ENC_V2");
    he.update(salt);
    if let Some(k) = kek {
        he.update(&[1u8]);
        he.update(k);
    } else {
        he.update(&[0u8]);
    }
    let enc_key = he.finalize();

    let mut hm = Sha3_256::new();
    hm.update(b"VRNM_PAD_BOOK_MAC_V2");
    hm.update(salt);
    if let Some(k) = kek {
        hm.update(&[1u8]);
        hm.update(k);
    } else {
        hm.update(&[0u8]);
    }
    let mac_key = hm.finalize();
    (enc_key, mac_key)
}

fn pad_header_mac(mac_key: &[u8; 32], hdr_prefix: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_PAD_HDR_V2");
    h.update(mac_key);
    h.update(hdr_prefix);
    h.finalize()
}

fn pad_slot_xor_stream(
    slot_enc_key: &[u8; 32],
    page_id: u64,
    slot_idx: u64,
    buf: &mut [u8],
) {
    let mut seed = [0u8; 20 + 32 + 8 + 8];
    seed[..20].copy_from_slice(b"VRNM_PAD_SLOT_KS_V2!");
    seed[20..52].copy_from_slice(slot_enc_key);
    seed[52..60].copy_from_slice(&page_id.to_be_bytes());
    seed[60..68].copy_from_slice(&slot_idx.to_be_bytes());
    let mut ks = vec![0u8; buf.len()];
    shake256(&seed, &mut ks);
    for (b, &k) in buf.iter_mut().zip(ks.iter()) {
        *b ^= k;
    }
    zeroize_slice(&mut seed);
    zeroize_slice(&mut ks);
}

fn pad_slot_mac(
    mac_key: &[u8; 32],
    page_id: u64,
    slot_idx: u64,
    state: u8,
    ct: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_PAD_SLOT_MAC_V2");
    h.update(mac_key);
    h.update(&page_id.to_be_bytes());
    h.update(&slot_idx.to_be_bytes());
    h.update(&[state]);
    h.update(ct);
    h.finalize()
}

fn pad_wal_genesis_tip(mac_key: &[u8; 32], salt: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_PAD_WAL_GENESIS_V2");
    h.update(mac_key);
    h.update(salt);
    h.finalize()
}

fn pad_wal_chain_mac(
    mac_key: &[u8; 32],
    prev_tip: &[u8; 32],
    op: u8,
    seq: u64,
    page_id: u64,
    page_id_inv: u64,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_PAD_WAL_CHAIN_V2");
    h.update(mac_key);
    h.update(prev_tip);
    h.update(&[op]);
    h.update(&seq.to_be_bytes());
    h.update(&page_id.to_be_bytes());
    h.update(&page_id_inv.to_be_bytes());
    h.finalize()
}

fn pad_hwm_mac(mac_key: &[u8; 32], burn_count: u64, chain_tip: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_PAD_HWM_V2");
    h.update(mac_key);
    h.update(&burn_count.to_be_bytes());
    h.update(chain_tip);
    h.finalize()
}

fn persist_pad_hwm(
    hwm_path: &Path,
    burn_count: u64,
    chain_tip: &[u8; 32],
    mac_key: &[u8; 32],
) -> Result<(), OtpError> {
    let mut buf = [0u8; HWM_RECORD_LEN];
    buf[0..8].copy_from_slice(HWM_MAGIC);
    buf[8..16].copy_from_slice(&burn_count.to_be_bytes());
    buf[16..48].copy_from_slice(chain_tip);
    let mac = pad_hwm_mac(mac_key, burn_count, chain_tip);
    buf[48..80].copy_from_slice(&mac);

    let mut rand_suffix = [0u8; 8];
    fill_os_random(&mut rand_suffix);
    let mut tmp_os = hwm_path.as_os_str().to_os_string();
    tmp_os.push(format!(".tmp.{:016x}", u64::from_le_bytes(rand_suffix)));
    let tmp_path = PathBuf::from(tmp_os);

    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let res = opts
        .open(&tmp_path)
        .and_then(|mut f| {
            f.write_all(&buf)?;
            f.sync_all()
        })
        .and_then(|_| fs::rename(&tmp_path, hwm_path));
    zeroize_slice(&mut buf);
    if let Err(e) = res {
        let _ = fs::remove_file(&tmp_path);
        return Err(e.into());
    }
    sync_parent_dir(hwm_path)?;
    Ok(())
}

/// M-18: Open `<path>.hwm` without TOCTOU `exists()` check, enforcing `O_NOFOLLOW`, regular-file
/// `fstat`, and exact `HWM_RECORD_LEN` bounded read before MAC verification.
fn try_read_and_verify_pad_hwm(
    hwm_path: &Path,
    mac_key: &[u8; 32],
) -> Result<Option<(u64, [u8; 32])>, OtpError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    if UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(UNIX_O_NOFOLLOW);
    }
    let mut f = match opts.open(hwm_path) {
        Ok(file) => file,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e.into()),
    };
    let meta = f.metadata()?;
    if !meta.file_type().is_file() {
        return Err(OtpError::CorruptStorage(
            "M-18: pad book HWM anchor path is not a regular file".into(),
        ));
    }
    if meta.len() != HWM_RECORD_LEN as u64 {
        return Err(OtpError::CorruptStorage(
            "corrupted pad book HWM anchor header or length".into(),
        ));
    }
    let mut raw = [0u8; HWM_RECORD_LEN];
    f.read_exact(&mut raw)?;
    if &raw[0..8] != HWM_MAGIC {
        return Err(OtpError::CorruptStorage(
            "corrupted pad book HWM anchor header or length".into(),
        ));
    }
    let burn_count = u64::from_be_bytes(raw[8..16].try_into().unwrap());
    let mut chain_tip = [0u8; 32];
    chain_tip.copy_from_slice(&raw[16..48]);
    let mut stored_mac = [0u8; 32];
    stored_mac.copy_from_slice(&raw[48..80]);
    let expected = pad_hwm_mac(mac_key, burn_count, &chain_tip);
    if !ct_eq_32(&stored_mac, &expected) {
        return Err(OtpError::CorruptStorage(
            "pad book HWM anchor MAC verification failed".into(),
        ));
    }
    Ok(Some((burn_count, chain_tip)))
}

/// Crash-safe, disk-backed one-time pad book with authenticated + encrypted slots, a
/// MAC-chained append-only Write-Ahead Log (`*.wal`), and a companion atomic HWM anchor
/// (`*.hwm`) (`MED-10`).
///
/// # Durability & Zero Two-Time-Pad Guarantee
/// Before ANY popped page is returned to the caller (or any burn completes):
/// 1. A MAC-chained `BURN(seq, page_id)` record is appended to `<path>.wal` and `fsync`ed,
///    and `<path>.hwm` is atomically advanced (`tmp -> fsync -> rename -> dir fsync`).
/// 2. The page's `state`, encrypted `mac_r`/`mac_s`/`enc_key`, and `slot_mac` bytes in `<path>`
///    are overwritten in place with zeros and `File::sync_all()` (`fsync`) is called.
/// 3. Only then is the page removed from RAM and returned/dropped.
pub struct WalPadBook {
    data_path: PathBuf,
    wal_path: PathBuf,
    hwm_path: PathBuf,
    data_file: File,
    wal_file: File,
    enc_key_bytes: usize,
    slot_enc_key: [u8; 32],
    auth_mac_key: [u8; 32],
    book_salt: [u8; 32],
    wal_seq: u64,
    wal_chain_tip: [u8; 32],
    pages: BTreeMap<u64, PadPage>,
    slot_map: BTreeMap<u64, u64>, // page_id -> record slot index in data_file
    burned: BTreeSet<u64>,
    total_slots: u64,
    next_id: u64,
    /// L-22: Set when `persist_pad_hwm` fails after a WAL burn so subsequent `pop_page` calls
    /// MUST sync `.hwm` first and can never advance `wal_seq` past `hwm_burns + 1`.
    hwm_sync_pending: bool,
}

impl Drop for WalPadBook {
    fn drop(&mut self) {
        zeroize_slice(&mut self.slot_enc_key);
        zeroize_slice(&mut self.auth_mac_key);
        zeroize_slice(&mut self.book_salt);
        zeroize_slice(&mut self.wal_chain_tip);
    }
}

impl WalPadBook {
    /// Compute the companion WAL path (`<path>.wal`) for a given pad data file path.
    pub fn wal_path_for(path: &Path) -> PathBuf {
        let mut os = path.as_os_str().to_os_string();
        os.push(".wal");
        PathBuf::from(os)
    }

    /// Compute the companion MAC-authenticated HWM anchor path (`<path>.hwm`).
    pub fn hwm_path_for(path: &Path) -> PathBuf {
        let mut os = path.as_os_str().to_os_string();
        os.push(".hwm");
        PathBuf::from(os)
    }

    /// Path to the binary pad data file.
    #[inline]
    pub fn data_path(&self) -> &Path {
        &self.data_path
    }

    /// Path to the companion append-only WAL file.
    #[inline]
    pub fn wal_path(&self) -> &Path {
        &self.wal_path
    }

    /// Path to the companion MAC-authenticated HWM anchor file.
    #[inline]
    pub fn hwm_path(&self) -> &Path {
        &self.hwm_path
    }

    /// Create a crash-safe authenticated + encrypted `WalPadBook` protected by an external
    /// 32-byte Key Encryption Key (`kek`) with mandatory companion HWM anchor (`MED-10` / `HIGH-05`).
    pub fn create_encrypted(
        path: impl AsRef<Path>,
        enc_key_bytes: usize,
        initial_pages: Vec<PadPage>,
        kek: &[u8; 32],
    ) -> Result<Self, OtpError> {
        Self::create_inner(path, enc_key_bytes, initial_pages, Some(kek))
    }

    /// Alias for [`Self::create_encrypted`] requiring an external 32-byte KEK (`HIGH-05`).
    pub fn create_with_kek(
        path: impl AsRef<Path>,
        enc_key_bytes: usize,
        initial_pages: Vec<PadPage>,
        kek: &[u8; 32],
    ) -> Result<Self, OtpError> {
        Self::create_encrypted(path, enc_key_bytes, initial_pages, kek)
    }

    /// Create a crash-safe `WalPadBook` on disk with `initial_pages`.
    ///
    /// On `mainnet` builds (`HIGH-05`), self-keyed storage without an external KEK FAILS CLOSED;
    /// callers MUST supply a passphrase/KMS-derived KEK via [`Self::create_encrypted`] /
    /// [`Self::create_with_kek`].
    pub fn create(
        path: impl AsRef<Path>,
        enc_key_bytes: usize,
        initial_pages: Vec<PadPage>,
    ) -> Result<Self, OtpError> {
        #[cfg(feature = "mainnet")]
        {
            let _ = (path, enc_key_bytes, initial_pages);
            return Err(OtpError::CorruptStorage(
                "HIGH-05: mainnet builds forbid self-keyed plaintext WalPadBook; use create_encrypted / create_with_kek with an external KEK"
                    .into(),
            ));
        }
        #[cfg(not(feature = "mainnet"))]
        Self::create_inner(path, enc_key_bytes, initial_pages, None)
    }

    fn create_inner(
        path: impl AsRef<Path>,
        enc_key_bytes: usize,
        initial_pages: Vec<PadPage>,
        kek: Option<&[u8; 32]>,
    ) -> Result<Self, OtpError> {
        if enc_key_bytes > MAX_SANE_ENC_KEY_BYTES {
            return Err(OtpError::CorruptStorage(format!(
                "enc_key_bytes {enc_key_bytes} exceeds limit {MAX_SANE_ENC_KEY_BYTES}"
            )));
        }

        let data_path = path.as_ref().to_path_buf();
        let wal_path = Self::wal_path_for(&data_path);
        let hwm_path = Self::hwm_path_for(&data_path);

        if let Some(parent) = data_path.parent()
            && !parent.as_os_str().is_empty()
        {
            let mut db = fs::DirBuilder::new();
            db.recursive(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                db.mode(0o700);
            }
            db.create(parent)?;
        }

        if hwm_path.exists() {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                format!(
                    "companion HWM anchor already exists at {} (refusing to overwrite)",
                    hwm_path.display()
                ),
            )
            .into());
        }

        // H-02 / M-06 / M-15: Atomically create exclusive new files (`create_new(true)` +
        // `O_NOFOLLOW` + regular-file verification) so existing pad/WAL files and symlinks
        // can never be overwritten or raced.
        let mut data_file = open_secret_file(&data_path, true)?;
        let wal_res = open_secret_file(&wal_path, true);
        let mut wal_file = match wal_res {
            Ok(f) => f,
            Err(e) => {
                drop(data_file);
                let _ = fs::remove_file(&data_path);
                return Err(e.into());
            }
        };
        data_file.try_lock().map_err(|_| {
            io::Error::new(
                io::ErrorKind::WouldBlock,
                "WalPadBook data file is exclusively locked by another active instance",
            )
        })?;
        wal_file.try_lock().map_err(|_| {
            io::Error::new(
                io::ErrorKind::WouldBlock,
                "WalPadBook WAL file is exclusively locked by another active instance",
            )
        })?;
        data_file.set_len(0)?;
        data_file.seek(SeekFrom::Start(0))?;
        wal_file.set_len(0)?;
        wal_file.seek(SeekFrom::Start(0))?;

        let mut book_salt = [0u8; 32];
        fill_os_random(&mut book_salt);
        let (raw_slot_enc_key, raw_auth_mac_key) = derive_wal_book_keys(&book_salt, kek);
        let slot_enc_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_slot_enc_key);
        let auth_mac_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_auth_mac_key);
        let flags = if kek.is_some() { PAD_FLAG_EXTERNAL_KEK } else { 0 };

        // Write authenticated 88-byte v2 data header.
        let mut header = [0u8; PAD_HEADER_LEN as usize];
        header[0..8].copy_from_slice(PAD_MAGIC);
        header[8..12].copy_from_slice(&PAD_VERSION.to_be_bytes());
        header[12..16].copy_from_slice(&(enc_key_bytes as u32).to_be_bytes());
        header[16..20].copy_from_slice(&flags.to_be_bytes());
        header[20..24].copy_from_slice(&0u32.to_be_bytes());
        header[24..56].copy_from_slice(&book_salt);
        let hdr_mac = pad_header_mac(auth_mac_key_guard.as_bytes(), &header[0..56]);
        header[56..88].copy_from_slice(&hdr_mac);
        data_file.write_all(&header)?;
        data_file.sync_all()?;

        // Write 8-byte v2 WAL header.
        wal_file.write_all(WAL_MAGIC)?;
        wal_file.sync_all()?;

        let wal_chain_tip = pad_wal_genesis_tip(auth_mac_key_guard.as_bytes(), &book_salt);
        persist_pad_hwm(&hwm_path, 0, &wal_chain_tip, auth_mac_key_guard.as_bytes())?;

        // Persist directory entries for newly created pad & WAL files on Unix.
        sync_parent_dir(&data_path)?;

        let slot_enc_key = *slot_enc_key_guard.as_bytes();
        let auth_mac_key = *auth_mac_key_guard.as_bytes();
        drop(slot_enc_key_guard);
        drop(auth_mac_key_guard);

        let mut book = Self {
            data_path,
            wal_path,
            hwm_path,
            data_file,
            wal_file,
            enc_key_bytes,
            slot_enc_key,
            auth_mac_key,
            book_salt,
            wal_seq: 0,
            wal_chain_tip,
            pages: BTreeMap::new(),
            slot_map: BTreeMap::new(),
            burned: BTreeSet::new(),
            total_slots: 0,
            next_id: 0,
            hwm_sync_pending: false,
        };

        book.append_pages(initial_pages)?;
        Ok(book)
    }

    /// Generate a synchronized pair of crash-safe `WalPadBook`s persisted at `path_a` and `path_b`.
    pub fn generate_pair(
        path_a: impl AsRef<Path>,
        path_b: impl AsRef<Path>,
        num_pages: usize,
        enc_key_bytes: usize,
    ) -> Result<(Self, Self), OtpError> {
        let mut pages_a = Vec::with_capacity(num_pages);
        let mut pages_b = Vec::with_capacity(num_pages);
        for i in 0..num_pages {
            let p_a = PadPage::generate(i as u64, enc_key_bytes);
            let p_b = p_a.duplicate_for_peer();
            pages_a.push(p_a);
            pages_b.push(p_b);
        }
        let book_a = Self::create(path_a, enc_key_bytes, pages_a)?;
        let book_b = Self::create(path_b, enc_key_bytes, pages_b)?;
        Ok((book_a, book_b))
    }

    /// Open and crash-recover a KEK-encrypted `WalPadBook`, strictly requiring the companion
    /// MAC-authenticated `<path>.hwm` anchor to exist and verifying every slot/WAL MAC (`MED-10` / `HIGH-05`).
    pub fn open_encrypted(path: impl AsRef<Path>, kek: &[u8; 32]) -> Result<Self, OtpError> {
        Self::open_inner(path, Some(kek), true)
    }

    /// Alias for [`Self::open_encrypted`] requiring an external 32-byte KEK and `.hwm` anchor (`HIGH-05`).
    pub fn open_with_kek(path: impl AsRef<Path>, kek: &[u8; 32]) -> Result<Self, OtpError> {
        Self::open_encrypted(path, kek)
    }

    /// Open and crash-recover an unencrypted dev/test `WalPadBook` while strictly requiring
    /// `<path>.hwm` presence (failing closed on missing `.hwm` rollback attempts, `HIGH-05`).
    /// Fails closed on `mainnet` builds (which require an external KEK via [`Self::open_encrypted`]).
    pub fn open_strict(path: impl AsRef<Path>) -> Result<Self, OtpError> {
        #[cfg(feature = "mainnet")]
        {
            let _ = path;
            return Err(OtpError::CorruptStorage(
                "HIGH-05: mainnet builds forbid self-keyed plaintext WalPadBook; use open_encrypted / open_with_kek with an external KEK"
                    .into(),
            ));
        }
        #[cfg(not(feature = "mainnet"))]
        Self::open_inner(path, None, true)
    }

    /// Open and crash-recover an existing `WalPadBook` from disk.
    ///
    /// On `mainnet` builds (`HIGH-05`), fails closed requiring an external KEK via
    /// [`Self::open_encrypted`]. On non-mainnet dev/test builds, replays MAC-chained `<path>.wal`,
    /// checks companion `<path>.hwm` anchor when present, and verifies all slot MACs.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, OtpError> {
        #[cfg(feature = "mainnet")]
        {
            let _ = path;
            return Err(OtpError::CorruptStorage(
                "HIGH-05: mainnet builds forbid self-keyed plaintext WalPadBook; use open_encrypted / open_with_kek with an external KEK"
                    .into(),
            ));
        }
        #[cfg(not(feature = "mainnet"))]
        Self::open_inner(path, None, true)
    }

    fn open_inner(
        path: impl AsRef<Path>,
        kek: Option<&[u8; 32]>,
        require_hwm_file: bool,
    ) -> Result<Self, OtpError> {
        let data_path = path.as_ref().to_path_buf();
        let wal_path = Self::wal_path_for(&data_path);
        let hwm_path = Self::hwm_path_for(&data_path);

        let mut data_file = open_secret_file(&data_path, false)?;
        // Acquire kernel-managed exclusive advisory lock to prevent concurrent two-time-pad (H-09).
        data_file.try_lock().map_err(|_| {
            io::Error::new(
                io::ErrorKind::WouldBlock,
                "WalPadBook data file is exclusively locked by another active instance",
            )
        })?;
        let data_len = data_file.metadata()?.len();
        if data_len < PAD_HEADER_LEN {
            return Err(OtpError::CorruptStorage(
                "pad file shorter than header".into(),
            ));
        }

        // Read & authenticate 88-byte v2 header.
        let mut header = [0u8; PAD_HEADER_LEN as usize];
        data_file.seek(SeekFrom::Start(0))?;
        data_file.read_exact(&mut header)?;
        if &header[0..8] != PAD_MAGIC {
            return Err(OtpError::CorruptStorage("invalid pad file magic".into()));
        }
        let version = u32::from_be_bytes([header[8], header[9], header[10], header[11]]);
        if version != PAD_VERSION {
            return Err(OtpError::CorruptStorage(format!(
                "unsupported pad file version {version}"
            )));
        }
        let enc_key_bytes =
            u32::from_be_bytes([header[12], header[13], header[14], header[15]]) as usize;
        if enc_key_bytes > MAX_SANE_ENC_KEY_BYTES {
            return Err(OtpError::CorruptStorage(format!(
                "invalid enc_key_bytes {enc_key_bytes}"
            )));
        }
        let flags = u32::from_be_bytes([header[16], header[17], header[18], header[19]]);
        let uses_external_kek = (flags & PAD_FLAG_EXTERNAL_KEK) != 0;
        if uses_external_kek && kek.is_none() {
            return Err(OtpError::CorruptStorage(
                "external KEK required to open encrypted pad book".into(),
            ));
        }
        if !uses_external_kek && kek.is_some() {
            return Err(OtpError::CorruptStorage(
                "unexpected external KEK for non-KEK pad book".into(),
            ));
        }
        let mut book_salt = [0u8; 32];
        book_salt.copy_from_slice(&header[24..56]);
        let mut stored_hdr_mac = [0u8; 32];
        stored_hdr_mac.copy_from_slice(&header[56..88]);

        let (raw_slot_enc_key, raw_auth_mac_key) = derive_wal_book_keys(&book_salt, kek);
        let slot_enc_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_slot_enc_key);
        let auth_mac_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_auth_mac_key);
        let expected_hdr_mac = pad_header_mac(auth_mac_key_guard.as_bytes(), &header[0..56]);
        if !ct_eq_32(&stored_hdr_mac, &expected_hdr_mac) {
            return Err(OtpError::CorruptStorage(
                "pad file header MAC verification failed (wrong KEK or corrupted header)".into(),
            ));
        }

        let record_size = Self::record_size_for(enc_key_bytes);
        let body_len = data_len - PAD_HEADER_LEN;
        let total_slots = body_len / record_size as u64;
        let valid_len = PAD_HEADER_LEN + total_slots * record_size as u64;

        // M-18: Read companion HWM anchor directly (no TOCTOU exists(), O_NOFOLLOW + bounded read).
        let hwm_state = try_read_and_verify_pad_hwm(&hwm_path, auth_mac_key_guard.as_bytes())?;
        if hwm_state.is_none() && require_hwm_file {
            return Err(OtpError::CorruptStorage(
                "missing companion pad book HWM anchor (refusing WAL rollback risk)".into(),
            ));
        }

        // M-01: Open, lock, and replay MAC-chained `<path>.wal` FIRST before scanning data slots.
        let mut wal_file = match open_secret_file(&wal_path, false) {
            Ok(f) => {
                f.try_lock().map_err(|_| {
                    io::Error::new(
                        io::ErrorKind::WouldBlock,
                        "WalPadBook WAL file is exclusively locked by another active instance",
                    )
                })?;
                f
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if total_slots > 0 || hwm_state.is_some() {
                    return Err(OtpError::CorruptStorage(
                        "companion WAL file missing for non-empty pad book (refusing to risk pad reuse)"
                            .into(),
                    ));
                }
                let mut f = open_secret_file(&wal_path, true)?;
                f.try_lock().map_err(|_| {
                    io::Error::new(
                        io::ErrorKind::WouldBlock,
                        "WalPadBook WAL file is exclusively locked by another active instance",
                    )
                })?;
                f.write_all(WAL_MAGIC)?;
                f.sync_all()?;
                sync_parent_dir(&wal_path)?;
                f
            }
            Err(e) => {
                return Err(e.into());
            }
        };

        let wal_len = wal_file.metadata()?.len();
        let mut wal_burned = BTreeSet::new();
        let mut wal_seq: u64 = 0;
        let mut wal_chain_tip = pad_wal_genesis_tip(auth_mac_key_guard.as_bytes(), &book_salt);
        let mut observed_tip_at_hwm: Option<[u8; 32]> = match hwm_state {
            Some((0, _)) => Some(wal_chain_tip),
            _ => None,
        };

        if wal_len == 0 {
            if total_slots > 0 || hwm_state.is_some() {
                return Err(OtpError::CorruptStorage(
                    "companion WAL file is empty for non-empty pad book".into(),
                ));
            }
            wal_file.write_all(WAL_MAGIC)?;
            wal_file.sync_all()?;
        } else {
            if wal_len < WAL_HEADER_LEN {
                return Err(OtpError::CorruptStorage(
                    "WAL file shorter than magic header".into(),
                ));
            }
            let mut wal_hdr = [0u8; WAL_HEADER_LEN as usize];
            wal_file.seek(SeekFrom::Start(0))?;
            wal_file.read_exact(&mut wal_hdr)?;
            if &wal_hdr != WAL_MAGIC {
                return Err(OtpError::CorruptStorage("invalid WAL magic header".into()));
            }

            let wal_body = wal_len - WAL_HEADER_LEN;
            let num_wal_recs = wal_body / WAL_RECORD_LEN as u64;
            let mut valid_wal_end = WAL_HEADER_LEN;
            let mut wal_rec = [0u8; WAL_RECORD_LEN];

            for i in 0..num_wal_recs {
                wal_file.read_exact(&mut wal_rec)?;
                let op = wal_rec[0];
                let seq = u64::from_be_bytes(wal_rec[1..9].try_into().unwrap());
                let pid = u64::from_be_bytes(wal_rec[9..17].try_into().unwrap());
                let pid_inv = u64::from_be_bytes(wal_rec[17..25].try_into().unwrap());
                let mut rec_mac = [0u8; 32];
                rec_mac.copy_from_slice(&wal_rec[25..57]);
                let expected_mac = pad_wal_chain_mac(
                    auth_mac_key_guard.as_bytes(),
                    &wal_chain_tip,
                    op,
                    seq,
                    pid,
                    pid_inv,
                );
                if op == WAL_OP_BURN
                    && seq == wal_seq
                    && pid_inv == !pid
                    && ct_eq_32(&rec_mac, &expected_mac)
                {
                    wal_burned.insert(pid);
                    wal_chain_tip = expected_mac;
                    wal_seq = wal_seq.saturating_add(1);
                    if let Some((hwm_burns, _)) = hwm_state
                        && wal_seq == hwm_burns
                    {
                        observed_tip_at_hwm = Some(wal_chain_tip);
                    }
                    valid_wal_end = WAL_HEADER_LEN + (i + 1) * WAL_RECORD_LEN as u64;
                } else {
                    // Fail closed on ANY corrupted full-length WAL record; silently truncating
                    // a full record could un-burn a spent pad page and cause a two-time-pad.
                    return Err(OtpError::CorruptStorage(format!(
                        "corrupt or unauthenticated WAL record at index {i} of {num_wal_recs}"
                    )));
                }
            }

            // Truncate ONLY strictly partial trailing bytes (< WAL_RECORD_LEN) after all full records validate.
            if valid_wal_end != wal_len {
                wal_file.set_len(valid_wal_end)?;
                wal_file.sync_all()?;
            }
        }

        // Cross-check replayed WAL chain against companion authenticated HWM anchor (MED-10 / M-11).
        if let Some((hwm_burns, hwm_tip)) = hwm_state {
            if wal_seq < hwm_burns {
                return Err(OtpError::CorruptStorage(format!(
                    "pad WAL truncation/rollback detected: WAL seq={wal_seq} lags authenticated HWM anchor burns={hwm_burns}"
                )));
            }
            if wal_seq > hwm_burns.saturating_add(1) {
                return Err(OtpError::CorruptStorage(format!(
                    "M-11: pad WAL seq={wal_seq} exceeds authenticated HWM anchor burns={hwm_burns} by > 1 (possible WAL/HWM fork)"
                )));
            }
            match observed_tip_at_hwm {
                Some(tip_at_hwm) if ct_eq_32(&tip_at_hwm, &hwm_tip) => {}
                _ => {
                    return Err(OtpError::CorruptStorage(
                        "M-11: pad WAL MAC chain diverges from authenticated HWM anchor tip (WAL fork detected)"
                            .into(),
                    ));
                }
            }
            if wal_seq > hwm_burns {
                persist_pad_hwm(&hwm_path, wal_seq, &wal_chain_tip, auth_mac_key_guard.as_bytes())?;
            }
        } else {
            persist_pad_hwm(&hwm_path, wal_seq, &wal_chain_tip, auth_mac_key_guard.as_bytes())?;
        }

        let mut needs_data_sync = false;
        if valid_len != data_len {
            // Overwrite any incomplete trailing record bytes with zeros and fsync BEFORE
            // truncating so the OS cannot drop dirty zeroed pages.
            let tail_len = (data_len - valid_len) as usize;
            let zeros = vec![0u8; tail_len];
            data_file.seek(SeekFrom::Start(valid_len))?;
            data_file.write_all(&zeros)?;
            data_file.sync_all()?;
            data_file.set_len(valid_len)?;
            needs_data_sync = true;
        }

        // Read, authenticate, and decrypt all page slots from the data file.
        let mut pages = BTreeMap::new();
        let mut slot_map = BTreeMap::new();
        let mut burned = BTreeSet::new();
        let mut next_id: u64 = 0;

        struct ZeroizeBuf(Vec<u8>);
        impl Drop for ZeroizeBuf {
            fn drop(&mut self) {
                zeroize_slice(&mut self.0);
            }
        }
        let mut rec_guard = ZeroizeBuf(vec![0u8; record_size]);
        let mut slots_needing_wipe: Vec<u64> = Vec::new();
        let ct_len = 16 + 16 + enc_key_bytes;

        data_file.seek(SeekFrom::Start(PAD_HEADER_LEN))?;
        for slot_idx in 0..total_slots {
            data_file.read_exact(&mut rec_guard.0)?;
            let rec_buf = &rec_guard.0;
            let page_id = u64::from_be_bytes(rec_buf[0..8].try_into().unwrap());
            let state = rec_buf[8];
            let next = page_id.saturating_add(1);
            if next > next_id {
                next_id = next;
            }

            // M-01: If `page_id` is already committed as burned in `wal_file`, skip active
            // key/MAC validation (which could fail due to a torn cross-page zero-wipe crash)
            // and finish zero-wiping the slot on disk.
            if wal_burned.contains(&page_id) {
                if burned.contains(&page_id) || pages.contains_key(&page_id) {
                    return Err(OtpError::CorruptStorage(format!(
                        "duplicate page_id {page_id} in pad file"
                    )));
                }
                burned.insert(page_id);
                if rec_buf[8..].iter().any(|&b| b != 0) {
                    slots_needing_wipe.push(slot_idx);
                }
                continue;
            }

            match state {
                PAGE_STATE_BURNED => {
                    if burned.contains(&page_id) || pages.contains_key(&page_id) {
                        return Err(OtpError::CorruptStorage(format!(
                            "duplicate page_id {page_id} in pad file"
                        )));
                    }
                    burned.insert(page_id);
                    // Defense-in-depth: if any key/MAC byte in a burned slot is non-zero, wipe it.
                    if rec_buf[9..].iter().any(|&b| b != 0) {
                        slots_needing_wipe.push(slot_idx);
                    }
                }
                PAGE_STATE_ACTIVE => {
                    if burned.contains(&page_id) || pages.contains_key(&page_id) {
                        return Err(OtpError::CorruptStorage(format!(
                            "duplicate page_id {page_id} in pad file"
                        )));
                    }
                    let ct = &rec_buf[9..9 + ct_len];
                    let mut stored_slot_mac = [0u8; PAGE_SLOT_MAC_BYTES];
                    stored_slot_mac.copy_from_slice(&rec_buf[9 + ct_len..9 + ct_len + PAGE_SLOT_MAC_BYTES]);
                    let expected_slot_mac =
                        pad_slot_mac(auth_mac_key_guard.as_bytes(), page_id, slot_idx, state, ct);
                    if !ct_eq_32(&stored_slot_mac, &expected_slot_mac) {
                        return Err(OtpError::CorruptStorage(format!(
                            "slot MAC authentication failed at slot {slot_idx}"
                        )));
                    }
                    let mut pt = ZeroizeBuf(ct.to_vec());
                    pad_slot_xor_stream(slot_enc_key_guard.as_bytes(), page_id, slot_idx, &mut pt.0);
                    let mac_r = u128::from_be_bytes(pt.0[0..16].try_into().unwrap());
                    let mac_s = u128::from_be_bytes(pt.0[16..32].try_into().unwrap());
                    if mac_r == 0 || mac_r >= PRIME_P || mac_s >= PRIME_P {
                        return Err(OtpError::CorruptStorage(format!(
                            "degenerate or non-canonical MAC key scalar at slot {slot_idx}"
                        )));
                    }
                    let enc_key = pt.0[32..32 + enc_key_bytes].to_vec();
                    let page = PadPage::from_raw_checked(page_id, enc_key, mac_r, mac_s)?;
                    pages.insert(page_id, page);
                    slot_map.insert(page_id, slot_idx);
                }
                other => {
                    return Err(OtpError::CorruptStorage(format!(
                        "invalid page state byte 0x{other:02x} at slot {slot_idx}"
                    )));
                }
            }
        }
        drop(rec_guard);

        // Record any WAL-burned page IDs that did not have a slot in `data_file` as burned too.
        for pid in wal_burned {
            burned.insert(pid);
            let next = pid.saturating_add(1);
            if next > next_id {
                next_id = next;
            }
            if let Some(page) = pages.remove(&pid) {
                drop(page);
            }
            if let Some(slot_idx) = slot_map.remove(&pid) {
                slots_needing_wipe.push(slot_idx);
            }
        }

        if !slots_needing_wipe.is_empty() {
            let zeros = vec![0u8; 1 + 16 + 16 + enc_key_bytes + PAGE_SLOT_MAC_BYTES];
            for slot_idx in slots_needing_wipe {
                let offset = Self::slot_wipe_offset(slot_idx, record_size)?;
                data_file.seek(SeekFrom::Start(offset))?;
                data_file.write_all(&zeros)?;
            }
            needs_data_sync = true;
        }

        if needs_data_sync {
            data_file.sync_all()?;
        }

        let slot_enc_key = *slot_enc_key_guard.as_bytes();
        let auth_mac_key = *auth_mac_key_guard.as_bytes();
        drop(slot_enc_key_guard);
        drop(auth_mac_key_guard);

        Ok(Self {
            data_path,
            wal_path,
            hwm_path,
            data_file,
            wal_file,
            enc_key_bytes,
            slot_enc_key,
            auth_mac_key,
            book_salt,
            wal_seq,
            wal_chain_tip,
            pages,
            slot_map,
            burned,
            total_slots,
            next_id,
            hwm_sync_pending: false,
        })
    }

    #[inline]
    fn record_size_for(enc_key_bytes: usize) -> usize {
        PAGE_META_BYTES + enc_key_bytes
    }

    #[inline]
    fn slot_wipe_offset(slot_idx: u64, record_size: usize) -> Result<u64, OtpError> {
        let rec_off = slot_idx
            .checked_mul(record_size as u64)
            .and_then(|v| PAD_HEADER_LEN.checked_add(v))
            .and_then(|v| v.checked_add(8)) // skip 8-byte page_id; overwrite state + ct + slot_mac
            .ok_or_else(|| OtpError::CorruptStorage("slot offset overflow".into()))?;
        Ok(rec_off)
    }

    /// Step 1a: Append MAC-chained BURN record to WAL and `fsync` BEFORE retiring RAM or
    /// updating HWM (so `pop_page` can unconditionally retire the page from RAM even if HWM fails, L-11).
    fn append_wal_burn_record(&mut self, page_id: u64) -> Result<(u64, [u8; 32]), OtpError> {
        let seq = self.wal_seq;
        let page_id_inv = !page_id;
        let rec_mac = pad_wal_chain_mac(
            &self.auth_mac_key,
            &self.wal_chain_tip,
            WAL_OP_BURN,
            seq,
            page_id,
            page_id_inv,
        );
        let mut wal_rec = [0u8; WAL_RECORD_LEN];
        wal_rec[0] = WAL_OP_BURN;
        wal_rec[1..9].copy_from_slice(&seq.to_be_bytes());
        wal_rec[9..17].copy_from_slice(&page_id.to_be_bytes());
        wal_rec[17..25].copy_from_slice(&page_id_inv.to_be_bytes());
        wal_rec[25..57].copy_from_slice(&rec_mac);

        let pre_len = self.wal_file.metadata()?.len();
        let write_res = (|| -> io::Result<()> {
            self.wal_file.seek(SeekFrom::Start(pre_len))?;
            self.wal_file.write_all(&wal_rec)?;
            self.wal_file.sync_all()?;
            Ok(())
        })();
        zeroize_slice(&mut wal_rec);
        if let Err(err) = write_res {
            let _ = self.wal_file.set_len(pre_len);
            let _ = self.wal_file.sync_all();
            return Err(err.into());
        }
        let next_seq = seq
            .checked_add(1)
            .ok_or_else(|| OtpError::CorruptStorage("pad WAL sequence overflow".into()))?;
        self.wal_seq = next_seq;
        self.wal_chain_tip = rec_mac;
        Ok((next_seq, rec_mac))
    }

    /// Step 2: Overwrite state, encrypted key/MAC bytes, and `slot_mac` on disk with zeros + `fsync`.
    fn wipe_disk_slot(&mut self, slot_idx: u64) -> Result<(), OtpError> {
        let record_size = Self::record_size_for(self.enc_key_bytes);
        let wipe_offset = Self::slot_wipe_offset(slot_idx, record_size)?;
        let zeros = vec![0u8; 1 + 16 + 16 + self.enc_key_bytes + PAGE_SLOT_MAC_BYTES];
        self.data_file.seek(SeekFrom::Start(wipe_offset))?;
        self.data_file.write_all(&zeros)?;
        self.data_file.sync_all()?;
        Ok(())
    }

    /// Configured encryption key size in bytes for pages in this book.
    #[inline]
    pub fn enc_key_bytes(&self) -> usize {
        self.enc_key_bytes
    }

    /// Number of unused pages currently available.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.pages.len()
    }

    /// Next monotonic `page_id` to allocate when replenishing this book.
    #[inline]
    pub fn next_page_id(&self) -> u64 {
        self.next_id
    }

    /// Returns `true` if `page_id` has been permanently burned.
    #[inline]
    pub fn is_burned(&self, page_id: u64) -> bool {
        self.burned.contains(&page_id)
    }

    /// Returns `true` if `page_id` is currently available (without exposing secret key bytes).
    #[inline]
    pub fn has_unused(&self, page_id: u64) -> bool {
        self.pages.contains_key(&page_id)
    }

    /// Returns the lowest-ID unused `page_id` (without exposing secret key bytes).
    #[inline]
    pub fn next_unused_page_id(&self) -> Option<u64> {
        self.pages.keys().next().copied()
    }

    /// Returns the lowest-ID unused `page_id >= min_id` (without exposing secret key bytes, `M-20`).
    #[inline]
    pub fn next_unused_page_id_from(&self, min_id: u64) -> Option<u64> {
        self.pages.range(min_id..).next().map(|(&id, _)| id)
    }

    /// Borrow an unused page by `page_id` without burning it (gated to test/bench-sim builds;
    /// mainnet callers MUST use `has_unused` + consuming `pop_page`, `MED-10`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[inline]
    pub fn peek_unused(&self, page_id: u64) -> Option<&PadPage> {
        self.pages.get(&page_id)
    }

    /// Borrow the lowest-ID unused page without burning it (gated to test/bench-sim builds;
    /// mainnet callers MUST use `next_unused_page_id` + consuming `pop_next`, `MED-10`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[inline]
    pub fn peek_next(&self) -> Option<&PadPage> {
        self.pages.values().next()
    }

    /// Crash-safely burn (WAL + HWM + disk zero-overwrite + fsync) and return the lowest-ID unused page.
    pub fn pop_next(&mut self) -> Result<PadPage, OtpError> {
        let Some(&page_id) = self.pages.keys().next() else {
            return Err(OtpError::PadExhausted);
        };
        self.pop_page(page_id)
    }

    /// Crash-safely burn (WAL + HWM + disk zero-overwrite + fsync) and return a specific unused page.
    pub fn pop_page(&mut self, page_id: u64) -> Result<PadPage, OtpError> {
        if self.burned.contains(&page_id) {
            return Err(OtpError::PageAlreadyBurned(page_id));
        }
        let Some(&slot_idx) = self.slot_map.get(&page_id) else {
            return Err(OtpError::PageNotFound(page_id));
        };

        // L-22: If a previous `pop_page` failed inside `persist_pad_hwm`, force `.hwm` to catch up
        // to `self.wal_seq` BEFORE appending another WAL burn record so `wal_seq` can NEVER exceed
        // `hwm_burns + 1` (preventing permanent reopen lockout after two transient HWM errors).
        if self.hwm_sync_pending {
            persist_pad_hwm(
                &self.hwm_path,
                self.wal_seq,
                &self.wal_chain_tip,
                &self.auth_mac_key,
            )?;
            self.hwm_sync_pending = false;
        }

        // Step 1a: Durability FIRST - fsync MAC-chained WAL burn before releasing RAM.
        let (next_seq, rec_mac) = self.append_wal_burn_record(page_id)?;

        // L-11: Immediately retire page from RAM (`pages`/`slot_map`) and mark `burned` as soon
        // as WAL fsync succeeds, BEFORE `persist_pad_hwm` and disk wipe, so an HWM error can
        // NEVER leave a WAL-burned page usable in RAM on the live handle.
        self.slot_map.remove(&page_id);
        self.burned.insert(page_id);
        let page = self
            .pages
            .remove(&page_id)
            .ok_or(OtpError::PageNotFound(page_id))?;

        // Step 1b: Advance companion atomic HWM anchor.
        if let Err(err) = persist_pad_hwm(&self.hwm_path, next_seq, &rec_mac, &self.auth_mac_key) {
            self.hwm_sync_pending = true;
            drop(page); // Volatile-zeroize in RAM.
            return Err(err);
        }

        // Step 2: Overwrite on-disk key bytes with zeros + fsync.
        if let Err(err) = self.wipe_disk_slot(slot_idx) {
            drop(page); // Volatile-zeroize in RAM.
            return Err(err);
        }

        Ok(page)
    }

    /// Crash-safely burn and zeroize a specific unused page both on disk and in RAM.
    pub fn burn(&mut self, page_id: u64) -> Result<(), OtpError> {
        let page = self.pop_page(page_id)?;
        drop(page);
        Ok(())
    }

    /// Atomically encrypt, MAC-authenticate, persist, and append new pages to disk (`fsync`) and memory.
    pub fn append_pages(&mut self, pages: Vec<PadPage>) -> Result<(), OtpError> {
        if pages.is_empty() {
            return Ok(());
        }

        // Validate batch before touching disk or state.
        let mut seen = BTreeSet::new();
        for page in &pages {
            if reduce(page.mac_r()) == 0 {
                return Err(OtpError::DegenerateMacKey);
            }
            if page.enc_key_len() != self.enc_key_bytes {
                return Err(OtpError::KeyLengthMismatch {
                    expected: self.enc_key_bytes,
                    actual: page.enc_key_len(),
                });
            }
            if self.burned.contains(&page.page_id)
                || self.pages.contains_key(&page.page_id)
                || !seen.insert(page.page_id)
            {
                return Err(OtpError::DuplicatePageId(page.page_id));
            }
        }

        let record_size = Self::record_size_for(self.enc_key_bytes);
        let ct_len = 16 + 16 + self.enc_key_bytes;
        let new_total_slots = self
            .total_slots
            .checked_add(pages.len() as u64)
            .ok_or_else(|| OtpError::CorruptStorage("pad slot count overflow".into()))?;
        let _end_offset = new_total_slots
            .checked_mul(record_size as u64)
            .and_then(|v| PAD_HEADER_LEN.checked_add(v))
            .ok_or_else(|| OtpError::CorruptStorage("pad file size overflow".into()))?;
        let buf_len = record_size
            .checked_mul(pages.len())
            .ok_or_else(|| OtpError::CorruptStorage("append batch size overflow".into()))?;
        let mut buf = vec![0u8; buf_len];
        for (i, page) in pages.iter().enumerate() {
            let slot_idx = self.total_slots + i as u64;
            let base = i * record_size;
            buf[base..base + 8].copy_from_slice(&page.page_id.to_be_bytes());
            buf[base + 8] = PAGE_STATE_ACTIVE;
            let ct_slice = &mut buf[base + 9..base + 9 + ct_len];
            ct_slice[0..16].copy_from_slice(&page.mac_r().to_be_bytes());
            ct_slice[16..32].copy_from_slice(&page.mac_s().to_be_bytes());
            ct_slice[32..32 + self.enc_key_bytes].copy_from_slice(page.enc_key());
            pad_slot_xor_stream(&self.slot_enc_key, page.page_id, slot_idx, ct_slice);
            let smac = pad_slot_mac(
                &self.auth_mac_key,
                page.page_id,
                slot_idx,
                PAGE_STATE_ACTIVE,
                ct_slice,
            );
            buf[base + 9 + ct_len..base + 9 + ct_len + PAGE_SLOT_MAC_BYTES].copy_from_slice(&smac);
        }

        let write_res = (|| -> io::Result<()> {
            self.data_file.seek(SeekFrom::End(0))?;
            self.data_file.write_all(&buf)?;
            self.data_file.sync_all()?;
            Ok(())
        })();
        zeroize_slice(&mut buf);
        if let Err(err) = write_res {
            let committed_len = PAD_HEADER_LEN + self.total_slots * record_size as u64;
            // Zero-overwrite any partially written key bytes on disk before truncating (L-03).
            if let Ok(meta) = self.data_file.metadata()
                && meta.len() > committed_len
            {
                let partial_len = (meta.len() - committed_len) as usize;
                let zeros = vec![0u8; partial_len.min(buf_len)];
                let _ = self.data_file.seek(SeekFrom::Start(committed_len));
                let _ = self.data_file.write_all(&zeros);
                let _ = self.data_file.sync_all();
            }
            let _ = self.data_file.set_len(committed_len);
            let _ = self.data_file.sync_all();
            return Err(err.into());
        }

        for page in pages {
            let slot_idx = self.total_slots;
            self.total_slots += 1;
            let next = page.page_id.saturating_add(1);
            if next > self.next_id {
                self.next_id = next;
            }
            self.slot_map.insert(page.page_id, slot_idx);
            self.pages.insert(page.page_id, page);
        }

        Ok(())
    }
}

impl fmt::Debug for WalPadBook {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WalPadBook")
            .field("data_path", &self.data_path)
            .field("wal_path", &self.wal_path)
            .field("enc_key_bytes", &self.enc_key_bytes)
            .field("remaining", &self.pages.len())
            .field("burned_count", &self.burned.len())
            .field("next_page_id", &self.next_id)
            .finish()
    }
}

impl PadBook for WalPadBook {
    fn enc_key_bytes(&self) -> usize {
        self.enc_key_bytes()
    }
    fn remaining(&self) -> usize {
        self.remaining()
    }
    fn next_page_id(&self) -> u64 {
        self.next_page_id()
    }
    fn is_burned(&self, page_id: u64) -> bool {
        self.is_burned(page_id)
    }
    fn has_unused(&self, page_id: u64) -> bool {
        self.has_unused(page_id)
    }
    fn next_unused_page_id(&self) -> Option<u64> {
        self.next_unused_page_id()
    }
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    fn peek_unused(&self, page_id: u64) -> Option<&PadPage> {
        self.peek_unused(page_id)
    }
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    fn peek_next(&self) -> Option<&PadPage> {
        self.peek_next()
    }
    fn pop_next(&mut self) -> Result<PadPage, OtpError> {
        self.pop_next()
    }
    fn pop_page(&mut self, page_id: u64) -> Result<PadPage, OtpError> {
        self.pop_page(page_id)
    }
    fn burn(&mut self, page_id: u64) -> Result<(), OtpError> {
        self.burn(page_id)
    }
    fn append_pages(&mut self, pages: Vec<PadPage>) -> Result<(), OtpError> {
        self.append_pages(pages)
    }
}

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

/// Open a pad or WAL file with owner-only permissions (`0600`) on Unix, `O_NOFOLLOW`,
/// regular-file verification, and atomic `create_new(true)` when creating (closing H-02 / M-15).
fn open_secret_file(path: &Path, create_new: bool) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(true);
    if create_new {
        opts.create_new(true);
    }
    #[cfg(unix)]
    {
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let file = opts.open(path)?;
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "secret pad/WAL path must be a regular file",
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(0o600))?;
    }
    Ok(file)
}

/// Fsync the parent directory of `path` on Unix so newly created file entries survive power loss.
#[cfg(unix)]
fn sync_parent_dir(path: &Path) -> io::Result<()> {
    let dir = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let f = File::open(dir)?;
    f.sync_all()
}

#[cfg(not(unix))]
fn sync_parent_dir(_path: &Path) -> io::Result<()> {
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{Instant, SystemTime, UNIX_EPOCH};

    fn unique_temp_path(label: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let pid = std::process::id();
        std::env::temp_dir().join(format!("vernam_otp_test_{label}_{pid}_{nanos}.pad"))
    }

    fn cleanup_wal_files(data_path: &Path) {
        let _ = fs::remove_file(data_path);
        let _ = fs::remove_file(WalPadBook::wal_path_for(data_path));
        let _ = fs::remove_file(WalPadBook::hwm_path_for(data_path));
    }

    #[test]
    fn test_otp_xor_word_level_and_malleability_caught_by_mac() {
        // Test across unaligned, exact 8-byte, and multi-block lengths.
        for len in [0usize, 1, 7, 8, 9, 15, 16, 17, 31, 63, 64, 255, FRAME_BYTES, 513] {
            let mut plaintext = vec![0u8; len];
            let mut key = vec![0u8; len];
            fill_os_random(&mut plaintext);
            fill_os_random(&mut key);

            let ct = otp_xor(&plaintext, &key).unwrap();
            let expected: Vec<u8> = plaintext.iter().zip(&key).map(|(a, b)| a ^ b).collect();
            assert_eq!(ct, expected, "word-level XOR diverged at len={len}");

            let mut recovered = ct.clone();
            otp_xor_in_place(&mut recovered, &key).unwrap();
            assert_eq!(recovered, plaintext, "in-place XOR roundtrip failed at len={len}");
        }

        // Key shorter than data must fail.
        assert!(matches!(
            otp_xor(&[1, 2, 3, 4], &[1, 2, 3]),
            Err(OtpError::KeyTooShort {
                required: 4,
                available: 3
            })
        ));

        // OTP malleability caught by Carter-Wegman MAC.
        let page = PadPage::generate(42, FRAME_BYTES);
        let msg = b"PAY ALICE 100 VRNM";
        let (mut ct_frame, tag) = seal_frame(&page, msg).unwrap();

        // Legitimate decryption succeeds.
        assert_eq!(open_frame(&page, &ct_frame, &tag).unwrap(), msg);

        // Attacker flips a single bit in ciphertext (classic OTP malleability attack).
        ct_frame[10] ^= 0x01;
        assert!(matches!(
            open_frame(&page, &ct_frame, &tag),
            Err(OtpError::AuthenticationFailed)
        ));

        // Standalone carter_wegman_mac / verify_mac catches single-bit flip in data or tag.
        let raw_tag = carter_wegman_mac(&ct_frame, page.mac_r(), page.mac_s());
        assert!(verify_mac(&ct_frame, page.mac_r(), page.mac_s(), &raw_tag));

        let mut bad_tag = raw_tag;
        bad_tag[15] ^= 0x80;
        assert!(!verify_mac(&ct_frame, page.mac_r(), page.mac_s(), &bad_tag));

        let mut bad_data = ct_frame;
        bad_data[0] ^= 0x01;
        assert!(!verify_mac(&bad_data, page.mac_r(), page.mac_s(), &raw_tag));
    }

    #[test]
    fn test_carter_wegman_injectivity_and_single_block_unforgeability() {
        let r = random_field_elem();
        let s = random_field_elem();

        // Distinct byte strings with trailing zeros and empty input must produce distinct tags.
        let inputs: &[&[u8]] = &[
            b"",
            b"\x00",
            b"\x00\x00",
            b"\x01",
            b"\x00\x01",
            b"\x01\x00",
            &[0x00; 15],
            &[0x00; 16],
            &[0xFF; 15],
            &[0xFF; 16],
        ];
        let mut tags = BTreeSet::new();
        for inp in inputs {
            let t = carter_wegman_mac(inp, r, s);
            assert!(verify_mac(inp, r, s, &t));
            assert!(tags.insert(t), "MAC collision detected for input {inp:?}");
        }

        // Verify 1-chunk messages depend multiplicatively on `r` (not merely `m_0 + s`).
        let r_fixed = 123456789u128;
        let s_fixed = 987654321u128;
        let t_a = u128::from_be_bytes(carter_wegman_mac(b"A", r_fixed, s_fixed));
        let t_b = u128::from_be_bytes(carter_wegman_mac(b"B", r_fixed, s_fixed));
        // m("B") - m("A") == 1, so t_b - t_a == 1 * r_fixed (mod PRIME_P), NOT 1!
        let diff = if t_b >= t_a {
            t_b - t_a
        } else {
            PRIME_P - (t_a - t_b)
        };
        assert_eq!(diff, r_fixed);
    }

    #[test]
    fn test_framing_roundtrip_and_validation() {
        for payload in [
            &b""[..],
            &b"hi"[..],
            &[0xAB; 127][..],
            &[0x55; MAX_PAYLOAD_BYTES][..],
        ] {
            let frame = pack_frame(payload).unwrap();
            assert_eq!(frame.len(), FRAME_BYTES);
            let unpacked = unpack_frame(&frame).unwrap();
            assert_eq!(unpacked.as_slice(), payload);
        }

        // Oversized payload rejected.
        assert!(matches!(
            pack_frame(&[0u8; MAX_PAYLOAD_BYTES + 1]),
            Err(OtpError::PayloadTooLarge { .. })
        ));

        // Corrupt padding detected.
        let mut frame = pack_frame(b"ok").unwrap();
        frame[FRAME_BYTES - 1] = 0x01;
        assert!(matches!(
            unpack_frame(&frame),
            Err(OtpError::InvalidFramePadding)
        ));

        // Out-of-range length prefix detected.
        let mut bad_len = [0u8; FRAME_BYTES];
        bad_len[0..2].copy_from_slice(&((MAX_PAYLOAD_BYTES + 1) as u16).to_be_bytes());
        assert!(matches!(
            unpack_frame(&bad_len),
            Err(OtpError::InvalidFrameLength { .. })
        ));
    }

    #[test]
    fn test_drop_and_zeroize_behavior() {
        // Direct zeroize_slice / zeroize_u128 verification.
        let mut secret_buf = [0xAAu8; 64];
        zeroize_slice(&mut secret_buf);
        assert!(secret_buf.iter().all(|&b| b == 0));

        let mut secret_num = 0xDEAD_BEEF_CAFE_BABE_1234_5678_9ABC_DEF0u128;
        zeroize_u128(&mut secret_num);
        assert_eq!(secret_num, 0);

        // Verify PadPage::zeroize (the exact logic executed by Drop::drop) wipes all secrets.
        let mut page = PadPage::from_raw(9, vec![0xCCu8; 64], 42, 99);
        assert!(page.enc_key().iter().all(|&b| b == 0xCC));
        assert_eq!(page.mac_r(), 42);
        assert_eq!(page.mac_s(), 99);

        page.zeroize();
        assert!(page.enc_key().iter().all(|&b| b == 0));
        assert_eq!(page.mac_r(), 0);
        assert_eq!(page.mac_s(), 0);

        // Verify Drop::drop actually runs when PadPage goes out of scope and when MemPadBook burns it.
        let before = TEST_DROP_COUNT.load(Ordering::SeqCst);
        drop(page);
        assert!(TEST_DROP_COUNT.load(Ordering::SeqCst) >= before + 1);

        let (mut a, mut b) = MemPadBook::generate_pair(3, FRAME_BYTES);
        assert_eq!(a.remaining(), 3);
        assert_eq!(a.next_page_id(), 3);
        let before_burn = TEST_DROP_COUNT.load(Ordering::SeqCst);
        a.burn(0).unwrap();
        assert!(TEST_DROP_COUNT.load(Ordering::SeqCst) >= before_burn + 1);
        assert!(a.is_burned(0));
        assert!(a.peek_unused(0).is_none());
        assert!(matches!(a.burn(0), Err(OtpError::PageAlreadyBurned(0))));
        assert!(matches!(
            a.append_pages(vec![PadPage::generate(0, FRAME_BYTES)]),
            Err(OtpError::DuplicatePageId(0))
        ));

        // Peer book still has matching page 1.
        let p_a1 = a.pop_next().unwrap();
        let p_b1 = b.pop_page(1).unwrap();
        assert_eq!(p_a1.page_id, 1);
        assert_eq!(p_a1.enc_key(), p_b1.enc_key());
        assert_eq!(p_a1.mac_r(), p_b1.mac_r());
        assert_eq!(p_a1.mac_s(), p_b1.mac_s());

        // Redacted Debug never leaks key material.
        let dbg_str = format!("{p_a1:?}");
        assert!(dbg_str.contains("[REDACTED]"));
    }

    #[test]
    fn test_wal_pad_book_crash_reload_and_disk_zeroize() {
        let path = unique_temp_path("reload");
        cleanup_wal_files(&path);

        let initial_pages = vec![
            PadPage::from_raw(0, vec![0xA5; FRAME_BYTES], 0x1111_2222, 0x3333_4444),
            PadPage::from_raw(1, vec![0x5A; FRAME_BYTES], 0x5555_6666, 0x7777_8888),
            PadPage::from_raw(2, vec![0x3C; FRAME_BYTES], 0x9999_AAAA, 0xBBBB_CCCC),
        ];

        {
            let mut book = WalPadBook::create(&path, FRAME_BYTES, initial_pages).unwrap();
            assert_eq!(book.remaining(), 3);
            assert_eq!(book.next_page_id(), 3);

            // Pop page 0 -> WAL fsync + disk zero-overwrite + fsync.
            let p0 = book.pop_next().unwrap();
            assert_eq!(p0.page_id, 0);
            assert!(p0.enc_key().iter().all(|&b| b == 0xA5));
            assert_eq!(book.remaining(), 2);
        }

        // Inspect raw bytes on disk: slot 0 must have state=0x00 and all key/MAC bytes zeroed!
        let disk_bytes = fs::read(&path).unwrap();
        let rec_size = PAGE_META_BYTES + FRAME_BYTES;
        let slot0 = &disk_bytes[PAD_HEADER_LEN as usize..PAD_HEADER_LEN as usize + rec_size];
        assert_eq!(u64::from_be_bytes(slot0[0..8].try_into().unwrap()), 0);
        assert_eq!(slot0[8], PAGE_STATE_BURNED);
        assert!(
            slot0[9..].iter().all(|&b| b == 0),
            "burned page 0 key/MAC bytes on disk were NOT zeroed!"
        );

        // Slot 1 must still be intact, active, and ENCRYPTED on disk (no plaintext 0x5A leakage, MED-10).
        let slot1 = &disk_bytes
            [PAD_HEADER_LEN as usize + rec_size..PAD_HEADER_LEN as usize + 2 * rec_size];
        assert_eq!(u64::from_be_bytes(slot1[0..8].try_into().unwrap()), 1);
        assert_eq!(slot1[8], PAGE_STATE_ACTIVE);
        assert!(
            !slot1[41..41 + FRAME_BYTES].iter().all(|&b| b == 0x5A),
            "MED-10: active pad slot must be encrypted at rest, not plaintext!"
        );

        // Simulate a sudden crash AFTER authenticated WAL fsync for page 1, BEFORE disk slot 1 was wiped!
        {
            let mut book_salt = [0u8; 32];
            book_salt.copy_from_slice(&disk_bytes[24..56]);
            let (_enc_k, mac_k) = derive_wal_book_keys(&book_salt, None);
            let wal_path = WalPadBook::wal_path_for(&path);
            let wal_bytes = fs::read(&wal_path).unwrap();
            let prev_tip: [u8; 32] = wal_bytes[wal_bytes.len() - 32..].try_into().unwrap();
            let rec_mac = pad_wal_chain_mac(&mac_k, &prev_tip, WAL_OP_BURN, 1, 1, !1u64);
            let mut wal = OpenOptions::new().append(true).open(&wal_path).unwrap();
            let mut wal_rec = [0u8; WAL_RECORD_LEN];
            wal_rec[0] = WAL_OP_BURN;
            wal_rec[1..9].copy_from_slice(&1u64.to_be_bytes());
            wal_rec[9..17].copy_from_slice(&1u64.to_be_bytes());
            wal_rec[17..25].copy_from_slice(&(!1u64).to_be_bytes());
            wal_rec[25..57].copy_from_slice(&rec_mac);
            wal.write_all(&wal_rec).unwrap();
            wal.sync_all().unwrap();
        }

        // Reload from disk: page 0 AND page 1 must both be burned/rejected, and slot 1 wiped!
        {
            let mut reloaded = WalPadBook::open(&path).unwrap();
            assert_eq!(reloaded.remaining(), 1);
            assert_eq!(reloaded.next_page_id(), 3);
            assert!(reloaded.is_burned(0));
            assert!(reloaded.is_burned(1));
            assert!(reloaded.peek_unused(0).is_none());
            assert!(reloaded.peek_unused(1).is_none());
            assert!(matches!(
                reloaded.pop_page(0),
                Err(OtpError::PageAlreadyBurned(0))
            ));
            assert!(matches!(
                reloaded.pop_page(1),
                Err(OtpError::PageAlreadyBurned(1))
            ));

            // Next pop MUST skip burned pages 0 and 1 and yield page 2.
            let p2 = reloaded.pop_next().unwrap();
            assert_eq!(p2.page_id, 2);
            assert!(p2.enc_key().iter().all(|&b| b == 0x3C));
            assert!(matches!(reloaded.pop_next(), Err(OtpError::PadExhausted)));

            // Refill starting at next_page_id() works and persists cleanly.
            let refill_id = reloaded.next_page_id();
            reloaded
                .append_pages(vec![PadPage::generate(refill_id, FRAME_BYTES)])
                .unwrap();
            assert_eq!(reloaded.remaining(), 1);
            assert_eq!(reloaded.next_page_id(), 4);
        }

        // Verify recovery actually overwrote slot 1 on disk with zeros too!
        let disk_after = fs::read(&path).unwrap();
        let slot1_after = &disk_after
            [PAD_HEADER_LEN as usize + rec_size..PAD_HEADER_LEN as usize + 2 * rec_size];
        assert_eq!(slot1_after[8], PAGE_STATE_BURNED);
        assert!(
            slot1_after[9..].iter().all(|&b| b == 0),
            "WAL-recovered page 1 key/MAC bytes on disk were NOT zeroed!"
        );

        cleanup_wal_files(&path);
    }

    #[test]
    fn test_throughput_10k_otp_and_mac() {
        let page = PadPage::generate(0, FRAME_BYTES);
        let payload = b"VRNM-TX|from=alice|to=bob|amount=42000|nonce=99887766";
        let start = Instant::now();

        for i in 0u32..10_000 {
            let mut frame = pack_frame(payload).unwrap();
            frame[2] ^= (i & 0xFF) as u8;
            otp_xor_in_place(&mut frame, page.enc_key()).unwrap();
            let tag = carter_wegman_mac(&frame, page.mac_r(), page.mac_s());
            assert!(verify_mac(&frame, page.mac_r(), page.mac_s(), &tag));
            otp_xor_in_place(&mut frame, page.enc_key()).unwrap();
            frame[2] ^= (i & 0xFF) as u8;
            let unpacked = unpack_frame(&frame).unwrap();
            assert_eq!(unpacked.as_slice(), payload);
        }

        let elapsed = start.elapsed();
        assert!(
            elapsed.as_secs() < 5,
            "10,000 OTP+MAC ops unexpectedly slow: {elapsed:?}"
        );
    }

    #[test]
    fn test_wal_missing_empty_and_mid_corruption_rejected() {
        let path = unique_temp_path("corrupt_wal");
        cleanup_wal_files(&path);

        let initial_pages = vec![
            PadPage::generate(0, FRAME_BYTES),
            PadPage::generate(1, FRAME_BYTES),
        ];
        {
            let mut book = WalPadBook::create(&path, FRAME_BYTES, initial_pages).unwrap();
            let _ = book.pop_page(0).unwrap();
        }
        let wal_path = WalPadBook::wal_path_for(&path);

        // 1. Missing WAL for non-empty pad book MUST fail with CorruptStorage.
        fs::remove_file(&wal_path).unwrap();
        assert!(matches!(
            WalPadBook::open(&path),
            Err(OtpError::CorruptStorage(_))
        ));

        // 2. Empty WAL (0 bytes) for non-empty pad book MUST fail with CorruptStorage.
        File::create(&wal_path).unwrap();
        assert!(matches!(
            WalPadBook::open(&path),
            Err(OtpError::CorruptStorage(_))
        ));

        // 3. Mid-WAL corruption (corrupt record 0 followed by valid record 1) MUST fail!
        {
            let mut f = open_secret_file(&wal_path, false).unwrap();
            f.set_len(0).unwrap();
            f.seek(SeekFrom::Start(0)).unwrap();
            f.write_all(WAL_MAGIC).unwrap();
            // Record 0: corrupt op byte
            f.write_all(&[0xFF; WAL_RECORD_LEN]).unwrap();
            // Record 1: valid burn for page 1
            let mut rec1 = [0u8; WAL_RECORD_LEN];
            rec1[0] = WAL_OP_BURN;
            rec1[1..9].copy_from_slice(&1u64.to_be_bytes());
            rec1[9..17].copy_from_slice(&(!1u64).to_be_bytes());
            f.write_all(&rec1).unwrap();
            f.sync_all().unwrap();
        }
        assert!(matches!(
            WalPadBook::open(&path),
            Err(OtpError::CorruptStorage(_))
        ));

        cleanup_wal_files(&path);
    }

    #[test]
    fn test_wal_pad_book_edge_corruptions_and_trailing_wipe() {
        let path = unique_temp_path("edge_corrupt");
        cleanup_wal_files(&path);

        // 1. Active slot followed by Burned slot with duplicate page_id MUST be rejected.
        {
            let book = WalPadBook::create(
                &path,
                FRAME_BYTES,
                vec![PadPage::generate(7, FRAME_BYTES)],
            )
            .unwrap();
            drop(book);
        }
        let rec_size = PAGE_META_BYTES + FRAME_BYTES;
        {
            // Append a second slot with the SAME page_id = 7 in BURNED state.
            let mut f = OpenOptions::new().append(true).open(&path).unwrap();
            let mut dup_burned = vec![0u8; rec_size];
            dup_burned[0..8].copy_from_slice(&7u64.to_be_bytes());
            dup_burned[8] = PAGE_STATE_BURNED;
            f.write_all(&dup_burned).unwrap();
            f.sync_all().unwrap();
        }
        assert!(matches!(
            WalPadBook::open(&path),
            Err(OtpError::CorruptStorage(_))
        ));
        cleanup_wal_files(&path);

        // 2. Non-canonical MAC scalar (>= PRIME_P) on disk MUST be rejected as CorruptStorage.
        {
            let book = WalPadBook::create(
                &path,
                FRAME_BYTES,
                vec![PadPage::generate(0, FRAME_BYTES)],
            )
            .unwrap();
            drop(book);
        }
        {
            let mut f = OpenOptions::new().read(true).write(true).open(&path).unwrap();
            // Flip MSB of mac_r (offset PAD_HEADER_LEN + 9) so mac_r >= PRIME_P.
            f.seek(SeekFrom::Start(PAD_HEADER_LEN + 9)).unwrap();
            f.write_all(&[0xFF]).unwrap();
            f.sync_all().unwrap();
        }
        assert!(matches!(
            WalPadBook::open(&path),
            Err(OtpError::CorruptStorage(_))
        ));
        cleanup_wal_files(&path);

        // 3. Corrupt full WAL record followed by trailing partial bytes MUST be rejected.
        {
            let book = WalPadBook::create(
                &path,
                FRAME_BYTES,
                vec![PadPage::generate(0, FRAME_BYTES)],
            )
            .unwrap();
            drop(book);
        }
        {
            let wal_path = WalPadBook::wal_path_for(&path);
            let mut f = open_secret_file(&wal_path, false).unwrap();
            f.set_len(0).unwrap();
            f.seek(SeekFrom::Start(0)).unwrap();
            f.write_all(WAL_MAGIC).unwrap();
            f.write_all(&[0xFF; WAL_RECORD_LEN]).unwrap(); // corrupt full record
            f.write_all(&[0x01, 0x02, 0x03]).unwrap(); // trailing bytes after corrupt record
            f.sync_all().unwrap();
        }
        assert!(matches!(
            WalPadBook::open(&path),
            Err(OtpError::CorruptStorage(_))
        ));
        cleanup_wal_files(&path);

        // 4. Incomplete trailing data record is truncated cleanly and valid pages remain usable.
        {
            let book = WalPadBook::create(
                &path,
                FRAME_BYTES,
                vec![PadPage::generate(0, FRAME_BYTES)],
            )
            .unwrap();
            drop(book);
        }
        {
            let mut f = OpenOptions::new().append(true).open(&path).unwrap();
            f.write_all(&[0xAB; 19]).unwrap();
            f.sync_all().unwrap();
        }
        {
            let reopened = WalPadBook::open(&path).unwrap();
            assert_eq!(reopened.remaining(), 1);
            assert_eq!(
                fs::metadata(&path).unwrap().len(),
                PAD_HEADER_LEN + rec_size as u64
            );
        }

        cleanup_wal_files(&path);
    }

    #[test]
    fn test_pad_page_from_raw_checked_rejects_degenerate_mac_r_zero() {
        assert!(matches!(
            PadPage::from_raw_checked(0, vec![0xAA; 32], 0, 123),
            Err(OtpError::DegenerateMacKey)
        ));
        assert!(matches!(
            PadPage::from_raw_checked(1, vec![0xAA; 32], PRIME_P, 123),
            Err(OtpError::DegenerateMacKey)
        ));
        let ok = PadPage::from_raw_checked(2, vec![0xAA; 32], 1, 0).expect("valid mac_r=1");
        assert_eq!(ok.mac_r(), 1);
        assert_eq!(ok.mac_s(), 0);

        for i in 0..32u64 {
            let p = PadPage::generate(i, 32);
            assert_ne!(p.mac_r(), 0, "PadPage::generate must never emit mac_r == 0");
        }

        // H-02 / M-16 regression: degenerate mac_r == 0 must be rejected everywhere.
        let bad_page = PadPage::from_raw(9, vec![0xAA; FRAME_BYTES], 0, 123);
        assert!(matches!(seal_frame(&bad_page, b"hi"), Err(OtpError::DegenerateMacKey)));
        assert!(matches!(
            carter_wegman_mac_checked(b"hello", 0, 123),
            Err(OtpError::DegenerateMacKey)
        ));
        assert!(matches!(
            carter_wegman_mac_checked(b"hello", PRIME_P, 123),
            Err(OtpError::DegenerateMacKey)
        ));
        let fake_tag = 123u128.to_be_bytes();
        assert!(!verify_mac(b"hello", 0, 123, &fake_tag));
        assert!(!verify_mac(b"hello", PRIME_P, 123, &fake_tag));
        let mut mem = MemPadBook::new(FRAME_BYTES);
        assert!(matches!(
            mem.append_pages(vec![bad_page]),
            Err(OtpError::DegenerateMacKey)
        ));

        // H-09 regression: concurrent WalPadBook::open on the same file fails closed with WouldBlock.
        let lock_path = unique_temp_path("flock_test");
        cleanup_wal_files(&lock_path);
        {
            let _book1 = WalPadBook::create(
                &lock_path,
                FRAME_BYTES,
                vec![PadPage::generate(0, FRAME_BYTES)],
            )
            .unwrap();
            let second = WalPadBook::open(&lock_path);
            assert!(
                matches!(second, Err(OtpError::Io(ref e)) if e.kind() == io::ErrorKind::WouldBlock),
                "H-09 regression: concurrent WalPadBook::open must be blocked by exclusive flock"
            );
            // H-02 / M-15 regression: concurrent WalPadBook::create uses atomic create_new(true)
            // and fails closed with AlreadyExists without ever opening/truncating the locked file!
            let create_race = WalPadBook::create(
                &lock_path,
                FRAME_BYTES,
                vec![PadPage::generate(99, FRAME_BYTES)],
            );
            assert!(
                matches!(create_race, Err(OtpError::Io(ref e)) if e.kind() == io::ErrorKind::AlreadyExists),
                "H-02/M-15 regression: concurrent WalPadBook::create must fail with AlreadyExists"
            );
            assert!(
                fs::metadata(&lock_path).unwrap().len() >= PAD_HEADER_LEN,
                "H-02 regression: locked pad file must NOT be truncated"
            );
        }
        // After dropping _book1, reopening succeeds and intact page 0 is still present.
        let reopened = WalPadBook::open(&lock_path).unwrap();
        assert_eq!(reopened.remaining(), 1);
        drop(reopened);
        // M-06 regression: creating over an existing non-empty unlocked pad file fails closed.
        let overwrite = WalPadBook::create(
            &lock_path,
            FRAME_BYTES,
            vec![PadPage::generate(0, FRAME_BYTES)],
        );
        assert!(
            matches!(overwrite, Err(OtpError::Io(ref e)) if e.kind() == io::ErrorKind::AlreadyExists),
            "M-06 regression: WalPadBook::create must refuse overwriting an existing pad book"
        );
        cleanup_wal_files(&lock_path);
    }

    #[test]
    fn test_m01_torn_wipe_on_wal_burned_pad_slot_recovers_cleanly_and_h01_kernel_parity() {
        // H-01 regression: otp::carter_wegman_mac matches vernam_primitives::cw_mac::OneTimeCwKey bit-for-bit.
        let r = 0x1122_3344_5566_7788_99AA_BBCC_DDEE_0011u128 & PRIME_P;
        let s = 0x0F0E_0D0C_0B0A_0908_0706_0504_0302_0100u128 & PRIME_P;
        let msg = b"vernam-kernel-cw-mac-runtime-parity-check";
        let otp_tag = carter_wegman_mac(msg, r, s);
        let kernel_tag = OneTimeCwKey::new(r, s).unwrap().mac_wire_bytes(msg).unwrap();
        assert_eq!(otp_tag, kernel_tag);
        assert!(verify_mac(msg, r, s, &kernel_tag));
        assert!(OneTimeCwKey::new(r, s).unwrap().verify_wire_bytes(msg, &otp_tag).is_ok());

        // M-01 regression: torn write during wipe_disk_slot (mac_r zeroed while state still ACTIVE)
        // for a WAL-committed burn MUST recover cleanly on WalPadBook::open without bricking.
        let path = unique_temp_path("m01_torn_wipe");
        cleanup_wal_files(&path);
        {
            let book = WalPadBook::create(
                &path,
                FRAME_BYTES,
                vec![
                    PadPage::generate(0, FRAME_BYTES),
                    PadPage::generate(1, FRAME_BYTES),
                ],
            )
            .unwrap();
            drop(book);
        }
        {
            // Commit authenticated WAL_OP_BURN for page 0, then simulate torn page flush: mac_r zeroed while state == ACTIVE.
            let disk_bytes = fs::read(&path).unwrap();
            let mut book_salt = [0u8; 32];
            book_salt.copy_from_slice(&disk_bytes[24..56]);
            let (_enc_k, mac_k) = derive_wal_book_keys(&book_salt, None);
            let tip0 = pad_wal_genesis_tip(&mac_k, &book_salt);
            let rec_mac = pad_wal_chain_mac(&mac_k, &tip0, WAL_OP_BURN, 0, 0, !0u64);
            let wal_path = WalPadBook::wal_path_for(&path);
            let mut wf = OpenOptions::new().append(true).open(&wal_path).unwrap();
            let mut wrec = [0u8; WAL_RECORD_LEN];
            wrec[0] = WAL_OP_BURN;
            wrec[1..9].copy_from_slice(&0u64.to_be_bytes());
            wrec[9..17].copy_from_slice(&0u64.to_be_bytes());
            wrec[17..25].copy_from_slice(&(!0u64).to_be_bytes());
            wrec[25..57].copy_from_slice(&rec_mac);
            wf.write_all(&wrec).unwrap();
            wf.sync_all().unwrap();

            let mut df = OpenOptions::new().read(true).write(true).open(&path).unwrap();
            // Slot 0 mac_r sits at PAD_HEADER_LEN + 9..PAD_HEADER_LEN + 25 (leaving state == 0x01).
            df.seek(SeekFrom::Start(PAD_HEADER_LEN + 9)).unwrap();
            df.write_all(&[0u8; 16]).unwrap();
            df.sync_all().unwrap();
        }
        let recovered = WalPadBook::open(&path)
            .expect("M-01 regression: WAL-burned torn slot wipe must recover cleanly");
        assert!(recovered.is_burned(0));
        assert!(!recovered.is_burned(1));
        assert_eq!(recovered.remaining(), 1);
        drop(recovered);
        cleanup_wal_files(&path);

        // M-25 regression: carter_wegman_mac MUST fail closed (panic) on degenerate r == 0
        // rather than silently returning an all-zero tag!
        assert!(
            std::panic::catch_unwind(|| carter_wegman_mac(b"must-panic", 0, 42)).is_err(),
            "M-25: carter_wegman_mac must fail closed on degenerate reduce(r) == 0"
        );
        assert!(
            std::panic::catch_unwind(|| carter_wegman_mac(b"must-panic-p", PRIME_P, 42)).is_err(),
            "M-25: carter_wegman_mac must fail closed on r == PRIME_P (reduces to 0)"
        );
        let enc_path = unique_temp_path("med10_kek");
        cleanup_wal_files(&enc_path);
        let kek = [0x77u8; 32];
        let wrong_kek = [0x88u8; 32];
        {
            let mut enc_book = WalPadBook::create_encrypted(
                &enc_path,
                FRAME_BYTES,
                vec![
                    PadPage::generate(0, FRAME_BYTES),
                    PadPage::generate(1, FRAME_BYTES),
                ],
                &kek,
            )
            .unwrap();
            let _ = enc_book.pop_next().unwrap();
        }
        assert!(WalPadBook::open_encrypted(&enc_path, &wrong_kek).is_err());
        assert!(WalPadBook::open(&enc_path).is_err());
        // Truncate WAL back to header only while HWM says 1 burn -> MUST fail closed!
        {
            let wal_p = WalPadBook::wal_path_for(&enc_path);
            let orig_wal = fs::read(&wal_p).unwrap();
            fs::write(&wal_p, &orig_wal[..WAL_HEADER_LEN as usize]).unwrap();
            assert!(WalPadBook::open_encrypted(&enc_path, &kek).is_err());
            fs::write(&wal_p, &orig_wal).unwrap();
        }
        // Delete HWM anchor -> open_encrypted MUST fail closed!
        let hwm_p = WalPadBook::hwm_path_for(&enc_path);
        let orig_hwm = fs::read(&hwm_p).unwrap();
        fs::remove_file(&hwm_p).unwrap();
        assert!(WalPadBook::open_encrypted(&enc_path, &kek).is_err());
        fs::write(&hwm_p, &orig_hwm).unwrap();
        let ok_book = WalPadBook::open_encrypted(&enc_path, &kek).unwrap();
        assert!(ok_book.is_burned(0));
        assert_eq!(ok_book.remaining(), 1);
        drop(ok_book);
        cleanup_wal_files(&enc_path);

        // HIGH-05 regression: open_strict MUST fail closed when .hwm is deleted even on dev books,
        // and create_with_kek / open_with_kek reject wrong KEK and missing .hwm!
        let strict_path = unique_temp_path("high05_strict");
        cleanup_wal_files(&strict_path);
        {
            let _b = WalPadBook::create(
                &strict_path,
                FRAME_BYTES,
                vec![PadPage::generate(0, FRAME_BYTES)],
            )
            .unwrap();
        }
        let strict_hwm = WalPadBook::hwm_path_for(&strict_path);
        let saved_hwm = fs::read(&strict_hwm).unwrap();
        fs::remove_file(&strict_hwm).unwrap();
        assert!(
            WalPadBook::open_strict(&strict_path).is_err(),
            "HIGH-05: open_strict must fail closed when .hwm is deleted"
        );
        fs::write(&strict_hwm, &saved_hwm).unwrap();
        let ok_strict = WalPadBook::open_strict(&strict_path).unwrap();
        assert_eq!(ok_strict.remaining(), 1);
        drop(ok_strict);
        cleanup_wal_files(&strict_path);
    }

    #[test]
    fn test_r11_m18_l11_otp_hwm_symlink_and_ram_retire_regressions() {
        // M-18: Symlink at `.hwm` path MUST fail closed via O_NOFOLLOW!
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let path = unique_temp_path("r11_m18_hwm_symlink");
            cleanup_wal_files(&path);
            {
                let _b = WalPadBook::create(
                    &path,
                    FRAME_BYTES,
                    vec![PadPage::generate(0, FRAME_BYTES)],
                )
                .unwrap();
            }
            let hwm_p = WalPadBook::hwm_path_for(&path);
            let target = unique_temp_path("r11_m18_target");
            fs::copy(&hwm_p, &target).unwrap();
            fs::remove_file(&hwm_p).unwrap();
            symlink(&target, &hwm_p).unwrap();
            assert!(
                WalPadBook::open_strict(&path).is_err(),
                "M-18: symlink at .hwm must be rejected by O_NOFOLLOW"
            );
            let _ = fs::remove_file(&target);
            cleanup_wal_files(&path);
        }

        // L-11: If persist_pad_hwm fails after WAL fsync, page_id MUST remain burned in RAM!
        let path_l11 = unique_temp_path("r11_l11_hwm_fail");
        cleanup_wal_files(&path_l11);
        let mut book = WalPadBook::create(
            &path_l11,
            FRAME_BYTES,
            vec![PadPage::generate(0, FRAME_BYTES), PadPage::generate(1, FRAME_BYTES)],
        )
        .unwrap();
        // Replace `.hwm` with a non-empty directory so `fs::rename(tmp, hwm_path)` fails!
        let hwm_p = WalPadBook::hwm_path_for(&path_l11);
        fs::remove_file(&hwm_p).unwrap();
        fs::create_dir_all(hwm_p.join("blocker")).unwrap();
        assert!(book.pop_page(0).is_err(), "L-11: HWM rename failure must return Err");
        assert!(book.is_burned(0), "L-11: WAL-burned page 0 must be marked burned in RAM");
        assert!(!book.has_unused(0), "L-11: WAL-burned page 0 must be removed from unused RAM map");
        assert!(
            matches!(book.pop_page(0), Err(OtpError::PageAlreadyBurned(0))),
            "L-11: retrying pop_page(0) on live handle must fail as PageAlreadyBurned"
        );
        drop(book);
        let _ = fs::remove_dir_all(&hwm_p);
        cleanup_wal_files(&path_l11);
    }

    #[test]
    fn test_r12_m11_otp_wal_fork_and_jump_regressions() {
        let kek = [0x61u8; 32];
        let base_path = unique_temp_path("r12_m11_base");
        let fork_path = unique_temp_path("r12_m11_fork");
        cleanup_wal_files(&base_path);
        cleanup_wal_files(&fork_path);

        // Create book with 4 pages and clone its initial state to simulate a VM/backup fork.
        {
            let _b = WalPadBook::create_encrypted(
                &base_path,
                FRAME_BYTES,
                vec![
                    PadPage::generate(0, FRAME_BYTES),
                    PadPage::generate(1, FRAME_BYTES),
                    PadPage::generate(2, FRAME_BYTES),
                    PadPage::generate(3, FRAME_BYTES),
                ],
                &kek,
            )
            .unwrap();
        }
        fs::copy(&base_path, &fork_path).unwrap();
        fs::copy(
            WalPadBook::wal_path_for(&base_path),
            WalPadBook::wal_path_for(&fork_path),
        )
        .unwrap();
        fs::copy(
            WalPadBook::hwm_path_for(&base_path),
            WalPadBook::hwm_path_for(&fork_path),
        )
        .unwrap();

        // History A (original): burn page 0 (hwm_burns = 1, hwm_tip = tip_A1).
        {
            let mut b_a = WalPadBook::open_encrypted(&base_path, &kek).unwrap();
            let _ = b_a.pop_page(0).unwrap();
        }
        let hwm_a1 = fs::read(WalPadBook::hwm_path_for(&base_path)).unwrap();

        // History B (forked backup): burn page 1, then page 2 (wal_seq = 2 > hwm_burns = 1,
        // AND record #0 burned page 1 instead of page 0 -> chain tip diverges at seq=1!).
        {
            let mut b_b = WalPadBook::open_encrypted(&fork_path, &kek).unwrap();
            let _ = b_b.pop_page(1).unwrap();
            let _ = b_b.pop_page(2).unwrap();
        }

        // Pair forked History B's data+.wal (wal_seq=2) with History A's .hwm (hwm_burns=1)!
        // Before M-11 fix, `wal_seq > hwm_burns` skipped tip verification and silently overwrote `.hwm`!
        let fork_hwm_path = WalPadBook::hwm_path_for(&fork_path);
        let saved_fork_hwm = fs::read(&fork_hwm_path).unwrap();
        fs::write(&fork_hwm_path, &hwm_a1).unwrap();
        assert!(
            WalPadBook::open_encrypted(&fork_path, &kek).is_err(),
            "M-11: forked WAL with wal_seq == hwm_burns + 1 diverging from hwm_tip must fail closed"
        );

        // Also test wal_seq > hwm_burns + 1 (2 burns ahead of HWM even on the SAME chain -> fail closed).
        let hwm_0_path = unique_temp_path("r12_m11_jump");
        cleanup_wal_files(&hwm_0_path);
        {
            let _b = WalPadBook::create_encrypted(
                &hwm_0_path,
                FRAME_BYTES,
                vec![
                    PadPage::generate(0, FRAME_BYTES),
                    PadPage::generate(1, FRAME_BYTES),
                    PadPage::generate(2, FRAME_BYTES),
                ],
                &kek,
            )
            .unwrap();
        }
        let hwm_zero = fs::read(WalPadBook::hwm_path_for(&hwm_0_path)).unwrap();
        {
            let mut b = WalPadBook::open_encrypted(&hwm_0_path, &kek).unwrap();
            let _ = b.pop_page(0).unwrap();
            let _ = b.pop_page(1).unwrap();
        }
        // Roll back `.hwm` by 2 burns (hwm_burns = 0 while wal_seq = 2).
        fs::write(WalPadBook::hwm_path_for(&hwm_0_path), &hwm_zero).unwrap();
        assert!(
            WalPadBook::open_encrypted(&hwm_0_path, &kek).is_err(),
            "M-11: wal_seq > hwm_burns + 1 must fail closed"
        );

        // Restore valid HWM on fork_path to verify normal reopen still succeeds.
        fs::write(&fork_hwm_path, &saved_fork_hwm).unwrap();
        let ok = WalPadBook::open_encrypted(&fork_path, &kek).unwrap();
        assert!(ok.is_burned(1) && ok.is_burned(2) && !ok.is_burned(0));
        drop(ok);

        cleanup_wal_files(&base_path);
        cleanup_wal_files(&fork_path);
        cleanup_wal_files(&hwm_0_path);
    }

    #[test]
    fn test_r14_l22_consecutive_hwm_failures_never_lock_out_reopen() {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let dir = std::env::temp_dir().join(format!(
                "vernam_r14_l22_{}_{:016x}",
                std::process::id(),
                crate::field::random_field_elem() as u64
            ));
            fs::create_dir_all(&dir).unwrap();
            let path = dir.join("pads.bin");
            let kek = [0xA5u8; 32];
            let mut book = WalPadBook::create_encrypted(
                &path,
                FRAME_BYTES,
                vec![
                    PadPage::generate(0, FRAME_BYTES),
                    PadPage::generate(1, FRAME_BYTES),
                    PadPage::generate(2, FRAME_BYTES),
                ],
                &kek,
            )
            .unwrap();

            // Make dir read-only so WAL append succeeds on open fd, while atomic HWM rename fails!
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o500)).unwrap();
            assert!(book.pop_page(0).is_err(), "first pop_page must fail on HWM persist");
            assert!(book.hwm_sync_pending, "L-22: hwm_sync_pending must be latched");
            // Second attempt while HWM still cannot persist MUST fail BEFORE advancing wal_seq!
            assert!(book.pop_page(1).is_err(), "second pop_page must fail before advancing WAL");
            assert_eq!(
                book.wal_seq, 1,
                "L-22: wal_seq must stay at hwm_burns + 1 (never advance to +2)"
            );
            assert!(
                !book.is_burned(1),
                "L-22: page 1 must not be burned while prior HWM sync is still pending"
            );

            // Restore dir permissions -> reopen MUST succeed cleanly (no permanent lockout)!
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
            drop(book);
            let reopened = WalPadBook::open_encrypted(&path, &kek)
                .expect("L-22: book must reopen cleanly without permanent lockout");
            assert!(reopened.is_burned(0));
            assert!(!reopened.is_burned(1));
            assert_eq!(reopened.remaining(), 2);
            drop(reopened);
            let _ = fs::remove_dir_all(&dir);
        }
    }
}
