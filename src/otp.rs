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
pub use vernam_primitives::cw_mac::{CwMacError, OneTimeCwKey};

/// Fixed frame size in bytes (hides plaintext length up to `MAX_PAYLOAD_BYTES`).
pub const FRAME_BYTES: usize = 256;

/// Maximum payload length that fits inside a `FRAME_BYTES` frame (2-byte BE length prefix).
pub const MAX_PAYLOAD_BYTES: usize = FRAME_BYTES - 2;

/// Carter-Wegman MAC tag length in bytes (128-bit big-endian encoding of an F_(2^127 - 1) element).
pub const MAC_TAG_BYTES: usize = 16;

// Binary storage constants for `WalPadBook`.
const PAD_MAGIC: &[u8; 8] = b"VRNMPAD1";
const PAD_VERSION: u32 = 1;
const PAD_HEADER_LEN: u64 = 24; // 8 magic + 4 version + 4 enc_key_bytes + 8 reserved
const PAGE_STATE_BURNED: u8 = 0x00;
const PAGE_STATE_ACTIVE: u8 = 0x01;
const PAGE_META_BYTES: usize = 8 + 1 + 16 + 16; // page_id + state + mac_r + mac_s
const MAX_SANE_ENC_KEY_BYTES: usize = 64 * 1024 * 1024;

const WAL_MAGIC: &[u8; 8] = b"VRNMWAL1";
const WAL_HEADER_LEN: u64 = 8;
const WAL_OP_BURN: u8 = 0xB1;
const WAL_RECORD_LEN: usize = 1 + 8 + 8; // op + page_id + !page_id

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
/// Fails closed (panics) on degenerate `reduce(r) == 0`; prefer
/// [`carter_wegman_mac_checked`] for fallible callers.
#[inline]
pub fn carter_wegman_mac(data: &[u8], r: u128, s: u128) -> [u8; MAC_TAG_BYTES] {
    carter_wegman_mac_checked(data, r, s)
        .expect("carter_wegman_mac: degenerate mac_r === 0 (mod PRIME_P) rejected")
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

/// Encrypt-then-MAC helper for a single `FRAME_BYTES` frame using a `PadPage`.
///
/// The MAC authenticates `page.page_id.to_be_bytes() || ciphertext` so neither the ciphertext
/// nor the associated page ID can be altered without detection. Rejects `mac_r == 0` (H-02).
/// Prefer [`seal_frame_consuming`] to statically enforce single-use consumption by value (L-03).
pub fn seal_frame(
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
    let tag = carter_wegman_mac(&mac_input, page.mac_r(), page.mac_s());
    Ok((frame, tag))
}

/// Move-only single-use `seal_frame` consuming and zeroizing `page` on exit (L-03).
pub fn seal_frame_consuming(
    page: PadPage,
    payload: &[u8],
) -> Result<([u8; FRAME_BYTES], [u8; MAC_TAG_BYTES]), OtpError> {
    seal_frame(&page, payload)
}

/// Verify-then-decrypt helper matching `seal_frame`.
///
/// Verifies the Carter-Wegman MAC in constant time BEFORE decrypting, rejects `mac_r == 0`
/// (H-02), and zeroizes temporary plaintext frame bytes before returning.
pub fn open_frame(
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

/// Move-only single-use `open_frame` consuming and zeroizing `page` on exit (L-03).
pub fn open_frame_consuming(
    page: PadPage,
    ciphertext: &[u8],
    tag: &[u8; MAC_TAG_BYTES],
) -> Result<Vec<u8>, OtpError> {
    open_frame(&page, ciphertext, tag)
}

/// Common interface implemented by both `MemPadBook` and `WalPadBook`.
pub trait PadBook {
    fn enc_key_bytes(&self) -> usize;
    fn remaining(&self) -> usize;
    fn next_page_id(&self) -> u64;
    fn is_burned(&self, page_id: u64) -> bool;
    fn peek_unused(&self, page_id: u64) -> Option<&PadPage>;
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

    /// Borrow an unused page by `page_id` without burning it (e.g., to verify a MAC before burning).
    #[inline]
    pub fn peek_unused(&self, page_id: u64) -> Option<&PadPage> {
        self.pages.get(&page_id)
    }

    /// Borrow the lowest-ID unused page without burning it.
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
    fn peek_unused(&self, page_id: u64) -> Option<&PadPage> {
        self.peek_unused(page_id)
    }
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

/// Crash-safe, disk-backed one-time pad book with an append-only Write-Ahead Log (`*.wal`).
///
/// # Durability & Zero Two-Time-Pad Guarantee
/// Before ANY popped page is returned to the caller (or any burn completes):
/// 1. A `BURN(page_id)` record is appended to `<path>.wal` and `File::sync_all()` (`fsync`) is called.
/// 2. The page's `state`, `mac_r`, `mac_s`, and `enc_key` bytes in `<path>` are overwritten in place
///    with zeros and `File::sync_all()` (`fsync`) is called.
/// 3. Only then is the page removed from RAM and returned/dropped.
///
/// On recovery (`WalPadBook::open`), the WAL is replayed first; any page marked burned in the WAL
/// whose disk slot was not yet wiped (due to a crash between step 1 and step 2) is immediately
/// zeroed on disk and `fsync`ed before the book becomes usable.
pub struct WalPadBook {
    data_path: PathBuf,
    wal_path: PathBuf,
    data_file: File,
    wal_file: File,
    enc_key_bytes: usize,
    pages: BTreeMap<u64, PadPage>,
    slot_map: BTreeMap<u64, u64>, // page_id -> record slot index in data_file
    burned: BTreeSet<u64>,
    total_slots: u64,
    next_id: u64,
}

impl WalPadBook {
    /// Compute the companion WAL path (`<path>.wal`) for a given pad data file path.
    pub fn wal_path_for(path: &Path) -> PathBuf {
        let mut os = path.as_os_str().to_os_string();
        os.push(".wal");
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

    /// Create (or re-initialize) a crash-safe `WalPadBook` on disk with `initial_pages`.
    pub fn create(
        path: impl AsRef<Path>,
        enc_key_bytes: usize,
        initial_pages: Vec<PadPage>,
    ) -> Result<Self, OtpError> {
        if enc_key_bytes > MAX_SANE_ENC_KEY_BYTES {
            return Err(OtpError::CorruptStorage(format!(
                "enc_key_bytes {enc_key_bytes} exceeds limit {MAX_SANE_ENC_KEY_BYTES}"
            )));
        }

        let data_path = path.as_ref().to_path_buf();
        let wal_path = Self::wal_path_for(&data_path);

        if let Some(parent) = data_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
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

        // Write fixed 24-byte data header.
        let mut header = [0u8; PAD_HEADER_LEN as usize];
        header[0..8].copy_from_slice(PAD_MAGIC);
        header[8..12].copy_from_slice(&PAD_VERSION.to_be_bytes());
        header[12..16].copy_from_slice(&(enc_key_bytes as u32).to_be_bytes());
        data_file.write_all(&header)?;
        data_file.sync_all()?;

        // Write 8-byte WAL header.
        wal_file.write_all(WAL_MAGIC)?;
        wal_file.sync_all()?;

        // Persist directory entries for newly created pad & WAL files on Unix.
        sync_parent_dir(&data_path)?;

        let mut book = Self {
            data_path,
            wal_path,
            data_file,
            wal_file,
            enc_key_bytes,
            pages: BTreeMap::new(),
            slot_map: BTreeMap::new(),
            burned: BTreeSet::new(),
            total_slots: 0,
            next_id: 0,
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

    /// Open and crash-recover an existing `WalPadBook` from disk.
    ///
    /// Replays `<path>.wal`, burns and overwrites with zeros any page whose WAL burn record
    /// was committed prior to an unclean shutdown, and truncates incomplete trailing records.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, OtpError> {
        let data_path = path.as_ref().to_path_buf();
        let wal_path = Self::wal_path_for(&data_path);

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

        // Read & validate header.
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

        let record_size = Self::record_size_for(enc_key_bytes);
        let body_len = data_len - PAD_HEADER_LEN;
        let total_slots = body_len / record_size as u64;
        let valid_len = PAD_HEADER_LEN + total_slots * record_size as u64;

        // M-01: Open, lock, and replay `<path>.wal` FIRST (before truncating or scanning
        // `data_file` slots) so a torn multi-page wipe of a WAL-committed burned slot never
        // bricks the pad book by failing `mac_r != 0` validation!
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
                if total_slots > 0 {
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
            Err(e) => return Err(e.into()),
        };

        let wal_len = wal_file.metadata()?.len();
        let mut wal_burned = BTreeSet::new();

        if wal_len == 0 {
            if total_slots > 0 {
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
                let pid = u64::from_be_bytes(wal_rec[1..9].try_into().unwrap());
                let pid_inv = u64::from_be_bytes(wal_rec[9..17].try_into().unwrap());
                if op == WAL_OP_BURN && pid_inv == !pid {
                    wal_burned.insert(pid);
                    valid_wal_end = WAL_HEADER_LEN + (i + 1) * WAL_RECORD_LEN as u64;
                } else {
                    // Fail closed on ANY corrupted full-length WAL record; silently truncating
                    // a full record could un-burn a spent pad page and cause a two-time-pad.
                    return Err(OtpError::CorruptStorage(format!(
                        "corrupt full-length WAL record at index {i} of {num_wal_recs}"
                    )));
                }
            }

            // Truncate ONLY strictly partial trailing bytes (< WAL_RECORD_LEN) after all full records validate.
            if valid_wal_end != wal_len {
                wal_file.set_len(valid_wal_end)?;
                wal_file.sync_all()?;
            }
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

        // Read all page slots from the data file.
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
            // key/state validation (which could fail due to a torn cross-page zero-wipe crash)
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
                    // Defense-in-depth: if any key byte in a burned slot is non-zero, wipe it.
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
                    let mac_r = u128::from_be_bytes(rec_buf[9..25].try_into().unwrap());
                    let mac_s = u128::from_be_bytes(rec_buf[25..41].try_into().unwrap());
                    if mac_r == 0 || mac_r >= PRIME_P || mac_s >= PRIME_P {
                        return Err(OtpError::CorruptStorage(format!(
                            "degenerate or non-canonical MAC key scalar at slot {slot_idx}"
                        )));
                    }
                    let enc_key = rec_buf[41..41 + enc_key_bytes].to_vec();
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
            let zeros = vec![0u8; 1 + 16 + 16 + enc_key_bytes];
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

        Ok(Self {
            data_path,
            wal_path,
            data_file,
            wal_file,
            enc_key_bytes,
            pages,
            slot_map,
            burned,
            total_slots,
            next_id,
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
            .and_then(|v| v.checked_add(8)) // skip 8-byte page_id; overwrite state + mac_r + mac_s + enc_key
            .ok_or_else(|| OtpError::CorruptStorage("slot offset overflow".into()))?;
        Ok(rec_off)
    }

    /// Step 1: Append BURN record to WAL and `fsync` BEFORE touching data file or returning page.
    /// Truncates back to `pre_len` on partial write / `sync_all` failure (closing M-15).
    fn append_wal_burn(&mut self, page_id: u64) -> Result<(), OtpError> {
        let mut wal_rec = [0u8; WAL_RECORD_LEN];
        wal_rec[0] = WAL_OP_BURN;
        wal_rec[1..9].copy_from_slice(&page_id.to_be_bytes());
        wal_rec[9..17].copy_from_slice(&(!page_id).to_be_bytes());
        let pre_len = self.wal_file.metadata()?.len();
        let write_res = (|| -> io::Result<()> {
            self.wal_file.seek(SeekFrom::Start(pre_len))?;
            self.wal_file.write_all(&wal_rec)?;
            self.wal_file.sync_all()?;
            Ok(())
        })();
        if let Err(err) = write_res {
            let _ = self.wal_file.set_len(pre_len);
            let _ = self.wal_file.sync_all();
            return Err(err.into());
        }
        Ok(())
    }

    /// Step 2: Overwrite state, `mac_r`, `mac_s`, and `enc_key` bytes on disk with zeros + `fsync`.
    fn wipe_disk_slot(&mut self, slot_idx: u64) -> Result<(), OtpError> {
        let record_size = Self::record_size_for(self.enc_key_bytes);
        let wipe_offset = Self::slot_wipe_offset(slot_idx, record_size)?;
        let zeros = vec![0u8; 1 + 16 + 16 + self.enc_key_bytes];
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

    /// Borrow an unused page by `page_id` without burning it.
    #[inline]
    pub fn peek_unused(&self, page_id: u64) -> Option<&PadPage> {
        self.pages.get(&page_id)
    }

    /// Borrow the lowest-ID unused page without burning it.
    #[inline]
    pub fn peek_next(&self) -> Option<&PadPage> {
        self.pages.values().next()
    }

    /// Crash-safely burn (WAL + disk zero-overwrite + fsync) and return the lowest-ID unused page.
    pub fn pop_next(&mut self) -> Result<PadPage, OtpError> {
        let Some(&page_id) = self.pages.keys().next() else {
            return Err(OtpError::PadExhausted);
        };
        self.pop_page(page_id)
    }

    /// Crash-safely burn (WAL + disk zero-overwrite + fsync) and return a specific unused page.
    pub fn pop_page(&mut self, page_id: u64) -> Result<PadPage, OtpError> {
        if self.burned.contains(&page_id) {
            return Err(OtpError::PageAlreadyBurned(page_id));
        }
        let Some(&slot_idx) = self.slot_map.get(&page_id) else {
            return Err(OtpError::PageNotFound(page_id));
        };

        // Step 1: Durability FIRST — fsync WAL burn record before releasing or modifying RAM.
        self.append_wal_burn(page_id)?;

        // Immediately retire page from RAM (`pages`/`slot_map`) and mark `burned` even if Step 2
        // disk wipe fails, guaranteeing zero reuse within the live process.
        self.slot_map.remove(&page_id);
        self.burned.insert(page_id);
        let page = self
            .pages
            .remove(&page_id)
            .expect("slot_map and pages must stay in sync");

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

    /// Atomically persist and append new pages to disk (`fsync`) and memory.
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
            let base = i * record_size;
            buf[base..base + 8].copy_from_slice(&page.page_id.to_be_bytes());
            buf[base + 8] = PAGE_STATE_ACTIVE;
            buf[base + 9..base + 25].copy_from_slice(&page.mac_r().to_be_bytes());
            buf[base + 25..base + 41].copy_from_slice(&page.mac_s().to_be_bytes());
            buf[base + 41..base + 41 + self.enc_key_bytes].copy_from_slice(page.enc_key());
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
    fn peek_unused(&self, page_id: u64) -> Option<&PadPage> {
        self.peek_unused(page_id)
    }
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

        // Slot 1 must still be intact and active.
        let slot1 = &disk_bytes
            [PAD_HEADER_LEN as usize + rec_size..PAD_HEADER_LEN as usize + 2 * rec_size];
        assert_eq!(u64::from_be_bytes(slot1[0..8].try_into().unwrap()), 1);
        assert_eq!(slot1[8], PAGE_STATE_ACTIVE);
        assert!(slot1[41..].iter().all(|&b| b == 0x5A));

        // Simulate a sudden crash AFTER WAL fsync for page 1, BEFORE disk slot 1 was wiped!
        {
            let wal_path = WalPadBook::wal_path_for(&path);
            let mut wal = OpenOptions::new().append(true).open(&wal_path).unwrap();
            let mut wal_rec = [0u8; WAL_RECORD_LEN];
            wal_rec[0] = WAL_OP_BURN;
            wal_rec[1..9].copy_from_slice(&1u64.to_be_bytes());
            wal_rec[9..17].copy_from_slice(&(!1u64).to_be_bytes());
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
            // Commit WAL_OP_BURN for page 0, then simulate torn page flush: mac_r zeroed while state == ACTIVE.
            let wal_path = WalPadBook::wal_path_for(&path);
            let mut wf = OpenOptions::new().append(true).open(&wal_path).unwrap();
            let mut wrec = [0u8; WAL_RECORD_LEN];
            wrec[0] = WAL_OP_BURN;
            wrec[1..9].copy_from_slice(&0u64.to_be_bytes());
            wrec[9..17].copy_from_slice(&(!0u64).to_be_bytes());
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
    }
}
