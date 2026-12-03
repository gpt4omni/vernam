//! Linear move-only OTP paired channel tokens (`SendPadPage<N>` / `RecvPadPage<N>`)
//! and immediately-scrubbed batch-linear `OneTimePadWindow<W>` (`#![no_std]`,
//! `#![forbid(unsafe_code)]`).

use core::fmt;

use vernam_mem::{ZeroizeSlot, scrub_fence, volatile_zero_bytes};

use crate::cw_mac::{CwMacError, OneTimeCwKey};
use crate::domains::{REPLAY_CONTEXT_BYTES, ReplayContext};
use crate::field::{FieldError, NonZeroSecretField, SecretField};

/// Fixed 50-byte injective OTP channel header:
/// `ReplayContext(34B) || channel_id_le(8B) || page_seq_le(8B)` (`F-08`).
const OTP_HEADER_BYTES: usize = REPLAY_CONTEXT_BYTES + 16;

#[inline]
const fn encode_otp_auth_header(
    ctx: &ReplayContext,
    channel_id: u64,
    page_seq: u64,
) -> [u8; OTP_HEADER_BYTES] {
    let ctx_bytes = ctx.to_canonical_bytes();
    let ch_bytes = channel_id.to_le_bytes();
    let seq_bytes = page_seq.to_le_bytes();
    let mut out = [0u8; OTP_HEADER_BYTES];
    let mut i = 0usize;
    while i < REPLAY_CONTEXT_BYTES {
        out[i] = ctx_bytes[i];
        i += 1;
    }
    let mut j = 0usize;
    while j < 8 {
        out[REPLAY_CONTEXT_BYTES + j] = ch_bytes[j];
        out[REPLAY_CONTEXT_BYTES + 8 + j] = seq_bytes[j];
        j += 1;
    }
    out
}

/// Errors produced by OTP page and pad-window consumption.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OtpTokenError {
    /// Plaintext or ciphertext exceeds page capacity `N`, or output buffer is too small.
    LengthMismatch,
    /// Carter-Wegman authentication failed on receive (ciphertext is NEVER decrypted).
    MacFailed(CwMacError),
    /// Batch window has insufficient remaining unconsumed pads.
    Exhausted,
    /// Non-canonical field element supplied to pad window initialization.
    NonCanonicalPad(FieldError),
}

/// Linear single-use OTP sending pad page minted ONLY via [`mint_paired_channel`].
///
/// Security invariants:
/// - `!Clone`, `!Copy`, `#[must_use]`
/// - Zero `enc_key()` getter and zero `duplicate_for_peer()` method
/// - Volatile-zeroizes pad bytes and MAC key via `vernam-mem` on `Drop`
#[must_use = "SendPadPage must be consumed by encrypt_and_mac or explicitly dropped"]
pub struct SendPadPage<const N: usize> {
    channel_id: u64,
    page_seq: u64,
    pad: [u8; N],
    mac_key: Option<OneTimeCwKey>,
}

/// Linear single-use OTP receiving pad page minted ONLY via [`mint_paired_channel`].
///
/// Security invariants:
/// - `!Clone`, `!Copy`, `#[must_use]`
/// - Verifies CW-MAC BEFORE decrypting plaintext
/// - Zero `enc_key()` getter and zero `duplicate_for_peer()` method
/// - Volatile-zeroizes pad bytes and MAC key via `vernam-mem` on `Drop`
#[must_use = "RecvPadPage must be consumed by verify_and_decrypt or explicitly dropped"]
pub struct RecvPadPage<const N: usize> {
    channel_id: u64,
    page_seq: u64,
    pad: [u8; N],
    mac_key: Option<OneTimeCwKey>,
}

/// Mint a paired one-time `(SendPadPage<N>, RecvPadPage<N>)` channel endpoint pair.
///
/// This is the sole constructor for `SendPadPage` and `RecvPadPage`, ensuring neither
/// side exposes raw key getters or peer duplication methods.
pub fn mint_paired_channel<const N: usize>(
    channel_id: u64,
    page_seq: u64,
    mut pad_bytes: [u8; N],
    mac_r: NonZeroSecretField,
    mac_s: SecretField,
) -> (SendPadPage<N>, RecvPadPage<N>) {
    let send_key = OneTimeCwKey::from_secrets(mac_r.duplicate(), mac_s.duplicate());
    let recv_key = OneTimeCwKey::from_secrets(mac_r, mac_s);
    let send_pad = pad_bytes;
    let recv_pad = pad_bytes;
    volatile_zero_bytes(&mut pad_bytes);
    (
        SendPadPage {
            channel_id,
            page_seq,
            pad: send_pad,
            mac_key: Some(send_key),
        },
        RecvPadPage {
            channel_id,
            page_seq,
            pad: recv_pad,
            mac_key: Some(recv_key),
        },
    )
}

impl<const N: usize> SendPadPage<N> {
    #[inline(always)]
    pub const fn channel_id(&self) -> u64 {
        self.channel_id
    }

    #[inline(always)]
    pub const fn page_seq(&self) -> u64 {
        self.page_seq
    }

    /// Encrypt `plaintext` into `out_ciphertext[..plaintext.len()]` with one-time pad XOR
    /// and authenticate `(ctx, channel_id, page_seq, ciphertext)` using the single-use
    /// `OneTimeCwKey`, consuming and volatile-scrubbing `self`.
    pub fn encrypt_and_mac(
        mut self,
        ctx: &ReplayContext,
        plaintext: &[u8],
        out_ciphertext: &mut [u8],
    ) -> Result<([u8; 16], usize), OtpTokenError> {
        let len = plaintext.len();
        if len > N || out_ciphertext.len() < len {
            return Err(OtpTokenError::LengthMismatch);
        }
        let mut i = 0usize;
        while i < len {
            out_ciphertext[i] = plaintext[i] ^ self.pad[i];
            i += 1;
        }
        let mac_key = self
            .mac_key
            .take()
            .ok_or(OtpTokenError::MacFailed(CwMacError::NonCanonicalKey))?;
        let header = encode_otp_auth_header(ctx, self.channel_id, self.page_seq);
        let tag = mac_key
            .mac_prefixed_bytes(ctx.domain_u128(), &header, &out_ciphertext[..len])
            .map_err(OtpTokenError::MacFailed)?;
        Ok((tag, len))
    }
}

impl<const N: usize> RecvPadPage<N> {
    #[inline(always)]
    pub const fn channel_id(&self) -> u64 {
        self.channel_id
    }

    #[inline(always)]
    pub const fn page_seq(&self) -> u64 {
        self.page_seq
    }

    /// Authenticate `ciphertext` in constant time BEFORE XOR-decrypting into
    /// `out_plaintext[..ciphertext.len()]`, consuming and volatile-scrubbing `self`.
    pub fn verify_and_decrypt(
        mut self,
        ctx: &ReplayContext,
        ciphertext: &[u8],
        tag: &[u8; 16],
        out_plaintext: &mut [u8],
    ) -> Result<usize, OtpTokenError> {
        let len = ciphertext.len();
        if len > N || out_plaintext.len() < len {
            return Err(OtpTokenError::LengthMismatch);
        }
        let mac_key = self
            .mac_key
            .take()
            .ok_or(OtpTokenError::MacFailed(CwMacError::NonCanonicalKey))?;
        let header = encode_otp_auth_header(ctx, self.channel_id, self.page_seq);
        mac_key
            .verify_prefixed_bytes(ctx.domain_u128(), &header, ciphertext, tag)
            .map_err(OtpTokenError::MacFailed)?;
        let mut i = 0usize;
        while i < len {
            out_plaintext[i] = ciphertext[i] ^ self.pad[i];
            i += 1;
        }
        Ok(len)
    }
}

impl<const N: usize> Drop for SendPadPage<N> {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.pad);
        self.mac_key = None;
    }
}

impl<const N: usize> Drop for RecvPadPage<N> {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.pad);
        self.mac_key = None;
    }
}

impl<const N: usize> fmt::Debug for SendPadPage<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SendPadPage")
            .field("channel_id", &self.channel_id)
            .field("page_seq", &self.page_seq)
            .field("pad", &"[REDACTED]")
            .finish()
    }
}

impl<const N: usize> fmt::Debug for RecvPadPage<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RecvPadPage")
            .field("channel_id", &self.channel_id)
            .field("page_seq", &self.page_seq)
            .field("pad", &"[REDACTED]")
            .finish()
    }
}

/// Immediately-scrubbed batch-linear OTP window for SIMD 8-wide streaming channels (`HIGH-R2-04`).
///
/// Guarantees:
/// - Compile-time `W > 0 && W % 8 == 0`
/// - Monotonic pre-advance of `cursor` strictly BEFORE invoking `op` (never rolled back!)
/// - Single bulk volatile scrub of `[old_cursor..new_cursor]` + single `SeqCst` fence
///   immediately on return or unwind of EVERY `consume_batch_8x` call
/// - Zero lingering consumed plaintext pads in RAM between batches
#[must_use = "OneTimePadWindow holds live one-time pad secrets"]
pub struct OneTimePadWindow<const W: usize> {
    buf: [[SecretField; 2]; W],
    cursor: usize,
}

impl<const W: usize> OneTimePadWindow<W> {
    const _ASSERT_SIMD_MULTIPLE: () =
        assert!(W > 0 && W % 8 == 0, "W must be a non-zero multiple of 8");

    /// Construct a new batch-linear window from `W` canonical `(r_i, s_i)` pad pairs.
    ///
    /// Guarantees via a local `Drop` guard that ALL `W` raw input pairs are volatile-zeroed
    /// with `scrub_fence()` on every exit path, including early `NonCanonicalPad` errors (`LOW-02`).
    pub fn from_raw_pairs(pairs: [[u128; 2]; W]) -> Result<Self, OtpTokenError> {
        let () = Self::_ASSERT_SIMD_MULTIPLE;

        struct RawPairsScrubGuard<const N: usize> {
            raw: [[u128; 2]; N],
        }
        impl<const N: usize> Drop for RawPairsScrubGuard<N> {
            fn drop(&mut self) {
                let mut idx = 0usize;
                while idx < N {
                    vernam_mem::volatile_zero_u128_unscoped(&mut self.raw[idx][0]);
                    vernam_mem::volatile_zero_u128_unscoped(&mut self.raw[idx][1]);
                    idx += 1;
                }
                scrub_fence();
            }
        }

        let guard = RawPairsScrubGuard { raw: pairs };
        let mut buf: [[SecretField; 2]; W] = [const { [SecretField::ZERO, SecretField::ZERO] }; W];
        let mut i = 0usize;
        while i < W {
            let a = SecretField::new(guard.raw[i][0]).map_err(OtpTokenError::NonCanonicalPad)?;
            let b = SecretField::new(guard.raw[i][1]).map_err(OtpTokenError::NonCanonicalPad)?;
            buf[i] = [a, b];
            i += 1;
        }
        drop(guard);
        Ok(Self { buf, cursor: 0 })
    }

    /// Number of pad pairs already consumed (monotonic, never decreases).
    #[inline(always)]
    pub const fn consumed(&self) -> usize {
        self.cursor
    }

    /// Number of pad pairs still available for consumption.
    #[inline(always)]
    pub const fn remaining(&self) -> usize {
        W - self.cursor
    }

    /// Consume `num_chunks * 8` pad pairs with ZERO per-tick fences/zeros inside `op`.
    ///
    /// Advances `cursor` strictly BEFORE invoking `op` (never rolled back on error or panic)
    /// and executes ONE bulk volatile scrub of `[old_cursor..new_cursor]` on exit/unwind.
    pub fn consume_batch_8x<R>(
        &mut self,
        num_chunks: usize,
        op: impl FnOnce(&[[SecretField; 2]]) -> R,
    ) -> Result<R, OtpTokenError> {
        let () = Self::_ASSERT_SIMD_MULTIPLE;
        let count = num_chunks.checked_mul(8).ok_or(OtpTokenError::Exhausted)?;
        let end = self.cursor.checked_add(count).ok_or(OtpTokenError::Exhausted)?;
        if end > W {
            return Err(OtpTokenError::Exhausted);
        }

        let start = self.cursor;
        // Monotonic pre-advance: NEVER rolled back on error or panic!
        self.cursor = end;

        struct ScrubGuard<'a> {
            slice: &'a mut [[SecretField; 2]],
        }
        impl Drop for ScrubGuard<'_> {
            fn drop(&mut self) {
                let mut i = 0usize;
                while i < self.slice.len() {
                    self.slice[i][0].volatile_zero_unscoped();
                    self.slice[i][1].volatile_zero_unscoped();
                    i += 1;
                }
                scrub_fence();
            }
        }

        let guard = ScrubGuard {
            slice: &mut self.buf[start..end],
        };
        Ok(op(guard.slice))
    }
}

impl<const W: usize> ZeroizeSlot for OneTimePadWindow<W> {
    fn zeroize_in_place(&mut self) {
        let mut i = self.cursor;
        while i < W {
            self.buf[i][0].volatile_zero_unscoped();
            self.buf[i][1].volatile_zero_unscoped();
            i += 1;
        }
        self.cursor = W;
        scrub_fence();
    }
}

impl<const W: usize> Drop for OneTimePadWindow<W> {
    fn drop(&mut self) {
        self.zeroize_in_place();
    }
}

impl<const W: usize> fmt::Debug for OneTimePadWindow<W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OneTimePadWindow")
            .field("capacity", &W)
            .field("cursor", &self.cursor)
            .field("buf", &"[REDACTED]")
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domains::DomainTag;
    use crate::field::PublicField;

    #[test]
    fn test_paired_otp_channel_roundtrip_and_tamper_rejection() {
        let ctx = ReplayContext::new(1, 0, 5, 0, DomainTag::OtpChannelFrame);
        let (tx, rx) = mint_paired_channel(
            99,
            1,
            [0xA5u8; 64],
            NonZeroSecretField::new(12345).unwrap(),
            SecretField::new(67890).unwrap(),
        );
        let msg = b"vernam nest ring-0 one-time pad frame";
        let mut ct = [0u8; 64];
        let (tag, len) = tx.encrypt_and_mac(&ctx, msg, &mut ct).unwrap();
        assert_eq!(len, msg.len());

        let mut pt = [0u8; 64];
        let pt_len = rx.verify_and_decrypt(&ctx, &ct[..len], &tag, &mut pt).unwrap();
        assert_eq!(&pt[..pt_len], msg);

        // Tampered ciphertext MUST fail MAC and leave output buffer untouched.
        let (tx2, rx2) = mint_paired_channel(
            99,
            2,
            [0x5Au8; 64],
            NonZeroSecretField::new(54321).unwrap(),
            SecretField::new(98765).unwrap(),
        );
        let (tag2, len2) = tx2.encrypt_and_mac(&ctx, msg, &mut ct).unwrap();
        ct[0] ^= 0x01;
        let mut pt2 = [0xCCu8; 64];
        assert!(rx2.verify_and_decrypt(&ctx, &ct[..len2], &tag2, &mut pt2).is_err());
        assert_eq!(pt2, [0xCCu8; 64]);

        // F-08 regression: injective channel_id/page_seq binding rejects XOR-aliased
        // `(epoch ^ k, page_seq ^ k)` and `(pool_id ^ k, channel_id ^ k)` collisions!
        let k = 0x1234u64;
        let ctx_a = ReplayContext::new(1, 0, 5, 7, DomainTag::OtpChannelFrame);
        let ctx_b = ReplayContext::new(1, 0, 5 ^ k, 7 ^ k, DomainTag::OtpChannelFrame);
        let (tx_a, _) = mint_paired_channel(
            99,
            1,
            [0xA5u8; 64],
            NonZeroSecretField::new(12345).unwrap(),
            SecretField::new(67890).unwrap(),
        );
        let (_, rx_b) = mint_paired_channel(
            99 ^ k,
            1 ^ k,
            [0xA5u8; 64],
            NonZeroSecretField::new(12345).unwrap(),
            SecretField::new(67890).unwrap(),
        );
        let mut ct_a = [0u8; 64];
        let (tag_a, len_a) = tx_a.encrypt_and_mac(&ctx_a, msg, &mut ct_a).unwrap();
        let mut pt_b = [0u8; 64];
        assert!(
            rx_b.verify_and_decrypt(&ctx_b, &ct_a[..len_a], &tag_a, &mut pt_b)
                .is_err(),
            "F-08: XOR-aliased (epoch^k, page_seq^k) / (pool_id^k, channel_id^k) MUST NOT collide"
        );
    }

    #[test]
    fn test_pad_window_pre_advance_and_immediate_bulk_scrub() {
        let mut raw = [[0u128; 2]; 16];
        for i in 0..16 {
            raw[i] = [(i as u128) + 10, (i as u128) + 100];
        }
        let mut win = OneTimePadWindow::<16>::from_raw_pairs(raw).unwrap();
        assert_eq!(win.remaining(), 16);

        let sum = win
            .consume_batch_8x(1, |slice| {
                assert_eq!(slice.len(), 8);
                slice[0][0].declassify_public()
            })
            .unwrap();
        assert_eq!(sum, PublicField::from_u64(10));
        assert_eq!(win.consumed(), 8);
        assert_eq!(win.remaining(), 8);

        // Consumed region [0..8] MUST already be zeroized immediately after batch return!
        for i in 0..8 {
            assert!(win.buf[i][0].ct_eq_public(PublicField::ZERO));
            assert!(win.buf[i][1].ct_eq_public(PublicField::ZERO));
        }
        // Unconsumed region [8..16] still intact until consumed.
        assert!(win.buf[8][0].ct_eq_public(PublicField::from_u64(18)));

        // Over-request fails without advancing cursor.
        assert_eq!(win.consume_batch_8x(2, |_| ()), Err(OtpTokenError::Exhausted));
        assert_eq!(win.remaining(), 8);

        // LOW-02: NonCanonicalPad error returns cleanly and triggers drop-guard scrub of all pairs.
        let mut bad_raw = [[42u128; 2]; 8];
        bad_raw[2][0] = crate::field::PRIME_P;
        assert!(matches!(
            OneTimePadWindow::<8>::from_raw_pairs(bad_raw),
            Err(OtpTokenError::NonCanonicalPad(_))
        ));
    }
}
