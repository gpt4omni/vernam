//! 0-safe, underflow-free OTS sliding-window anti-replay state machine (`HIGH-R2-06`,
//! `LOW-R3-02`, verified bit-for-bit against `CommitGate.lean::ots_sliding_window_sound`).
//!
//! Representation:
//! - `window == 0` is the empty sentinel (account has never signed any leaf yet).
//! - Once `window != 0`, bit `0` represents `ots_hwm`, and bit `d` (`0 <= d < 64`)
//!   represents `ots_hwm - d`.
//! - Forward jumps exceeding `MAX_OTS_JUMP` (64) are rejected; sequential fast path
//!   evaluates `leaf > hwm && leaf - hwm == 1` (never `hwm + 1`, avoiding `u64::MAX` overflow).

/// Maximum forward leaf index jump permitted in a single transaction.
pub const MAX_OTS_JUMP: u64 = 64;

/// Errors returned by [`check_and_mark_ots_leaf`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OtsWindowError {
    /// Forward jump exceeded `MAX_OTS_JUMP`.
    JumpTooLarge,
    /// Leaf is older than the 64-bit sliding window behind `ots_hwm`.
    ExpiredOrReplayed,
    /// Leaf bit is already marked spent inside `window`.
    DuplicateNullifier,
}

/// Pure `#![no_std]`, panic-free, overflow-free OTS sliding window transition.
#[inline(always)]
pub fn check_and_mark_ots_leaf(
    ots_hwm: &mut u64,
    window: &mut u64,
    leaf: u64,
) -> Result<(), OtsWindowError> {
    let w = *window;
    if w == 0 {
        if leaf > MAX_OTS_JUMP {
            return Err(OtsWindowError::JumpTooLarge);
        }
        *ots_hwm = leaf;
        *window = 1u64;
        return Ok(());
    }

    let hwm = *ots_hwm;
    if leaf > hwm {
        let shift = leaf - hwm;
        if shift == 1 {
            *window = (w << 1) | 1u64;
            *ots_hwm = leaf;
            return Ok(());
        }
        if shift > MAX_OTS_JUMP {
            return Err(OtsWindowError::JumpTooLarge);
        }
        *window = if shift >= 64 { 1u64 } else { (w << shift) | 1u64 };
        *ots_hwm = leaf;
        Ok(())
    } else {
        let delta = hwm - leaf;
        if delta >= 64 {
            return Err(OtsWindowError::ExpiredOrReplayed);
        }
        let mask = 1u64 << delta;
        if (w & mask) != 0 {
            return Err(OtsWindowError::DuplicateNullifier);
        }
        *window = w | mask;
        Ok(())
    }
}
