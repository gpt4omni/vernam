//! Pure `#![no_std]`, `#![forbid(unsafe_code)]` Dishonest-Majority (`(N - 1)`-of-`N`) SPDZ
//! additive secret sharing, global IT-MACs, BDOZ pairwise IT-MACs, linear Beaver triples/squares,
//! and closure-scoped `AtomicU8` `EpochTaintLatch` with `MED-R3-01` hardening.

use core::fmt;
use core::marker::PhantomData;
use core::sync::atomic::{AtomicU8, AtomicU64, Ordering};

use vernam_mem::{ZeroizeSlot, volatile_zero_u128};

use crate::field::{
    PublicField, SecretField, add_mod, ct_eq_u128, is_canonical, mul_mod, sub_mod,
};
use crate::keccak256::Sha3_256;

/// Default bit width covering the full `21,000,000 VRNM` (`2.1e15 < 2^51` vern) supply cap.
pub const DEFAULT_SPDZ_RANGE_BITS: usize = 52;

/// Maximum supported range-proof bit width (`0 <= x < 2^64`).
pub const MAX_SPDZ_RANGE_BITS: usize = 64;

/// Bounded spin limit before `EpochTaintLatch::with_exclusive_opening` yields `OpeningBusy`.
pub const MAX_SPIN_ITERS: u32 = 64;

const STATE_IDLE: u8 = 0;
const STATE_OPENING_IN_FLIGHT: u8 = 1;
const STATE_TAINTED: u8 = 2;

/// Errors produced by `no_std` SPDZ dishonest-majority arithmetic and MAC checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpdzKernelError {
    /// A field element was `>= PRIME_P`.
    NonCanonicalElement,
    /// Two shares belonged to different party IDs during a local operation.
    PartyMismatch,
    /// Two shares or a share and token belonged to different `(shard_id, epoch_id)`.
    EpochOrShardMismatch,
    /// A required non-zero scalar (e.g. sacrifice challenge or global MAC key) was `0`.
    ZeroScalar,
    /// Empty residual slice passed to a verification routine.
    EmptyResiduals,
    /// Global SPDZ MAC residual sum was non-zero (active cheating detected).
    MacCheckFailed,
    /// Pairwise BDOZ IT-MAC verification failed, identifying `culprit`.
    PairwiseMacFailed { culprit: u16 },
    /// Beaver triple sacrifice check failed (`a * b != c` or tampered opening).
    SacrificeFailed,
    /// The `(shard_id, epoch_id)` taint latch has permanently transitioned to `STATE_TAINTED`.
    EpochTainted { shard_id: u16, epoch_id: u64 },
}

/// Errors produced by [`EpochTaintLatch::with_exclusive_opening`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpdzOpeningError<E> {
    /// This `(shard_id, epoch_id)` is permanently tainted; caller must rotate `alpha_shard`.
    EpochTainted { shard_id: u16, epoch_id: u64 },
    /// Another thread held the exclusive opening window for `MAX_SPIN_ITERS` iterations.
    OpeningBusy,
    /// Returned `VerifiedMacReceipt` did not match `(shard_id, epoch_id, opening_seq)`.
    ReceiptMismatch,
    /// Inner opening closure returned an error (drop-bomb automatically tainted the latch).
    Inner(E),
}

// ============================================================================
// Ring 0 Nest v3 + MED-R3-01 Closure-Scoped EpochTaintLatch & Linear Shares
// ============================================================================

/// Non-`Copy`, non-`Clone` lifetime-bound proof token referencing [`EpochTaintLatch`]
/// directly so [`SpdzWireShare::fanout`] re-checks live taint state on every invocation
/// (`MED-03`).
pub struct EpochShareToken<'a> {
    latch: &'a EpochTaintLatch,
    _not_send_sync: PhantomData<*mut ()>,
}

impl<'a> EpochShareToken<'a> {
    #[inline(always)]
    pub const fn shard_id(&self) -> u16 {
        self.latch.shard_id
    }

    #[inline(always)]
    pub const fn epoch_id(&self) -> u64 {
        self.latch.epoch_id
    }

    #[inline]
    pub fn ensure_untainted(&self) -> Result<(), SpdzKernelError> {
        self.latch.ensure_share_untainted()
    }
}

impl fmt::Debug for EpochShareToken<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EpochShareToken")
            .field("shard_id", &self.latch.shard_id)
            .field("epoch_id", &self.latch.epoch_id)
            .finish()
    }
}

/// Non-escaping, `!Send + !Sync`, lifetime-invariant token passed ONLY inside
/// [`EpochTaintLatch::with_exclusive_opening`] (`MED-R3-01`).
pub struct ExclusiveOpeningToken<'a> {
    shard_id: u16,
    epoch_id: u64,
    opening_seq: u64,
    _not_send_sync_invariant: PhantomData<(*mut (), &'a mut &'a ())>,
}

impl<'a> ExclusiveOpeningToken<'a> {
    #[inline(always)]
    pub const fn shard_id(&self) -> u16 {
        self.shard_id
    }

    #[inline(always)]
    pub const fn epoch_id(&self) -> u64 {
        self.epoch_id
    }

    #[inline(always)]
    pub const fn opening_seq(&self) -> u64 {
        self.opening_seq
    }
}

/// Unforgeable MAC-verification receipt bound to BOTH the closure's invariant lifetime `'a`
/// AND monotonic `opening_seq` (`MED-R3-01`), minted ONLY by
/// [`verify_mac_residuals_with_token`].
pub struct VerifiedMacReceipt<'a> {
    shard_id: u16,
    epoch_id: u64,
    opening_seq: u64,
    residual_count: usize,
    residuals_digest: [u8; 32],
    _invariant: PhantomData<&'a mut &'a ()>,
}

impl<'a> VerifiedMacReceipt<'a> {
    #[inline(always)]
    pub const fn shard_id(&self) -> u16 {
        self.shard_id
    }

    #[inline(always)]
    pub const fn epoch_id(&self) -> u64 {
        self.epoch_id
    }

    #[inline(always)]
    pub const fn opening_seq(&self) -> u64 {
        self.opening_seq
    }

    #[inline(always)]
    pub const fn residual_count(&self) -> usize {
        self.residual_count
    }

    #[inline(always)]
    pub const fn residuals_digest(&self) -> [u8; 32] {
        self.residuals_digest
    }
}

/// Verify that all opened SPDZ MAC residuals sum to `0 (mod PRIME_P)` in constant time
/// within an active exclusive opening window, minting a lifetime- and sequence-bound
/// [`VerifiedMacReceipt<'a>`] (`MED-R3-01`).
pub fn verify_mac_residuals_with_token<'a>(
    token: &ExclusiveOpeningToken<'a>,
    residuals: &[SecretField],
) -> Result<VerifiedMacReceipt<'a>, SpdzKernelError> {
    if residuals.is_empty() {
        return Err(SpdzKernelError::EmptyResiduals);
    }
    let mut sum = 0u128;
    let mut h = Sha3_256::new();
    h.update(b"VRNM-SPDZ-RESIDUALS-V1");
    h.update(&(residuals.len() as u64).to_le_bytes());
    let mut i = 0usize;
    while i < residuals.len() {
        let raw = residuals[i].raw_internal();
        sum = add_mod(sum, raw);
        h.update(&raw.to_le_bytes());
        i += 1;
    }
    let residuals_digest = h.finalize();
    if ct_eq_u128(sum, 0) {
        Ok(VerifiedMacReceipt {
            shard_id: token.shard_id,
            epoch_id: token.epoch_id,
            opening_seq: token.opening_seq,
            residual_count: residuals.len(),
            residuals_digest,
            _invariant: PhantomData,
        })
    } else {
        Err(SpdzKernelError::MacCheckFailed)
    }
}

/// Per-shard, per-epoch SPDZ taint and exclusive opening latch (`HIGH-R2-03`, `MED-R3-01`).
///
/// State transitions:
/// - `STATE_IDLE (0) -> STATE_OPENING_IN_FLIGHT (1) -> STATE_IDLE (0)` ONLY with a matching
///   `VerifiedMacReceipt<'a>` whose `(shard_id, epoch_id, opening_seq)` matches the active
///   opening.
/// - Any error, panic, unwind, or mismatched receipt triggers the stack-local `DropBomb`,
///   permanently latching `STATE_TAINTED (2)`.
pub struct EpochTaintLatch {
    shard_id: u16,
    epoch_id: u64,
    state: AtomicU8,
    opening_seq: AtomicU64,
}

impl EpochTaintLatch {
    /// Create a fresh untainted latch for `(shard_id, epoch_id)`.
    pub const fn new(shard_id: u16, epoch_id: u64) -> Self {
        Self {
            shard_id,
            epoch_id,
            state: AtomicU8::new(STATE_IDLE),
            opening_seq: AtomicU64::new(0),
        }
    }

    #[inline(always)]
    pub const fn shard_id(&self) -> u16 {
        self.shard_id
    }

    #[inline(always)]
    pub const fn epoch_id(&self) -> u64 {
        self.epoch_id
    }

    /// Returns `true` iff this latch has permanently entered `STATE_TAINTED`.
    #[inline]
    pub fn is_tainted(&self) -> bool {
        self.state.load(Ordering::Acquire) == STATE_TAINTED
    }

    /// Explicitly latch the absorbing `STATE_TAINTED` state.
    #[inline]
    pub fn taint(&self) {
        self.state.store(STATE_TAINTED, Ordering::SeqCst);
    }

    /// Lock-free check for local zero-leakage share arithmetic.
    #[inline]
    pub fn ensure_share_untainted(&self) -> Result<(), SpdzKernelError> {
        if self.state.load(Ordering::Acquire) == STATE_TAINTED {
            return Err(SpdzKernelError::EpochTainted {
                shard_id: self.shard_id,
                epoch_id: self.epoch_id,
            });
        }
        Ok(())
    }

    /// Acquire a lifetime-bound [`EpochShareToken`] permitting linear wire fan-out while
    /// this latch remains untainted (`MED-03`).
    #[inline]
    pub fn acquire_share_token(&self) -> Result<EpochShareToken<'_>, SpdzKernelError> {
        self.ensure_share_untainted()?;
        Ok(EpochShareToken {
            latch: self,
            _not_send_sync: PhantomData,
        })
    }

    /// Unleakable closure-scoped exclusive opening barrier (`HIGH-R2-03` + `MED-R3-01`).
    ///
    /// Stack-local `DropBomb` cannot be leaked via `Box::leak` or `Rc` cycles; bounded spin
    /// (`MAX_SPIN_ITERS = 64`) prevents CPU priority inversion; `ExclusiveOpeningToken<'a>`
    /// is `!Send + !Sync` and `VerifiedMacReceipt<'a>` is bound to invariant `'a` + `opening_seq`.
    pub fn with_exclusive_opening<R, E, F>(&self, op: F) -> Result<R, SpdzOpeningError<E>>
    where
        F: for<'a> FnOnce(&mut ExclusiveOpeningToken<'a>) -> Result<(R, VerifiedMacReceipt<'a>), E>,
    {
        let mut spins = 0u32;
        loop {
            match self.state.compare_exchange(
                STATE_IDLE,
                STATE_OPENING_IN_FLIGHT,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => break,
                Err(STATE_TAINTED) => {
                    return Err(SpdzOpeningError::EpochTainted {
                        shard_id: self.shard_id,
                        epoch_id: self.epoch_id,
                    });
                }
                Err(_) => {
                    spins += 1;
                    if spins >= MAX_SPIN_ITERS {
                        return Err(SpdzOpeningError::OpeningBusy);
                    }
                    core::hint::spin_loop();
                }
            }
        }

        // Private stack-local drop-bomb: NEVER escapes this stack frame!
        struct DropBomb<'a> {
            latch: &'a EpochTaintLatch,
            armed: bool,
        }
        impl Drop for DropBomb<'_> {
            fn drop(&mut self) {
                if self.armed {
                    self.latch.state.store(STATE_TAINTED, Ordering::SeqCst);
                }
            }
        }

        let mut bomb = DropBomb {
            latch: self,
            armed: true,
        };
        let current_seq = self.opening_seq.fetch_add(1, Ordering::AcqRel).wrapping_add(1);
        let mut token = ExclusiveOpeningToken {
            shard_id: self.shard_id,
            epoch_id: self.epoch_id,
            opening_seq: current_seq,
            _not_send_sync_invariant: PhantomData,
        };

        let (result, receipt) = op(&mut token).map_err(SpdzOpeningError::Inner)?;
        if receipt.shard_id != self.shard_id
            || receipt.epoch_id != self.epoch_id
            || receipt.opening_seq != current_seq
        {
            return Err(SpdzOpeningError::ReceiptMismatch);
        }
        // CRIT-04: Use CAS so a concurrent taint() call to STATE_TAINTED is NEVER
        // clobbered back to STATE_IDLE (matching Lean 4 taint_latch_irreversible).
        // Keep DropBomb armed until after this CAS succeeds.
        if self
            .state
            .compare_exchange(
                STATE_OPENING_IN_FLIGHT,
                STATE_IDLE,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_err()
        {
            return Err(SpdzOpeningError::EpochTainted {
                shard_id: self.shard_id,
                epoch_id: self.epoch_id,
            });
        }
        bomb.armed = false;
        Ok(result)
    }
}

/// Sealed SPDZ wire share bound to `(party_id, shard_id, epoch_id)` with private
/// `SecretField` value/MAC and explicit token-gated linear fan-out.
pub struct SpdzWireShare {
    party_id: u16,
    shard_id: u16,
    epoch_id: u64,
    value: SecretField,
    mac: SecretField,
}

impl SpdzWireShare {
    pub fn new(
        party_id: u16,
        shard_id: u16,
        epoch_id: u64,
        value: SecretField,
        mac: SecretField,
    ) -> Self {
        Self {
            party_id,
            shard_id,
            epoch_id,
            value,
            mac,
        }
    }

    #[inline(always)]
    pub const fn party_id(&self) -> u16 {
        self.party_id
    }

    #[inline(always)]
    pub const fn shard_id(&self) -> u16 {
        self.shard_id
    }

    #[inline(always)]
    pub const fn epoch_id(&self) -> u64 {
        self.epoch_id
    }

    /// Controlled linear fan-out requiring a live untainted [`EpochShareToken`] matching
    /// this share's `(shard_id, epoch_id)` (`MED-03`).
    pub fn fanout(&self, token: &EpochShareToken<'_>) -> Result<Self, SpdzKernelError> {
        token.ensure_untainted()?;
        if token.shard_id() != self.shard_id || token.epoch_id() != self.epoch_id {
            return Err(SpdzKernelError::EpochOrShardMismatch);
        }
        Ok(Self {
            party_id: self.party_id,
            shard_id: self.shard_id,
            epoch_id: self.epoch_id,
            value: self.value.duplicate(),
            mac: self.mac.duplicate(),
        })
    }

    pub fn add(&self, rhs: &Self) -> Result<Self, SpdzKernelError> {
        if self.party_id != rhs.party_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        if self.shard_id != rhs.shard_id || self.epoch_id != rhs.epoch_id {
            return Err(SpdzKernelError::EpochOrShardMismatch);
        }
        Ok(Self {
            party_id: self.party_id,
            shard_id: self.shard_id,
            epoch_id: self.epoch_id,
            value: self.value.add(&rhs.value),
            mac: self.mac.add(&rhs.mac),
        })
    }

    pub fn sub(&self, rhs: &Self) -> Result<Self, SpdzKernelError> {
        if self.party_id != rhs.party_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        if self.shard_id != rhs.shard_id || self.epoch_id != rhs.epoch_id {
            return Err(SpdzKernelError::EpochOrShardMismatch);
        }
        Ok(Self {
            party_id: self.party_id,
            shard_id: self.shard_id,
            epoch_id: self.epoch_id,
            value: self.value.sub(&rhs.value),
            mac: self.mac.sub(&rhs.mac),
        })
    }

    pub fn scale(&self, scalar: PublicField) -> Self {
        Self {
            party_id: self.party_id,
            shard_id: self.shard_id,
            epoch_id: self.epoch_id,
            value: self.value.mul_public(scalar),
            mac: self.mac.mul_public(scalar),
        }
    }

    pub fn add_const(&self, constant: PublicField, alpha_i: &SecretField) -> Self {
        let value = if self.party_id == 0 {
            self.value.add_public(constant)
        } else {
            self.value.duplicate()
        };
        let mac = self.mac.add(&alpha_i.mul_public(constant));
        Self {
            party_id: self.party_id,
            shard_id: self.shard_id,
            epoch_id: self.epoch_id,
            value,
            mac,
        }
    }

    /// Compute party `i`'s MAC check residual `sigma_i = mac_i - alpha_i * opened_value`.
    pub fn mac_residual(&self, opened_value: PublicField, alpha_i: &SecretField) -> SecretField {
        self.mac.sub(&alpha_i.mul_public(opened_value))
    }

    /// Declassify this party's additive value share for a public opening broadcast,
    /// strictly gated behind an active [`ExclusiveOpeningToken<'_>`] matching `(shard_id, epoch_id)`
    /// (`MED-03`).
    #[inline]
    pub fn value_share_for_opening(
        &self,
        token: &ExclusiveOpeningToken<'_>,
    ) -> Result<PublicField, SpdzKernelError> {
        if token.shard_id != self.shard_id || token.epoch_id != self.epoch_id {
            return Err(SpdzKernelError::EpochOrShardMismatch);
        }
        Ok(self.value.declassify_public())
    }
}

impl ZeroizeSlot for SpdzWireShare {
    fn zeroize_in_place(&mut self) {
        self.value.zeroize_in_place();
        self.mac.zeroize_in_place();
    }
}

impl Drop for SpdzWireShare {
    fn drop(&mut self) {
        self.zeroize_in_place();
    }
}

impl fmt::Debug for SpdzWireShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzWireShare")
            .field("party_id", &self.party_id)
            .field("shard_id", &self.shard_id)
            .field("epoch_id", &self.epoch_id)
            .field("shares", &"[REDACTED]")
            .finish()
    }
}

/// Linear move-only single-use Beaver multiplication triple bound to `(shard_id, epoch_id)`.
///
/// `!Clone`, `!Copy`, `#[must_use]`, private fields, volatile `Drop`.
#[must_use = "OneTimeBeaverTriple must be consumed once by consume_mul"]
pub struct OneTimeBeaverTriple {
    a: SpdzWireShare,
    b: SpdzWireShare,
    c: SpdzWireShare,
}

impl OneTimeBeaverTriple {
    pub fn new(
        a: SpdzWireShare,
        b: SpdzWireShare,
        c: SpdzWireShare,
    ) -> Result<Self, SpdzKernelError> {
        if a.party_id != b.party_id || a.party_id != c.party_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        if a.shard_id != b.shard_id
            || a.shard_id != c.shard_id
            || a.epoch_id != b.epoch_id
            || a.epoch_id != c.epoch_id
        {
            return Err(SpdzKernelError::EpochOrShardMismatch);
        }
        Ok(Self { a, b, c })
    }

    #[inline(always)]
    pub const fn party_id(&self) -> u16 {
        self.a.party_id
    }

    #[inline(always)]
    pub const fn shard_id(&self) -> u16 {
        self.a.shard_id
    }

    #[inline(always)]
    pub const fn epoch_id(&self) -> u64 {
        self.a.epoch_id
    }

    /// Consume this triple by value to compute `[x * y] = [c] + d*[b] + e*[a] + d*e`.
    pub fn consume_mul(
        self,
        d_open: PublicField,
        e_open: PublicField,
        alpha_i: &SecretField,
    ) -> SpdzWireShare {
        let de = d_open.mul(e_open);
        let d_b = self.b.scale(d_open);
        let e_a = self.a.scale(e_open);
        // Party/shard/epoch already verified consistent in `new`.
        let val = add_mod(
            add_mod(self.c.value.raw_internal(), d_b.value.raw_internal()),
            e_a.value.raw_internal(),
        );
        let mac = add_mod(
            add_mod(self.c.mac.raw_internal(), d_b.mac.raw_internal()),
            e_a.mac.raw_internal(),
        );
        let base = SpdzWireShare {
            party_id: self.a.party_id,
            shard_id: self.a.shard_id,
            epoch_id: self.a.epoch_id,
            value: SecretField::reduce_from(val),
            mac: SecretField::reduce_from(mac),
        };
        base.add_const(de, alpha_i)
    }
}

impl ZeroizeSlot for OneTimeBeaverTriple {
    fn zeroize_in_place(&mut self) {
        self.a.zeroize_in_place();
        self.b.zeroize_in_place();
        self.c.zeroize_in_place();
    }
}

impl Drop for OneTimeBeaverTriple {
    fn drop(&mut self) {
        self.zeroize_in_place();
    }
}

impl fmt::Debug for OneTimeBeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OneTimeBeaverTriple")
            .field("party_id", &self.a.party_id)
            .field("shard_id", &self.a.shard_id)
            .field("epoch_id", &self.a.epoch_id)
            .field("shares", &"[REDACTED]")
            .finish()
    }
}

/// Linear move-only single-use Beaver square pair bound to `(shard_id, epoch_id)`.
///
/// `!Clone`, `!Copy`, `#[must_use]`, private fields, volatile `Drop`.
#[must_use = "OneTimeBeaverSquare must be consumed once by consume_square"]
pub struct OneTimeBeaverSquare {
    a: SpdzWireShare,
    a_sq: SpdzWireShare,
}

impl OneTimeBeaverSquare {
    pub fn new(a: SpdzWireShare, a_sq: SpdzWireShare) -> Result<Self, SpdzKernelError> {
        if a.party_id != a_sq.party_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        if a.shard_id != a_sq.shard_id || a.epoch_id != a_sq.epoch_id {
            return Err(SpdzKernelError::EpochOrShardMismatch);
        }
        Ok(Self { a, a_sq })
    }

    #[inline(always)]
    pub const fn party_id(&self) -> u16 {
        self.a.party_id
    }

    #[inline(always)]
    pub const fn shard_id(&self) -> u16 {
        self.a.shard_id
    }

    #[inline(always)]
    pub const fn epoch_id(&self) -> u64 {
        self.a.epoch_id
    }

    /// Consume this square pair by value to compute `[x^2] = [a^2] + 2*d*[a] + d^2`.
    pub fn consume_square(self, d_open: PublicField, alpha_i: &SecretField) -> SpdzWireShare {
        let two_d = d_open.add(d_open);
        let d_sq = d_open.mul(d_open);
        let scaled = self.a.scale(two_d);
        let val = add_mod(self.a_sq.value.raw_internal(), scaled.value.raw_internal());
        let mac = add_mod(self.a_sq.mac.raw_internal(), scaled.mac.raw_internal());
        let base = SpdzWireShare {
            party_id: self.a.party_id,
            shard_id: self.a.shard_id,
            epoch_id: self.a.epoch_id,
            value: SecretField::reduce_from(val),
            mac: SecretField::reduce_from(mac),
        };
        base.add_const(d_sq, alpha_i)
    }
}

impl ZeroizeSlot for OneTimeBeaverSquare {
    fn zeroize_in_place(&mut self) {
        self.a.zeroize_in_place();
        self.a_sq.zeroize_in_place();
    }
}

impl Drop for OneTimeBeaverSquare {
    fn drop(&mut self) {
        self.zeroize_in_place();
    }
}

impl fmt::Debug for OneTimeBeaverSquare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OneTimeBeaverSquare")
            .field("party_id", &self.a.party_id)
            .field("shard_id", &self.a.shard_id)
            .field("epoch_id", &self.a.epoch_id)
            .field("shares", &"[REDACTED]")
            .finish()
    }
}

// ============================================================================
// Legacy-Compatible Stateless SPDZ Primitives (Upgraded to Volatile Zeroize)
// ============================================================================

/// Authenticated additive SPDZ share held by a single party `party_id` over `F_(2^127 - 1)`.
#[derive(Eq)]
pub struct SpdzShare {
    pub party_id: u16,
    pub value: u128,
    pub mac: u128,
}

impl PartialEq for SpdzShare {
    fn eq(&self, other: &Self) -> bool {
        let same_party = self.party_id == other.party_id;
        let same_val = ct_eq_u128(self.value, other.value);
        let same_mac = ct_eq_u128(self.mac, other.mac);
        same_party & same_val & same_mac
    }
}

impl SpdzShare {
    pub const fn new(party_id: u16, value: u128, mac: u128) -> Result<Self, SpdzKernelError> {
        if !is_canonical(value) || !is_canonical(mac) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        Ok(Self {
            party_id,
            value,
            mac,
        })
    }

    #[inline]
    pub const fn duplicate(&self) -> Self {
        Self {
            party_id: self.party_id,
            value: self.value,
            mac: self.mac,
        }
    }

    #[inline(never)]
    pub fn scrub(&mut self) {
        volatile_zero_u128(&mut self.value);
        volatile_zero_u128(&mut self.mac);
    }
}

impl Clone for SpdzShare {
    fn clone(&self) -> Self {
        self.duplicate()
    }
}

impl Drop for SpdzShare {
    fn drop(&mut self) {
        self.scrub();
    }
}

impl fmt::Debug for SpdzShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzShare")
            .field("party_id", &self.party_id)
            .field("value", &"[REDACTED]")
            .field("mac", &"[REDACTED]")
            .finish()
    }
}

/// Move-only single-use authenticated SPDZ Beaver multiplication triple `([a], [b], [c])`.
pub struct SpdzBeaverTriple {
    a: SpdzShare,
    b: SpdzShare,
    c: SpdzShare,
}

impl SpdzBeaverTriple {
    pub fn new(a: SpdzShare, b: SpdzShare, c: SpdzShare) -> Result<Self, SpdzKernelError> {
        if a.party_id != b.party_id || a.party_id != c.party_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        if !is_canonical(a.value)
            || !is_canonical(a.mac)
            || !is_canonical(b.value)
            || !is_canonical(b.mac)
            || !is_canonical(c.value)
            || !is_canonical(c.mac)
        {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        Ok(Self { a, b, c })
    }

    #[inline]
    pub const fn party_id(&self) -> u16 {
        self.a.party_id
    }
}

impl fmt::Debug for SpdzBeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzBeaverTriple")
            .field("party_id", &self.a.party_id)
            .field("shares", &"[REDACTED]")
            .finish()
    }
}

/// Move-only single-use authenticated SPDZ Beaver square pair `([a], [a^2])`.
pub struct SpdzBeaverSquare {
    a: SpdzShare,
    a_sq: SpdzShare,
}

impl SpdzBeaverSquare {
    pub fn new(a: SpdzShare, a_sq: SpdzShare) -> Result<Self, SpdzKernelError> {
        if a.party_id != a_sq.party_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        if !is_canonical(a.value)
            || !is_canonical(a.mac)
            || !is_canonical(a_sq.value)
            || !is_canonical(a_sq.mac)
        {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        Ok(Self { a, a_sq })
    }

    #[inline]
    pub const fn party_id(&self) -> u16 {
        self.a.party_id
    }
}

impl fmt::Debug for SpdzBeaverSquare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzBeaverSquare")
            .field("party_id", &self.a.party_id)
            .field("shares", &"[REDACTED]")
            .finish()
    }
}

/// Pairwise BDOZ information-theoretic MAC tag (`tag = k * x_i + s mod PRIME_P`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PairwiseItMac {
    pub sender_id: u16,
    pub verifier_id: u16,
    pub tag: u128,
}

/// Move-only single-use pairwise BDOZ IT-MAC key `(k, s)`.
pub struct PairwiseItMacKey {
    pub sender_id: u16,
    pub verifier_id: u16,
    k: u128,
    s: u128,
}

impl PairwiseItMacKey {
    pub const fn new(
        sender_id: u16,
        verifier_id: u16,
        k: u128,
        s: u128,
    ) -> Result<Self, SpdzKernelError> {
        if k == 0 {
            return Err(SpdzKernelError::ZeroScalar);
        }
        if !is_canonical(k) || !is_canonical(s) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        Ok(Self {
            sender_id,
            verifier_id,
            k,
            s,
        })
    }

    pub fn authenticate(self, x_i: u128) -> Result<PairwiseItMac, SpdzKernelError> {
        if !is_canonical(x_i) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        let tag = add_mod(mul_mod(self.k, x_i), self.s);
        Ok(PairwiseItMac {
            sender_id: self.sender_id,
            verifier_id: self.verifier_id,
            tag,
        })
    }

    pub fn verify(self, x_i: u128, mac: &PairwiseItMac) -> Result<(), SpdzKernelError> {
        if !is_canonical(x_i) || !is_canonical(mac.tag) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        if mac.sender_id != self.sender_id || mac.verifier_id != self.verifier_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        let expected = add_mod(mul_mod(self.k, x_i), self.s);
        if ct_eq_u128(expected, mac.tag) {
            Ok(())
        } else {
            Err(SpdzKernelError::PairwiseMacFailed {
                culprit: self.sender_id,
            })
        }
    }
}

impl Drop for PairwiseItMacKey {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.k);
        volatile_zero_u128(&mut self.s);
    }
}

impl fmt::Debug for PairwiseItMacKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PairwiseItMacKey")
            .field("sender_id", &self.sender_id)
            .field("verifier_id", &self.verifier_id)
            .field("k", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

pub fn spdz_add(x: &SpdzShare, y: &SpdzShare) -> Result<SpdzShare, SpdzKernelError> {
    if x.party_id != y.party_id {
        return Err(SpdzKernelError::PartyMismatch);
    }
    if !is_canonical(x.value)
        || !is_canonical(x.mac)
        || !is_canonical(y.value)
        || !is_canonical(y.mac)
    {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    Ok(SpdzShare {
        party_id: x.party_id,
        value: add_mod(x.value, y.value),
        mac: add_mod(x.mac, y.mac),
    })
}

pub fn spdz_sub(x: &SpdzShare, y: &SpdzShare) -> Result<SpdzShare, SpdzKernelError> {
    if x.party_id != y.party_id {
        return Err(SpdzKernelError::PartyMismatch);
    }
    if !is_canonical(x.value)
        || !is_canonical(x.mac)
        || !is_canonical(y.value)
        || !is_canonical(y.mac)
    {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    Ok(SpdzShare {
        party_id: x.party_id,
        value: sub_mod(x.value, y.value),
        mac: sub_mod(x.mac, y.mac),
    })
}

pub fn spdz_scale(x: &SpdzShare, scalar: u128) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(x.value) || !is_canonical(x.mac) || !is_canonical(scalar) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    Ok(SpdzShare {
        party_id: x.party_id,
        value: mul_mod(x.value, scalar),
        mac: mul_mod(x.mac, scalar),
    })
}

pub fn spdz_add_const(
    x: &SpdzShare,
    constant: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(x.value)
        || !is_canonical(x.mac)
        || !is_canonical(constant)
        || !is_canonical(alpha_i)
    {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let value = if x.party_id == 0 {
        add_mod(x.value, constant)
    } else {
        x.value
    };
    let mac = add_mod(x.mac, mul_mod(alpha_i, constant));
    Ok(SpdzShare {
        party_id: x.party_id,
        value,
        mac,
    })
}

pub fn spdz_sub_const(
    x: &SpdzShare,
    constant: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(constant) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let neg_c = sub_mod(0, constant);
    spdz_add_const(x, neg_c, alpha_i)
}

pub fn spdz_beaver_mul(
    triple: SpdzBeaverTriple,
    d_open: u128,
    e_open: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(d_open) || !is_canonical(e_open) || !is_canonical(alpha_i) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let de = mul_mod(d_open, e_open);
    let d_b = spdz_scale(&triple.b, d_open)?;
    let e_a = spdz_scale(&triple.a, e_open)?;
    let sum1 = spdz_add(&triple.c, &d_b)?;
    let sum2 = spdz_add(&sum1, &e_a)?;
    spdz_add_const(&sum2, de, alpha_i)
}

pub fn spdz_beaver_square(
    square: SpdzBeaverSquare,
    d_open: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(d_open) || !is_canonical(alpha_i) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let two_d = add_mod(d_open, d_open);
    let d_sq = mul_mod(d_open, d_open);
    let scaled_a = spdz_scale(&square.a, two_d)?;
    let sum = spdz_add(&square.a_sq, &scaled_a)?;
    spdz_add_const(&sum, d_sq, alpha_i)
}

pub fn spdz_assert_bool(
    bit_share: &SpdzShare,
    square: SpdzBeaverSquare,
    d_open: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if bit_share.party_id != square.a.party_id {
        return Err(SpdzKernelError::PartyMismatch);
    }
    let b_sq = spdz_beaver_square(square, d_open, alpha_i)?;
    spdz_sub(&b_sq, bit_share)
}

/// Compute party `i`'s SPDZ MAC check residual:
/// `sigma_i = mac_share - alpha_i * opened_val (mod PRIME_P)`.
pub const fn spdz_mac_residual(
    mac_share: u128,
    alpha_i: u128,
    opened_val: u128,
) -> Result<u128, SpdzKernelError> {
    if !is_canonical(mac_share) || !is_canonical(alpha_i) || !is_canonical(opened_val) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    Ok(sub_mod(mac_share, mul_mod(alpha_i, opened_val)))
}

pub fn verify_mac_residuals_sum_zero(residuals: &[u128]) -> Result<(), SpdzKernelError> {
    if residuals.is_empty() {
        return Err(SpdzKernelError::EmptyResiduals);
    }
    let mut sum = 0u128;
    let mut i = 0usize;
    while i < residuals.len() {
        if !is_canonical(residuals[i]) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        sum = add_mod(sum, residuals[i]);
        i += 1;
    }
    if ct_eq_u128(sum, 0) {
        Ok(())
    } else {
        Err(SpdzKernelError::MacCheckFailed)
    }
}

#[allow(clippy::too_many_arguments)]
pub fn spdz_sacrifice_residual_share(
    primary_c: &SpdzShare,
    sac: SpdzBeaverTriple,
    t_chal: u128,
    rho_open: u128,
    sigma_open: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if t_chal == 0 {
        return Err(SpdzKernelError::ZeroScalar);
    }
    if !is_canonical(t_chal)
        || !is_canonical(rho_open)
        || !is_canonical(sigma_open)
        || !is_canonical(alpha_i)
    {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let tc = spdz_scale(primary_c, t_chal)?;
    let d1 = spdz_sub(&tc, &sac.c)?;
    let sig_a = spdz_scale(&sac.a, sigma_open)?;
    let d2 = spdz_sub(&d1, &sig_a)?;
    let rho_b = spdz_scale(&sac.b, rho_open)?;
    let d3 = spdz_sub(&d2, &rho_b)?;
    let rho_sig = mul_mod(rho_open, sigma_open);
    spdz_sub_const(&d3, rho_sig, alpha_i)
}

pub fn verify_sacrifice_openings(
    z_open: u128,
    z_mac_residuals: &[u128],
) -> Result<(), SpdzKernelError> {
    if !is_canonical(z_open) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    verify_mac_residuals_sum_zero(z_mac_residuals)?;
    if !ct_eq_u128(z_open, 0) {
        return Err(SpdzKernelError::SacrificeFailed);
    }
    Ok(())
}

pub fn spdz_sacrifice_check(
    t1: &SpdzBeaverTriple,
    t2: SpdzBeaverTriple,
    t_challenge: u128,
    rho_open: u128,
    sigma_open: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if t1.a.party_id != t2.a.party_id {
        return Err(SpdzKernelError::PartyMismatch);
    }
    spdz_sacrifice_residual_share(&t1.c, t2, t_challenge, rho_open, sigma_open, alpha_i)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_epoch_taint_latch_happy_path_and_taint_on_failure() {
        let latch = EpochTaintLatch::new(3, 42);
        assert!(!latch.is_tainted());
        assert!(latch.ensure_share_untainted().is_ok());

        // Successful opening disarms DropBomb and returns to IDLE.
        let r0 = SecretField::new(100).unwrap();
        let r1 = SecretField::new(sub_mod(0, 100)).unwrap();
        let opened = latch
            .with_exclusive_opening(|tok| {
                assert_eq!(tok.shard_id(), 3);
                assert_eq!(tok.epoch_id(), 42);
                assert_eq!(tok.opening_seq(), 1);
                let receipt = verify_mac_residuals_with_token(tok, &[r0.duplicate(), r1.duplicate()])?;
                Ok::<_, SpdzKernelError>((777u64, receipt))
            })
            .unwrap();
        assert_eq!(opened, 777);
        assert!(!latch.is_tainted());

        // Second opening increments opening_seq monotonically.
        let seq2 = latch
            .with_exclusive_opening(|tok| {
                let s = tok.opening_seq();
                let receipt = verify_mac_residuals_with_token(tok, &[SecretField::ZERO])?;
                Ok::<_, SpdzKernelError>((s, receipt))
            })
            .unwrap();
        assert_eq!(seq2, 2);

        // Failed MAC check inside opening unconditionally trips absorbing TAINTED via DropBomb.
        let bad_res = latch.with_exclusive_opening(|tok| {
            let receipt = verify_mac_residuals_with_token(tok, &[SecretField::ONE])?;
            Ok::<_, SpdzKernelError>(((), receipt))
        });
        assert_eq!(bad_res, Err(SpdzOpeningError::Inner(SpdzKernelError::MacCheckFailed)));
        assert!(latch.is_tainted());
        assert!(matches!(
            latch.ensure_share_untainted(),
            Err(SpdzKernelError::EpochTainted { shard_id: 3, epoch_id: 42 })
        ));
    }

    #[test]
    fn test_wire_share_fanout_and_one_time_beaver_triple() {
        let latch = EpochTaintLatch::new(1, 9);
        let tok = latch.acquire_share_token().unwrap();
        let alpha_0 = SecretField::new(17).unwrap();
        let alpha_1 = SecretField::new(23).unwrap();
        let alpha = PublicField::from_u64(40);

        // Secret x=5, y=7, a=3, b=4, c=12
        let a0 = SpdzWireShare::new(0, 1, 9, SecretField::new(1).unwrap(), SecretField::new(50).unwrap());
        let a1 = SpdzWireShare::new(
            1,
            1,
            9,
            SecretField::new(2).unwrap(),
            SecretField::new(sub_mod(mul_mod(alpha.as_u128(), 3), 50)).unwrap(),
        );
        let b0 = SpdzWireShare::new(0, 1, 9, SecretField::new(3).unwrap(), SecretField::new(70).unwrap());
        let b1 = SpdzWireShare::new(
            1,
            1,
            9,
            SecretField::new(1).unwrap(),
            SecretField::new(sub_mod(mul_mod(alpha.as_u128(), 4), 70)).unwrap(),
        );
        let c0 = SpdzWireShare::new(0, 1, 9, SecretField::new(5).unwrap(), SecretField::new(100).unwrap());
        let c1 = SpdzWireShare::new(
            1,
            1,
            9,
            SecretField::new(7).unwrap(),
            SecretField::new(sub_mod(mul_mod(alpha.as_u128(), 12), 100)).unwrap(),
        );

        let _copy = a0.fanout(&tok).unwrap();
        let t0 = OneTimeBeaverTriple::new(a0, b0, c0).unwrap();
        let t1 = OneTimeBeaverTriple::new(a1, b1, c1).unwrap();

        let d = PublicField::from_u64(2); // x - a = 5 - 3
        let e = PublicField::from_u64(3); // y - b = 7 - 4
        let xy0 = t0.consume_mul(d, e, &alpha_0);
        let xy1 = t1.consume_mul(d, e, &alpha_1);

        let opened = latch
            .with_exclusive_opening(|otok| {
                let s0 = xy0.value_share_for_opening(otok)?;
                let s1 = xy1.value_share_for_opening(otok)?;
                let opened = s0.add(s1);
                let res0 = xy0.mac_residual(opened, &alpha_0);
                let res1 = xy1.mac_residual(opened, &alpha_1);
                let receipt = verify_mac_residuals_with_token(otok, &[res0, res1])?;
                Ok::<_, SpdzKernelError>((opened, receipt))
            })
            .unwrap();
        assert_eq!(opened, PublicField::from_u64(35));

        // MED-03: Mismatched (shard_id, epoch_id) latch rejects value_share_for_opening!
        let wrong_latch = EpochTaintLatch::new(1, 10);
        let wrong_open = wrong_latch.with_exclusive_opening(|otok| {
            let v = xy0.value_share_for_opening(otok)?;
            let receipt = verify_mac_residuals_with_token(otok, &[SecretField::ZERO])?;
            Ok::<_, SpdzKernelError>((v, receipt))
        });
        assert_eq!(
            wrong_open,
            Err(SpdzOpeningError::Inner(SpdzKernelError::EpochOrShardMismatch))
        );

        // MED-03: Pre-acquired EpochShareToken MUST fail fanout immediately after latch.taint()!
        latch.taint();
        assert!(matches!(
            xy0.fanout(&tok),
            Err(SpdzKernelError::EpochTainted {
                shard_id: 1,
                epoch_id: 9,
            })
        ));
    }

    #[test]
    fn test_epoch_taint_latch_concurrent_taint_is_never_clobbered() {
        extern crate std;
        use std::sync::{Arc, Barrier};
        use std::thread;

        let latch = Arc::new(EpochTaintLatch::new(7, 99));
        let entered = Arc::new(Barrier::new(2));
        let tainted = Arc::new(Barrier::new(2));

        let latch_b = Arc::clone(&latch);
        let entered_b = Arc::clone(&entered);
        let tainted_b = Arc::clone(&tainted);
        let t_b = thread::spawn(move || {
            entered_b.wait();
            latch_b.taint();
            tainted_b.wait();
        });

        let res = latch.with_exclusive_opening(|tok| {
            entered.wait();
            tainted.wait();
            let receipt = verify_mac_residuals_with_token(tok, &[SecretField::ZERO])?;
            Ok::<_, SpdzKernelError>((123u64, receipt))
        });

        t_b.join().unwrap();
        assert_eq!(
            res,
            Err(SpdzOpeningError::EpochTainted {
                shard_id: 7,
                epoch_id: 99,
            })
        );
        assert!(latch.is_tainted());
        assert_eq!(
            latch.ensure_share_untainted(),
            Err(SpdzKernelError::EpochTainted {
                shard_id: 7,
                epoch_id: 99,
            })
        );
    }
}
