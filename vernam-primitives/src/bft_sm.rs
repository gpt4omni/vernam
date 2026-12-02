//! Pure deterministic BFT quorum intersection, equivocation detection, and monotonic
//! height/view lock state machine (`#![no_std]`, `#![forbid(unsafe_code)]`, panic-free).

use crate::field::ct_eq_16;

/// Minimum BFT committee size (`3f + 1` with `f >= 1`).
pub const MIN_BFT_COMMITTEE_SIZE: usize = 4;

/// BFT committee parameters `(N, f, t)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BftParams {
    pub committee_size: usize,
    pub max_faults: usize,
    pub threshold: usize,
}

impl BftParams {
    /// Validate that `(committee_size, max_faults, threshold)` satisfies all BFT safety and
    /// quorum-intersection invariants (`N >= 4`, `f >= 1`, `f == (N - 1) / 3`, `N >= 3f + 1`,
    /// `t >= 2f + 1`, `t > N / 2`, `t <= N - f`, `2t >= N + f + 1`).
    pub const fn is_valid(&self) -> bool {
        if self.committee_size < MIN_BFT_COMMITTEE_SIZE {
            return false;
        }
        let expected_faults = (self.committee_size - 1) / 3;
        if self.max_faults < 1 || self.max_faults != expected_faults {
            return false;
        }
        let n = self.committee_size as u128;
        let f = self.max_faults as u128;
        let t = self.threshold as u128;
        if n < 3 * f + 1 {
            return false;
        }
        if t < 2 * f + 1 || t <= n / 2 || t > n - f {
            return false;
        }
        2 * t >= n + f + 1
    }
}

/// Errors produced by the deterministic BFT state machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BftSmError {
    InvalidCommitteeSize,
    QuorumNotMet,
    InvalidHeightTransition,
    ViewRegression,
    ConflictingLockAtSameView,
    NotLocked,
    LockTagMismatch,
}

/// Compute BFT-safe parameters for any `committee_size >= 4`:
/// - `f = (N - 1) / 3`
/// - `t = ((N + f) / 2) + 1`
pub const fn compute_bft_params(committee_size: usize) -> Result<BftParams, BftSmError> {
    if committee_size < MIN_BFT_COMMITTEE_SIZE {
        return Err(BftSmError::InvalidCommitteeSize);
    }
    let max_faults = (committee_size - 1) / 3;
    let threshold_u128 = ((committee_size as u128) + (max_faults as u128)) / 2 + 1;
    if threshold_u128 > usize::MAX as u128 {
        return Err(BftSmError::InvalidCommitteeSize);
    }
    let threshold = threshold_u128 as usize;
    Ok(BftParams {
        committee_size,
        max_faults,
        threshold,
    })
}

/// Verify that two quorums of sizes `q1` and `q2` within `params` must intersect in at least
/// `f + 1` validators (guaranteeing at least 1 honest overlapping validator).
pub const fn quorums_intersect_honestly(params: BftParams, q1: usize, q2: usize) -> bool {
    if !params.is_valid() {
        return false;
    }
    if q1 < params.threshold
        || q2 < params.threshold
        || q1 > params.committee_size
        || q2 > params.committee_size
    {
        return false;
    }
    let overlap_min = (q1 as u128) + (q2 as u128);
    let required = (params.committee_size as u128) + (params.max_faults as u128) + 1;
    overlap_min >= required
}

/// A single BFT consensus vote record for equivocation checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VoteRecord {
    pub validator_id: u64,
    pub height: u64,
    pub view: u64,
    pub block_tag: [u8; 16],
}

/// Returns `true` iff `a` and `b` prove Byzantine equivocation (same validator signed two
/// distinct block tags for the exact same `(height, view)`).
pub fn detect_equivocation(a: &VoteRecord, b: &VoteRecord) -> bool {
    a.validator_id == b.validator_id
        && a.height == b.height
        && a.view == b.view
        && !ct_eq_16(&a.block_tag, &b.block_tag)
}

/// Monotonic BFT height/view lock & commit state machine for a single honest validator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LockState {
    pub committed_height: u64,
    pub committed_tag: [u8; 16],
    pub has_lock: bool,
    pub locked_height: u64,
    pub locked_view: u64,
    pub locked_tag: [u8; 16],
}

impl LockState {
    /// Genesis lock state at height 0.
    pub const fn genesis() -> Self {
        Self {
            committed_height: 0,
            committed_tag: [0u8; 16],
            has_lock: false,
            locked_height: 0,
            locked_view: 0,
            locked_tag: [0u8; 16],
        }
    }

    /// Monotonically acquire or upgrade a Prepare QC lock for `(height, view, tag)`.
    pub fn try_lock(
        &mut self,
        height: u64,
        view: u64,
        tag: [u8; 16],
        vote_count: usize,
        params: BftParams,
    ) -> Result<(), BftSmError> {
        if !params.is_valid() {
            return Err(BftSmError::InvalidCommitteeSize);
        }
        if vote_count < params.threshold || vote_count > params.committee_size {
            return Err(BftSmError::QuorumNotMet);
        }
        let next_height = self
            .committed_height
            .checked_add(1)
            .ok_or(BftSmError::InvalidHeightTransition)?;
        if height != next_height {
            return Err(BftSmError::InvalidHeightTransition);
        }
        if self.has_lock {
            if view < self.locked_view {
                return Err(BftSmError::ViewRegression);
            }
            if view == self.locked_view && !ct_eq_16(&self.locked_tag, &tag) {
                return Err(BftSmError::ConflictingLockAtSameView);
            }
        }
        self.has_lock = true;
        self.locked_height = height;
        self.locked_view = view;
        self.locked_tag = tag;
        Ok(())
    }

    /// Finalize a locked block upon observing a Commit QC (`vote_count >= params.threshold`).
    pub fn try_commit(
        &mut self,
        height: u64,
        view: u64,
        tag: [u8; 16],
        vote_count: usize,
        params: BftParams,
    ) -> Result<(), BftSmError> {
        if !params.is_valid() {
            return Err(BftSmError::InvalidCommitteeSize);
        }
        if vote_count < params.threshold || vote_count > params.committee_size {
            return Err(BftSmError::QuorumNotMet);
        }
        if !self.has_lock {
            return Err(BftSmError::NotLocked);
        }
        let expected_height = self
            .committed_height
            .checked_add(1)
            .ok_or(BftSmError::InvalidHeightTransition)?;
        if height != expected_height || height != self.locked_height {
            return Err(BftSmError::InvalidHeightTransition);
        }
        if view < self.locked_view {
            return Err(BftSmError::ViewRegression);
        }
        if !ct_eq_16(&self.locked_tag, &tag) {
            return Err(BftSmError::LockTagMismatch);
        }
        self.committed_height = height;
        self.committed_tag = tag;
        self.has_lock = false;
        self.locked_height = 0;
        self.locked_view = 0;
        self.locked_tag = [0u8; 16];
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bft_params_and_lock_sm() {
        assert_eq!(compute_bft_params(3), Err(BftSmError::InvalidCommitteeSize));
        let p4 = compute_bft_params(4).unwrap();
        assert!(quorums_intersect_honestly(p4, p4.threshold, p4.threshold));
        let mut sm = LockState::genesis();
        sm.try_lock(1, 1, [1u8; 16], 3, p4).unwrap();
        sm.try_commit(1, 1, [1u8; 16], 3, p4).unwrap();
        assert_eq!(sm.committed_height, 1);
    }
}
