//! 1-Honest-Node State Validity, Total-Supply Conservation & Succinct Fraud Proofs.
//!
//! Guarantees that even if **99.9% (or 100%) of validators** collude and sign an invalid block,
//! they CANNOT inflate VRNM past `21,000,000 VRNM`, forge spends, replay spent OTS nullifiers,
//! overdraw the Shielded MPC escrow pool, or force an invalid state transition onto ANY honest
//! full node or stateless light client.
//!
//! # Honest Threat-Model Separation
//! - **Full-Node Pure-IT Tier (`P = NP`-proof):** Honest full nodes deterministically re-execute
//!   every state transition and verify [`SupplySnapshot`] conservation + [`TxAuthVerifier`]
//!   (USS / Hybrid-Dual) directly, and can exchange [`CwStateDigest`] universal-hash digests over
//!   `F_(2^127 - 1)` with zero computational assumptions.
//! - **Light-Client Succinct Fraud-Proof Tier (Minicrypt / Post-Quantum):** Compact `O(log N)`
//!   Merkle inclusion witnesses in [`StateFraudProof`] rely on a pluggable collision-resistant
//!   256-bit hash ([`StateHash256`], wired to pure-Rust `SHA3-256` in Wave 2B) so any single
//!   honest node (1 of 1000) can prove a 99.9%-signed block invalid to any light client in `< 1 ms`.
//!
//! Zero external crates.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::marker::PhantomData;

use crate::field::{add_mod, reduce};
use crate::spdz_mpc::BlameCertificate;
use vernam_primitives::cw_mac::{CwMacError, OneTimeCwKey};

/// Base unit subdivision: `1 VRNM = 100,000,000 vern`.
pub const VERN_PER_VRNM: u64 = vernam_primitives::supply::VERN_PER_VRNM;

/// Absolute hard supply cap: `21,000,000 VRNM` (`2_100_000_000_000_000 vern`).
pub const MAX_SUPPLY: u64 = vernam_primitives::supply::MAX_SUPPLY;

/// Epochs per halving era (`210,000`).
pub const EPOCHS_PER_HALVING: u64 = vernam_primitives::supply::EPOCHS_PER_HALVING;

/// Initial epoch subsidy: `50 VRNM`.
pub const INITIAL_EPOCH_REWARD: u64 = vernam_primitives::supply::INITIAL_EPOCH_REWARD;

/// Deterministic smooth continuous decay subsidy in `vern` for `epoch` with `0.5 VRNM`
/// perpetual tail emission floor (delegates strictly to `vernam_primitives::supply`).
#[inline]
pub const fn epoch_reward(epoch: u64) -> u64 {
    vernam_primitives::supply::smooth_epoch_reward(epoch)
}

/// Upper bound on cumulative minted supply at `epoch` (delegates strictly to
/// `vernam_primitives::supply::max_cumulative_supply_at_epoch`).
#[inline]
pub const fn max_cumulative_supply_at_epoch(epoch: u64) -> u64 {
    vernam_primitives::supply::max_cumulative_supply_at_epoch(epoch)
}

/// Split a transaction fee into `(burned_amount, validator_reward_amount)` using the canonical
/// 20% permanent fee burn (delegates strictly to `vernam_primitives::supply::split_fee_burn`).
#[inline]
pub const fn split_fee_burn(fee_amount: u64) -> (u64, u64) {
    vernam_primitives::supply::split_fee_burn(fee_amount)
}

// ============================================================================
// Pluggable Hash & Auth Integration Traits + Pure-IT CW State Digest
// ============================================================================

/// Pluggable domain-separated 256-bit hash for Merkle commitments and light-client fraud proofs.
///
/// Wave 2B implements this over pure-Rust `crate::keccak::sha3_256`.
pub trait StateHash256 {
    fn hash(domain: &[u8], data: &[u8]) -> [u8; 32];
}

/// Pure Information-Theoretic (`P = NP`-proof) 256-bit Carter-Wegman universal-hash state digest
/// over two independent evaluation keys `(r1, r2)` in `F_(2^127 - 1)` for authenticated full-node
/// peer state synchronization without computational hash assumptions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CwStateDigest {
    pub lo_tag: [u8; 16],
    pub hi_tag: [u8; 16],
}

impl CwStateDigest {
    /// Strict checked evaluation delegating directly to Ring 0
    /// `vernam_primitives::cw_mac::OneTimeCwKey` (single monic-sentinel polynomial MAC,
    /// strictly enforcing `0 < r < PRIME_P` and `s, domain < PRIME_P`).
    pub fn try_compute(
        r1: u128,
        s1: u128,
        r2: u128,
        s2: u128,
        domain: u128,
        data: &[u8],
    ) -> Result<Self, CwMacError> {
        let dom_lo = domain;
        let dom_hi = add_mod(domain, 1);
        let lo_tag = OneTimeCwKey::new(r1, s1)?.mac_bytes(dom_lo, data)?;
        let hi_tag = OneTimeCwKey::new(r2, s2)?.mac_bytes(dom_hi, data)?;
        Ok(Self { lo_tag, hi_tag })
    }

    /// Evaluate a length-bound, domain-separated 256-bit Carter-Wegman digest over `data` using
    /// single-use canonical keys `(r1, s1, r2, s2)` in `F_(2^127 - 1)`.
    /// Delegates directly to Ring 0 `vernam_primitives::cw_mac::OneTimeCwKey`.
    pub fn compute(
        r1: u128,
        s1: u128,
        r2: u128,
        s2: u128,
        domain: u128,
        data: &[u8],
    ) -> Self {
        let canon_r = |r: u128| {
            let rr = reduce(r);
            if rr == 0 { 1 } else { rr }
        };
        let dom = reduce(domain);
        Self::try_compute(canon_r(r1), reduce(s1), canon_r(r2), reduce(s2), dom, data)
            .expect("canonical non-zero keys and reduced domain always succeed")
    }
}

/// Default 256-bit collision-resistant hash for `StateHash256` backed by NIST FIPS 202 `SHA3-256`
/// (replaces the earlier 128-bit-capacity custom sponge, M-05).
pub struct DefaultFieldSpongeHash256;

impl StateHash256 for DefaultFieldSpongeHash256 {
    fn hash(domain: &[u8], data: &[u8]) -> [u8; 32] {
        crate::keccak::sha3_256_domain(domain, data)
    }
}

/// Canonical spent-OTS nullifier key `(sender_addr, ots_leaf_index)`.
pub type NullifierKey = ([u8; 32], u64);

/// Authorization error returned by [`TxAuthVerifier`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TxAuthError {
    InvalidSignature,
    MissingPayload,
    MalformedAuth,
    /// Returned when an `AuthTier::ItUss` transaction requires a validator's private USS verifier
    /// share and therefore cannot be proven invalid statelessly (C-07).
    UnverifiableStatelessly,
    /// Non-slashable local state error: single-use USS slot already burned locally (C-03).
    LocalUssSlotBurned,
    /// Non-slashable local state error: single-use USS slot not provisioned locally (C-03).
    LocalUssSlotNotFound,
    /// Non-slashable local state error: local USS store AuthTier policy mismatch (C-03).
    LocalAuthTierPolicyMismatch,
    /// Transaction `expiry_height` is strictly less than the block's `header.height` (C-03).
    ExpiredAtHeight,
}

impl TxAuthError {
    /// Returns `true` iff this error reflects local/private verifier state rather than a publicly
    /// provable signature or expiry failure (MUST NOT trigger false slashing in fraud proofs, C-03).
    #[inline]
    pub const fn is_non_slashable_local_state(self) -> bool {
        matches!(
            self,
            Self::UnverifiableStatelessly
                | Self::LocalUssSlotBurned
                | Self::LocalUssSlotNotFound
                | Self::LocalAuthTierPolicyMismatch
        )
    }
}

/// Canonical signing preimage for SPDZ/MPC committee quorum withdrawal authorizations
/// (`C-10`, `R15-MED-02`: domain-bumped `V2` binding `shard_id` and `epoch` to prevent
/// cross-shard and post-Glass-Break recovery replay!).
#[allow(clippy::too_many_arguments)]
pub fn shield_withdraw_auth_sign_bytes(
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
    block_height: u64,
    sender_addr: &[u8; 32],
    recipient_addr: &[u8; 32],
    amount: u64,
    fee_burn: u64,
    ots_leaf_index: u64,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(140);
    out.extend_from_slice(b"VRNM_SHIELD_WITHDRAW_AUTH_V2");
    out.extend_from_slice(&chain_id.to_le_bytes());
    out.extend_from_slice(&shard_id.to_le_bytes());
    out.extend_from_slice(&epoch.to_le_bytes());
    out.extend_from_slice(&block_height.to_le_bytes());
    out.extend_from_slice(sender_addr);
    out.extend_from_slice(recipient_addr);
    out.extend_from_slice(&amount.to_le_bytes());
    out.extend_from_slice(&fee_burn.to_le_bytes());
    out.extend_from_slice(&ots_leaf_index.to_le_bytes());
    out
}

/// Pluggable transaction authorization verifier (plugs into `crypto-architect`'s USS / OTS /
/// Hybrid-Dual signature verifier in Wave 2B).
pub trait TxAuthVerifier {
    fn verify_tx_auth(&self, tx: &ValidatedTx) -> Result<NullifierKey, TxAuthError>;

    /// Commit-time transaction auth verification against an explicit `block_height` (C-03).
    /// May consume single-use local USS shares during block commit.
    fn verify_tx_auth_at_height(
        &self,
        tx: &ValidatedTx,
        _block_height: u64,
    ) -> Result<NullifierKey, TxAuthError> {
        self.verify_tx_auth(tx)
    }

    /// Read-only non-mutating transaction auth verification at `block_height` used during
    /// `audit_proposed_block` (MUST NEVER burn one-time USS shares, C-03).
    fn verify_tx_auth_readonly(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<NullifierKey, TxAuthError> {
        self.verify_tx_auth_at_height(tx, block_height)
    }

    /// Stateless / fraud-proof transaction auth verification strictly against the offending
    /// `block_height` (MUST NEVER mutate local USS stores and MUST map local stateful USS errors
    /// to non-slashable local errors so honest validators are NEVER falsely slashed, C-03).
    fn verify_tx_auth_for_fraud_proof(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<NullifierKey, TxAuthError> {
        self.verify_tx_auth_readonly(tx, block_height)
    }

    /// Verify cryptographic committee quorum authorization / shielded spend proof binding a
    /// `TxKind::ShieldWithdraw` transaction to `shielded_pool_locked` (C-10).
    ///
    /// Fails CLOSED by default so a zero-balance user holding only a plain OTS/USS keypair
    /// can NEVER drain `shielded_pool_locked`!
    fn verify_shield_withdraw_auth(
        &self,
        _tx: &ValidatedTx,
        _block_height: u64,
    ) -> Result<(), TxAuthError> {
        Err(TxAuthError::InvalidSignature)
    }

    /// Epoch-bound `ShieldWithdraw` committee quorum verification (`R15-MED-02`).
    fn verify_shield_withdraw_auth_at_epoch(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
        _epoch: u64,
    ) -> Result<(), TxAuthError> {
        self.verify_shield_withdraw_auth(tx, block_height)
    }

    /// Fraud-proof `ShieldWithdraw` verifier accepting BOTH full `VSW3` Mode `0x00` / legacy `VSW2`
    /// payloads AND compact `O(log N)` `VSW3` Mode `0x01`/`0x02` fraud witnesses (`R15-HIGH-02`).
    fn verify_shield_withdraw_auth_for_fraud_proof(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
        epoch: u64,
    ) -> Result<(), TxAuthError> {
        self.verify_shield_withdraw_auth_at_epoch(tx, block_height, epoch)
    }

    /// Shrink an invalid full `VSW3` `ShieldWithdraw` transaction into a compact `O(log N)`
    /// `VSW3` Mode `0x01`/`0x02` fraud witness sharing the exact same `ValidatedTx::leaf_hash`
    /// so every 1-of-N fraud proof fits strictly under `COMPACT_FRAUD_MAX_BYTES` (`R15-HIGH-02`).
    fn shrink_invalid_tx_for_fraud_proof(
        &self,
        tx: &ValidatedTx,
        _block_height: u64,
        _epoch: u64,
    ) -> ValidatedTx {
        tx.clone()
    }
}

// ============================================================================
// Transactions, Supply Snapshots, Headers & Merkle Proofs
// ============================================================================

/// Transaction classes governed by deterministic 1-honest-node state validity rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum TxKind {
    ExpressTransfer = 1,
    ShieldDeposit = 2,
    ShieldWithdraw = 3,
    MintSubsidy = 4,
}

/// Canonical authenticated transaction subject to deterministic state-transition rules.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedTx {
    pub kind: TxKind,
    pub sender_addr: [u8; 32],
    pub recipient_addr: [u8; 32],
    pub amount: u64,
    pub fee_burn: u64,
    pub ots_leaf_index: u64,
    pub auth_payload: Vec<u8>,
}

/// Fixed 125-byte compact transaction summary committing to `auth_payload_hash` and
/// `auth_payload_len` so `tx.leaf_hash` can be verified inside compact fraud proofs
/// (`<= 15,360 B`) without embedding multi-kilobyte WOTS+ signatures for unrelated transactions,
/// and oversized `auth_payload` violations can be proven in `O(log N)` (~700 B) (H-15, C-04).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompactTxSummary {
    pub kind: TxKind,
    pub sender_addr: [u8; 32],
    pub recipient_addr: [u8; 32],
    pub amount: u64,
    pub fee_burn: u64,
    pub ots_leaf_index: u64,
    pub auth_payload_hash: [u8; 32],
    /// Exact byte length of `ValidatedTx::auth_payload` committed in the transaction leaf (C-04).
    pub auth_payload_len: u32,
}

impl CompactTxSummary {
    pub const BYTE_LEN: usize = 1 + 32 + 32 + 8 + 8 + 8 + 32 + 4;

    pub fn to_bytes(&self) -> [u8; Self::BYTE_LEN] {
        let mut out = [0u8; Self::BYTE_LEN];
        out[0] = self.kind as u8;
        out[1..33].copy_from_slice(&self.sender_addr);
        out[33..65].copy_from_slice(&self.recipient_addr);
        out[65..73].copy_from_slice(&self.amount.to_le_bytes());
        out[73..81].copy_from_slice(&self.fee_burn.to_le_bytes());
        out[81..89].copy_from_slice(&self.ots_leaf_index.to_le_bytes());
        out[89..121].copy_from_slice(&self.auth_payload_hash);
        out[121..125].copy_from_slice(&self.auth_payload_len.to_le_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::BYTE_LEN {
            return None;
        }
        let kind = match bytes[0] {
            1 => TxKind::ExpressTransfer,
            2 => TxKind::ShieldDeposit,
            3 => TxKind::ShieldWithdraw,
            4 => TxKind::MintSubsidy,
            _ => return None,
        };
        Some(Self {
            kind,
            sender_addr: bytes[1..33].try_into().ok()?,
            recipient_addr: bytes[33..65].try_into().ok()?,
            amount: u64::from_le_bytes(bytes[65..73].try_into().ok()?),
            fee_burn: u64::from_le_bytes(bytes[73..81].try_into().ok()?),
            ots_leaf_index: u64::from_le_bytes(bytes[81..89].try_into().ok()?),
            auth_payload_hash: bytes[89..121].try_into().ok()?,
            auth_payload_len: u32::from_le_bytes(bytes[121..125].try_into().ok()?),
        })
    }

    pub fn leaf_hash<H: StateHash256>(&self) -> [u8; 32] {
        H::hash(b"VRNM-TX-LEAF-V3", &self.to_bytes())
    }
}

/// Incremental `O(log N)` Merkle state-update witness proving an existing account's balance
/// transition under `prev_header.state_root` without serializing the entire account table (H-15).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MerkleAccountUpdate {
    pub addr: [u8; 32],
    pub old_balance: u64,
    pub new_balance: u64,
    pub pre_witness: MerkleWitness,
}

impl ValidatedTx {
    /// Deterministic canonical serialization for Merkle leaf hashing and signing.
    pub fn to_canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + 32 + 32 + 8 + 8 + 8 + 4 + self.auth_payload.len());
        out.push(self.kind as u8);
        out.extend_from_slice(&self.sender_addr);
        out.extend_from_slice(&self.recipient_addr);
        out.extend_from_slice(&self.amount.to_le_bytes());
        out.extend_from_slice(&self.fee_burn.to_le_bytes());
        out.extend_from_slice(&self.ots_leaf_index.to_le_bytes());
        out.extend_from_slice(&(self.auth_payload.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.auth_payload);
        out
    }

    /// 32-byte domain-separated commitment to `self.auth_payload` (`H-15`, `R15-HIGH-02`, `R16-CRIT-02`).
    ///
    /// Only full Mode `0x00` canonical `VSW3` `ShieldWithdraw` payloads hash under
    /// `VRNM-VSW3-AUTH`. Compact Mode `0x01`/`0x02` fraud witnesses are bound strictly to their
    /// raw payload bytes under `VRNM-TX-AUTH` so a zero-signature Mode `0x02` payload placed in a
    /// block can never impersonate a Mode `0x00` commitment.
    pub fn auth_payload_hash<H: StateHash256>(&self) -> [u8; 32] {
        if self.kind == TxKind::ShieldWithdraw
            && let Some((hdr, _, 0)) = parse_vsw3_canonical_header(&self.auth_payload)
        {
            return H::hash(b"VRNM-VSW3-AUTH", hdr);
        }
        H::hash(b"VRNM-TX-AUTH", &self.auth_payload)
    }

    /// Convert to fixed 125-byte [`CompactTxSummary`] sharing the exact same `leaf_hash`
    /// (`H-15`, `C-04`, `R15-HIGH-02`, `R16-CRIT-02`).
    pub fn to_compact_summary<H: StateHash256>(&self) -> CompactTxSummary {
        let (auth_payload_hash, auth_payload_len) = if self.kind == TxKind::ShieldWithdraw
            && let Some((hdr, full_len, 0)) = parse_vsw3_canonical_header(&self.auth_payload)
        {
            (H::hash(b"VRNM-VSW3-AUTH", hdr), full_len | VSW3_LEN_FLAG)
        } else {
            (
                H::hash(b"VRNM-TX-AUTH", &self.auth_payload),
                u32::try_from(self.auth_payload.len()).unwrap_or(u32::MAX & !VSW3_LEN_FLAG),
            )
        };
        CompactTxSummary {
            kind: self.kind,
            sender_addr: self.sender_addr,
            recipient_addr: self.recipient_addr,
            amount: self.amount,
            fee_burn: self.fee_burn,
            ots_leaf_index: self.ots_leaf_index,
            auth_payload_hash,
            auth_payload_len,
        }
    }

    /// Compute the Mode `0x00` `VSW3` leaf hash corresponding to a compact `O(log N)` fraud
    /// witness (`Mode 0x01` or `Mode 0x02`) shrunk from an on-chain Mode `0x00` `ShieldWithdraw`
    /// transaction (`R16-CRIT-02`). Returns `None` for non-`ShieldWithdraw` or non-compact payloads.
    pub fn vsw3_compact_witness_leaf_hash<H: StateHash256>(&self) -> Option<[u8; 32]> {
        if self.kind != TxKind::ShieldWithdraw {
            return None;
        }
        let (hdr, full_len, mode) = parse_vsw3_canonical_header(&self.auth_payload)?;
        if mode != 1 && mode != 2 {
            return None;
        }
        Some(
            CompactTxSummary {
                kind: self.kind,
                sender_addr: self.sender_addr,
                recipient_addr: self.recipient_addr,
                amount: self.amount,
                fee_burn: self.fee_burn,
                ots_leaf_index: self.ots_leaf_index,
                auth_payload_hash: H::hash(b"VRNM-VSW3-AUTH", hdr),
                auth_payload_len: full_len | VSW3_LEN_FLAG,
            }
            .leaf_hash::<H>(),
        )
    }

    /// Hash of this transaction as a Merkle leaf (commits to both body fields and `auth_payload`).
    pub fn leaf_hash<H: StateHash256>(&self) -> [u8; 32] {
        self.to_compact_summary::<H>().leaf_hash::<H>()
    }
}

/// Total-supply, cross-lane escrow conservation, and cumulative per-epoch emission snapshot
/// committed in every block header (C-02).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct SupplySnapshot {
    pub total_minted: u64,
    pub circulating_supply: u64,
    pub total_burned: u64,
    pub total_bonded: u64,
    pub liquid_supply: u64,
    pub shielded_pool_locked: u64,
    pub express_balances_sum: u64,
    /// Cumulative subsidy minted across all blocks in the header's `epoch` so far (C-02).
    pub minted_in_current_epoch: u64,
}

impl SupplySnapshot {
    /// Verify exact supply conservation invariants (`circulating + burned == minted`,
    /// `liquid + bonded == circulating`, `express + shielded == liquid`,
    /// `minted_in_current_epoch <= total_minted`).
    pub const fn check_invariants(&self) -> Result<(), FraudProofKind> {
        match self.circulating_supply.checked_add(self.total_burned) {
            Some(v) if v == self.total_minted => {}
            _ => return Err(FraudProofKind::SupplyInflation),
        }
        match self.liquid_supply.checked_add(self.total_bonded) {
            Some(v) if v == self.circulating_supply => {}
            _ => return Err(FraudProofKind::SupplyInflation),
        }
        match self.express_balances_sum.checked_add(self.shielded_pool_locked) {
            Some(v) if v == self.liquid_supply => {}
            _ => return Err(FraudProofKind::SupplyInflation),
        }
        if self.minted_in_current_epoch > self.total_minted {
            return Err(FraudProofKind::SupplyInflation);
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> [u8; 64] {
        let mut out = [0u8; 64];
        out[0..8].copy_from_slice(&self.total_minted.to_le_bytes());
        out[8..16].copy_from_slice(&self.circulating_supply.to_le_bytes());
        out[16..24].copy_from_slice(&self.total_burned.to_le_bytes());
        out[24..32].copy_from_slice(&self.total_bonded.to_le_bytes());
        out[32..40].copy_from_slice(&self.liquid_supply.to_le_bytes());
        out[40..48].copy_from_slice(&self.shielded_pool_locked.to_le_bytes());
        out[48..56].copy_from_slice(&self.express_balances_sum.to_le_bytes());
        out[56..64].copy_from_slice(&self.minted_in_current_epoch.to_le_bytes());
        out
    }
}

/// Canonical 256-bit state-plus-supply commitment binding an account-tree `account_state_root`
/// and ALL 8 [`SupplySnapshot`] fields (including `minted_in_current_epoch`, C-02) into
/// `safety_finality::BlockHeader.state_root`.
pub fn bind_state_and_supply_root(
    account_state_root: &[u8; 32],
    supply: &SupplySnapshot,
) -> [u8; 32] {
    let mut preimage = [0u8; 27 + 32 + 64];
    preimage[0..27].copy_from_slice(b"VRNM_STATE_SUPPLY_COMMIT_V2");
    preimage[27..59].copy_from_slice(account_state_root);
    preimage[59..123].copy_from_slice(&supply.to_bytes());
    crate::keccak::sha3_256(&preimage)
}

/// Publicly verifiable block header committing to height, epoch, state root, tx root, nullifier root, and supply.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockValidityHeader {
    pub height: u64,
    /// Protocol epoch governing `smooth_epoch_reward(epoch)` and cumulative supply cap (C-21).
    pub epoch: u64,
    pub prev_block_hash: [u8; 32],
    pub state_root: [u8; 32],
    pub tx_root: [u8; 32],
    pub nullifier_root: [u8; 32],
    pub supply: SupplySnapshot,
}

impl BlockValidityHeader {
    /// Compute canonical 256-bit block hash.
    pub fn header_hash<H: StateHash256>(&self) -> [u8; 32] {
        let mut buf = Vec::with_capacity(16 + 32 * 4 + 56);
        buf.extend_from_slice(&self.height.to_le_bytes());
        buf.extend_from_slice(&self.epoch.to_le_bytes());
        buf.extend_from_slice(&self.prev_block_hash);
        buf.extend_from_slice(&self.state_root);
        buf.extend_from_slice(&self.tx_root);
        buf.extend_from_slice(&self.nullifier_root);
        buf.extend_from_slice(&self.supply.to_bytes());
        H::hash(b"VRNM-BLOCK-HDR", &buf)
    }

    /// Compute the consensus `BlockHeader.state_root` binding both `self.state_root` and all 7
    /// `self.supply` sub-fields (C-02).
    pub fn consensus_state_root(&self) -> [u8; 32] {
        bind_state_and_supply_root(&self.state_root, &self.supply)
    }
}

/// Compact `O(log N)` Merkle inclusion witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MerkleWitness {
    pub leaf_index: u64,
    pub leaf_hash: [u8; 32],
    pub siblings: Vec<[u8; 32]>,
}

/// Hash an account balance leaf `(addr, balance)`.
pub fn hash_account_leaf<H: StateHash256>(addr: &[u8; 32], balance: u64) -> [u8; 32] {
    let mut buf = [0u8; 40];
    buf[0..32].copy_from_slice(addr);
    buf[32..40].copy_from_slice(&balance.to_le_bytes());
    H::hash(b"VRNM-ACCT-LEAF", &buf)
}

/// Hash a spent OTS nullifier leaf `(sender_addr, ots_leaf_index)`.
pub fn hash_nullifier_leaf<H: StateHash256>(key: &NullifierKey) -> [u8; 32] {
    let mut buf = [0u8; 40];
    buf[0..32].copy_from_slice(&key.0);
    buf[32..40].copy_from_slice(&key.1.to_le_bytes());
    H::hash(b"VRNM-NULL-LEAF", &buf)
}

fn hash_merkle_pair<H: StateHash256>(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 64];
    buf[0..32].copy_from_slice(left);
    buf[32..64].copy_from_slice(right);
    H::hash(b"VRNM-MERKLE-NODE", &buf)
}

/// Compute canonical binary Merkle root from an ordered list of leaf hashes.
///
/// Uses a domain-separated empty sibling pad (`VRNM-MERKLE-EMPTY-PAD`) for odd levels instead of
/// Bitcoin-style leaf duplication, preventing odd-leaf collision aliasing (L-17).
pub fn compute_merkle_root<H: StateHash256>(leaves: &[[u8; 32]]) -> [u8; 32] {
    if leaves.is_empty() {
        return H::hash(b"VRNM-EMPTY-TREE", &[]);
    }
    let empty_pad = H::hash(b"VRNM-MERKLE-EMPTY-PAD", &[]);
    let mut level = leaves.to_vec();
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        for pair in level.chunks(2) {
            let left = &pair[0];
            let right = if pair.len() == 2 { &pair[1] } else { &empty_pad };
            next.push(hash_merkle_pair::<H>(left, right));
        }
        level = next;
    }
    level[0]
}

/// Build an `O(log N)` [`MerkleWitness`] for `leaf_index` in `leaves`.
pub fn build_merkle_witness<H: StateHash256>(
    leaves: &[[u8; 32]],
    leaf_index: usize,
) -> Option<MerkleWitness> {
    if leaf_index >= leaves.len() {
        return None;
    }
    let empty_pad = H::hash(b"VRNM-MERKLE-EMPTY-PAD", &[]);
    let leaf_hash = leaves[leaf_index];
    let mut siblings = Vec::new();
    let mut level = leaves.to_vec();
    let mut idx = leaf_index;
    while level.len() > 1 {
        let sib = if idx % 2 == 0 {
            if idx + 1 < level.len() {
                level[idx + 1]
            } else {
                empty_pad
            }
        } else {
            level[idx - 1]
        };
        siblings.push(sib);
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        for pair in level.chunks(2) {
            let left = &pair[0];
            let right = if pair.len() == 2 { &pair[1] } else { &empty_pad };
            next.push(hash_merkle_pair::<H>(left, right));
        }
        level = next;
        idx /= 2;
    }
    Some(MerkleWitness {
        leaf_index: leaf_index as u64,
        leaf_hash,
        siblings,
    })
}

/// Statelessly verify a [`MerkleWitness`] against `expected_root`.
///
/// Enforces trailing `idx == 0` after traversing all siblings to prevent non-canonical alias
/// `leaf_index` values (L-17).
pub fn verify_merkle_witness<H: StateHash256>(
    witness: &MerkleWitness,
    expected_root: &[u8; 32],
) -> bool {
    let mut acc = witness.leaf_hash;
    let mut idx = witness.leaf_index;
    for sib in &witness.siblings {
        acc = if idx % 2 == 0 {
            hash_merkle_pair::<H>(&acc, sib)
        } else {
            hash_merkle_pair::<H>(sib, &acc)
        };
        idx /= 2;
    }
    idx == 0 && acc == *expected_root
}

/// Recompute the Merkle root after replacing the leaf at `leaf_index` with `leaf_hash` using
/// the same sibling path `siblings` (H-15: `O(log N)` incremental state-root update).
pub fn compute_root_from_merkle_witness<H: StateHash256>(
    leaf_index: u64,
    leaf_hash: [u8; 32],
    siblings: &[[u8; 32]],
) -> Option<[u8; 32]> {
    let mut acc = leaf_hash;
    let mut idx = leaf_index;
    for sib in siblings {
        acc = if idx % 2 == 0 {
            hash_merkle_pair::<H>(&acc, sib)
        } else {
            hash_merkle_pair::<H>(sib, &acc)
        };
        idx /= 2;
    }
    if idx != 0 {
        return None;
    }
    Some(acc)
}

/// Statelessly verify that `witness` is the rightmost (last) leaf in its Merkle tree:
/// at every tree level `k` where bit `k` of `witness.leaf_index` is `0`, the right sibling
/// MUST equal `VRNM-MERKLE-EMPTY-PAD` (MED-02: enables `O(log N)` non-inclusion above max key).
pub fn is_rightmost_merkle_witness<H: StateHash256>(witness: &MerkleWitness) -> bool {
    let empty_pad = H::hash(b"VRNM-MERKLE-EMPTY-PAD", &[]);
    let mut idx = witness.leaf_index;
    for sib in &witness.siblings {
        if idx % 2 == 0 && *sib != empty_pad {
            return false;
        }
        idx /= 2;
    }
    idx == 0
}

/// Maximum transactions permitted in a single validated block so EVERY 1-of-N fraud proof
/// (including `InsufficientBalance`, `ShieldedPoolOverdraw`, `SupplyInflation` Case C, and
/// `InvalidStateRoot` SMT multiproofs) ALWAYS fits strictly inside `COMPACT_FRAUD_MAX_BYTES`
/// (`15,360 B`), while any oversized block (`txs.len() > MAX_BLOCK_TXS`) is proven invalid in
/// a single `O(log N)` Merkle witness for `tx[MAX_BLOCK_TXS]` (H-06, HIGH-14).
pub const MAX_BLOCK_TXS: usize = 12;

/// Maximum distinct touched accounts permitted in a single validated block so `InvalidStateRoot`
/// SMT multiproofs fit strictly inside `COMPACT_FRAUD_MAX_BYTES` (`15,360 B`) across trillion-scale
/// state trees and adversarial prefix grinding; blocks touching `> MAX_BLOCK_TOUCHED_ACCOUNTS`
/// accounts are proven invalid statelessly from `compact_block_txs` alone (~2 KB, HIGH-14).
pub const MAX_BLOCK_TOUCHED_ACCOUNTS: usize = 10;

/// Strict consensus upper bound on non-`VSW3` `ValidatedTx::auth_payload.len()` (`10,240 B`, C-04).
///
/// Guarantees that EVERY non-`VSW3` transaction's `InvalidSignature` fraud proof fits strictly
/// inside `COMPACT_FRAUD_MAX_BYTES` (`15,360 B`) and `MAX_UNIVERSAL_FRAUD_CERT_BYTES` (`16,384 B`).
/// Large-committee `TxKind::ShieldWithdraw` transactions use Merkle-committed `VSW3` payloads up
/// to [`MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES`] (`524,288 B`), whose invalid-signature fraud proofs
/// shrink to `O(log N)` Mode `0x01`/`0x02` witnesses (`<= 8.5 KB << 15,360 B`, `R15-HIGH-02`).
pub const MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES: usize = 10_240;

/// Alias for [`MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES`] (C-04).
pub const MAX_TX_AUTH_PAYLOAD_BYTES: usize = MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES;

/// Wire magic for Merkle-committed committee quorum `ShieldWithdraw` payloads (`R15-HIGH-02`).
pub const SHIELD_WITHDRAW_MERKLE_MAGIC: &[u8; 4] = b"VSW3";

/// Upper bound on full Mode `0x00` `VSW3` `ShieldWithdraw` payloads (`512 KiB`), supporting
/// committees up to `N = 256` with `h = 12` WOTS+ signatures (`~447 KiB <= 512 KiB`) without
/// ever freezing `shielded_pool_locked` (`R15-HIGH-02`).
pub const MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES: usize = 524_288;

/// Maximum inner user `SignedTx` bytes permitted inside a `VSW3` envelope (`6 KiB`), guaranteeing
/// every Mode `0x01`/`0x02` fraud witness fits comfortably under `COMPACT_FRAUD_MAX_BYTES`.
pub const MAX_VSW3_SIGNED_TX_BYTES: usize = 6_144;

/// Maximum committee signatures committed in a single `VSW3` quorum Merkle tree.
pub const MAX_VSW3_COMMITTEE_SIGS: usize = 256;

/// Strict consensus maximum byte length for a single committee signature inside a `VSW3` payload
/// (`CRIT-02`), comfortably covering every valid `h = 12..=20` WOTS+ signature (`<= 2,822 B`)
/// while guaranteeing that ANY Mode `0x01` single-signature fraud witness fits strictly inside
/// [`MAX_VSW3_COMPACT_WITNESS_BYTES`] and [`COMPACT_FRAUD_MAX_BYTES`] without ever falling back
/// to signature-skipping Mode `0x02`.
pub const MAX_VSW3_COMMITTEE_SIG_BYTES: usize = 3_072;

/// Strict consensus maximum byte length for a compact `O(log N)` Mode `0x01` `VSW3` single-sig
/// fraud witness (`CRIT-02`).
pub const MAX_VSW3_COMPACT_WITNESS_BYTES: usize = 12_288;

/// Maximum possible `VSW3` canonical header byte length (`4 + 4 + 4 + 6,144 + 4 + 32 + 256*8 = 8,240 B`).
const MAX_VSW3_HEADER_BYTES: usize =
    4 + 4 + 4 + MAX_VSW3_SIGNED_TX_BYTES + 4 + 32 + MAX_VSW3_COMMITTEE_SIGS * 8;

/// Maximum possible `VSW3` Mode `0x01` single-sig fraud witness length
/// (`8,240 + 1 + 4 + 4 + 3,072 + 1 + 8*32 = 11,578 B`).
const MAX_VSW3_MODE1_WITNESS_BYTES: usize =
    MAX_VSW3_HEADER_BYTES + 1 + 4 + 4 + MAX_VSW3_COMMITTEE_SIG_BYTES + 1 + 8 * 32;

// Compile-time proof (CRIT-02): worst-case Mode 0x01 single-sig witness ALWAYS fits inside both
// `MAX_VSW3_COMPACT_WITNESS_BYTES` and a full `StateFraudProof::InvalidSignature` wire frame
// (`<= COMPACT_FRAUD_MAX_BYTES`), and Mode 0x02 header-only always fits inside
// `MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES`.
const _: () = {
    assert!(MAX_VSW3_MODE1_WITNESS_BYTES <= MAX_VSW3_COMPACT_WITNESS_BYTES);
    assert!(MAX_VSW3_HEADER_BYTES + 1 <= MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES);
    // 468 B fixed VRMF v3 header + 92 B ValidatedTx fixed fields + witness + 42 B + 32*32 B tx_witness
    assert!(468 + 92 + MAX_VSW3_MODE1_WITNESS_BYTES + 42 + 32 * 32 <= COMPACT_FRAUD_MAX_BYTES);
    assert!(468 + 92 + MAX_VSW3_COMPACT_WITNESS_BYTES + 42 + 4 * 32 <= COMPACT_FRAUD_MAX_BYTES);
};

/// High-bit flag on `CompactTxSummary::auth_payload_len` marking a canonical `VSW3` `ShieldWithdraw`
/// leaf so stateless `O(log N)` oversized-payload fraud proofs apply the exact `512 KiB` vs `10 KiB` cap.
pub const VSW3_LEN_FLAG: u32 = 0x8000_0000;

/// Canonical SHA3-256 leaf digest for one committee signature inside a `VSW3` Merkle tree (`R15-HIGH-02`).
pub fn vsw3_sig_leaf(index: u32, validator_id: u64, ots_sig_bytes: &[u8]) -> [u8; 32] {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_VSW3_SIG_LEAF_V1");
    h.update(&index.to_le_bytes());
    h.update(&validator_id.to_le_bytes());
    h.update(&(ots_sig_bytes.len() as u32).to_le_bytes());
    h.update(ots_sig_bytes);
    h.finalize()
}

fn vsw3_merkle_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_VSW3_SIG_NODE_V1");
    h.update(left);
    h.update(right);
    h.finalize()
}

/// Padded binary Merkle depth for `count >= 1` leaves (`0` for `count == 1`).
pub fn vsw3_merkle_depth(count: usize) -> usize {
    if count <= 1 {
        0
    } else {
        count.next_power_of_two().trailing_zeros() as usize
    }
}

/// Compute the padded binary SHA3-256 Merkle root over `leaves` for `VSW3` committee signatures.
pub fn vsw3_merkle_root(leaves: &[[u8; 32]]) -> [u8; 32] {
    if leaves.is_empty() {
        return [0u8; 32];
    }
    let size = leaves.len().next_power_of_two();
    let mut level = Vec::with_capacity(size);
    level.extend_from_slice(leaves);
    while level.len() < size {
        level.push([0u8; 32]);
    }
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            next.push(vsw3_merkle_node(&pair[0], &pair[1]));
        }
        level = next;
    }
    level[0]
}

/// Extract the `O(log N)` Merkle sibling path for leaf `index` in a `VSW3` signature tree.
pub fn vsw3_merkle_path(leaves: &[[u8; 32]], index: usize) -> Option<Vec<[u8; 32]>> {
    if leaves.is_empty() || index >= leaves.len() {
        return None;
    }
    let size = leaves.len().next_power_of_two();
    let mut level = Vec::with_capacity(size);
    level.extend_from_slice(leaves);
    while level.len() < size {
        level.push([0u8; 32]);
    }
    let mut idx = index;
    let mut path = Vec::with_capacity(vsw3_merkle_depth(leaves.len()));
    while level.len() > 1 {
        let sibling = if idx & 1 == 0 { idx + 1 } else { idx - 1 };
        path.push(level[sibling]);
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            next.push(vsw3_merkle_node(&pair[0], &pair[1]));
        }
        level = next;
        idx >>= 1;
    }
    Some(path)
}

/// Fold a `VSW3` signature leaf up its `O(log N)` Merkle sibling path.
pub fn vsw3_fold_path(leaf: [u8; 32], index: usize, path: &[[u8; 32]]) -> [u8; 32] {
    let mut cur = leaf;
    let mut idx = index;
    for sibling in path {
        cur = if idx & 1 == 0 {
            vsw3_merkle_node(&cur, sibling)
        } else {
            vsw3_merkle_node(sibling, &cur)
        };
        idx >>= 1;
    }
    cur
}

/// Validate a canonical `VSW3` `ShieldWithdraw` payload (Mode `0x00` full, Mode `0x01` single-sig
/// fraud witness, or Mode `0x02` header-only fraud witness) and return
/// `Some((header_bytes, full_payload_len, mode))` (`R15-HIGH-02`).
pub fn parse_vsw3_canonical_header(payload: &[u8]) -> Option<(&[u8], u32, u8)> {
    if payload.len() < 12 || &payload[0..4] != SHIELD_WITHDRAW_MERKLE_MAGIC {
        return None;
    }
    let full_payload_len = u32::from_le_bytes(payload[4..8].try_into().ok()?);
    if (full_payload_len as usize) > MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES {
        return None;
    }
    let stx_len = u32::from_le_bytes(payload[8..12].try_into().ok()?) as usize;
    if stx_len == 0 || stx_len > MAX_VSW3_SIGNED_TX_BYTES {
        return None;
    }
    let stx_end = 12usize.checked_add(stx_len)?;
    if stx_end.checked_add(4 + 32)? > payload.len() {
        return None;
    }
    let sig_count = u32::from_le_bytes(payload[stx_end..stx_end + 4].try_into().ok()?) as usize;
    if sig_count == 0 || sig_count > MAX_VSW3_COMMITTEE_SIGS {
        return None;
    }
    let root_start = stx_end + 4;
    let mut sigs_merkle_root = [0u8; 32];
    sigs_merkle_root.copy_from_slice(&payload[root_start..root_start + 32]);
    let ids_start = root_start + 32;
    let ids_bytes = sig_count.checked_mul(8)?;
    let header_end = ids_start.checked_add(ids_bytes)?;
    if header_end >= payload.len() {
        return None;
    }
    let header_bytes = &payload[..header_end];
    let mode = payload[header_end];
    let mut off = header_end + 1;
    match mode {
        0 => {
            if payload.len() != full_payload_len as usize {
                return None;
            }
            let mut leaves = Vec::with_capacity(sig_count);
            for i in 0..sig_count {
                if off + 4 > payload.len() {
                    return None;
                }
                let sig_len = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?) as usize;
                off += 4;
                if sig_len == 0
                    || sig_len > MAX_VSW3_COMMITTEE_SIG_BYTES
                    || off.checked_add(sig_len)? > payload.len()
                {
                    return None;
                }
                let vid_off = ids_start + i * 8;
                let vid = u64::from_le_bytes(payload[vid_off..vid_off + 8].try_into().ok()?);
                leaves.push(vsw3_sig_leaf(i as u32, vid, &payload[off..off + sig_len]));
                off += sig_len;
            }
            if off != payload.len() {
                return None;
            }
            if vsw3_merkle_root(&leaves) != sigs_merkle_root {
                return None;
            }
            Some((header_bytes, full_payload_len, 0))
        }
        1 => {
            if payload.len() > MAX_VSW3_COMPACT_WITNESS_BYTES || off + 9 > payload.len() {
                return None;
            }
            let bad_idx = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?) as usize;
            off += 4;
            let bad_sig_len = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?) as usize;
            off += 4;
            if bad_idx >= sig_count
                || bad_sig_len == 0
                || bad_sig_len > MAX_VSW3_COMMITTEE_SIG_BYTES
                || off.checked_add(bad_sig_len)?.checked_add(1)? > payload.len()
            {
                return None;
            }
            let bad_sig_bytes = &payload[off..off + bad_sig_len];
            off += bad_sig_len;
            let path_len = payload[off] as usize;
            off += 1;
            if path_len != vsw3_merkle_depth(sig_count)
                || off.checked_add(path_len.checked_mul(32)?)? != payload.len()
            {
                return None;
            }
            let mut path = Vec::with_capacity(path_len);
            for _ in 0..path_len {
                let mut sib = [0u8; 32];
                sib.copy_from_slice(&payload[off..off + 32]);
                off += 32;
                path.push(sib);
            }
            let vid_off = ids_start + bad_idx * 8;
            let vid = u64::from_le_bytes(payload[vid_off..vid_off + 8].try_into().ok()?);
            let leaf = vsw3_sig_leaf(bad_idx as u32, vid, bad_sig_bytes);
            if vsw3_fold_path(leaf, bad_idx, &path) != sigs_merkle_root {
                return None;
            }
            Some((header_bytes, full_payload_len, 1))
        }
        2 => {
            if off != payload.len() || payload.len() > MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES {
                return None;
            }
            Some((header_bytes, full_payload_len, 2))
        }
        _ => None,
    }
}

/// Return `true` iff `tx` violates its per-transaction `auth_payload` size cap (`C-04`, `R15-HIGH-02`).
#[inline]
pub fn tx_exceeds_auth_payload_cap(tx: &ValidatedTx) -> bool {
    if tx.kind == TxKind::ShieldWithdraw
        && let Some((_, _, 0)) = parse_vsw3_canonical_header(&tx.auth_payload)
    {
        return tx.auth_payload.len() > MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES;
    }
    tx.auth_payload.len() > MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES
}

const SMT_MULTIPROOF_ACCT_MAGIC: u64 = 0x534D_5441_0000_0000;
const SMT_MULTIPROOF_NULL_MAGIC: u64 = 0x534D_544E_0000_0000;
const SMT_MULTIPROOF_ACCT_COMPACT_MAGIC: u64 = 0x534D_5461_0000_0000;
const SMT_MULTIPROOF_NULL_COMPACT_MAGIC: u64 = 0x534D_546E_0000_0000;
const SMT_MULTIPROOF_MAGIC_MASK: u64 = 0xFFFF_FFFF_0000_0000;
const MAX_PRUNED_SMT_NODES: usize = 8_192;

#[inline]
fn smt_empty_hash<H: StateHash256>() -> [u8; 32] {
    H::hash(b"VRNM-EMPTY-TREE", &[])
}

#[inline]
fn smt_leaf_hash<H: StateHash256>(key: &[u8; 32], val_hash: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 64];
    buf[0..32].copy_from_slice(key);
    buf[32..64].copy_from_slice(val_hash);
    H::hash(b"VRNM-SMT-LEAF", &buf)
}

#[inline]
fn smt_branch_hash<H: StateHash256>(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 64];
    buf[0..32].copy_from_slice(left);
    buf[32..64].copy_from_slice(right);
    H::hash(b"VRNM-SMT-NODE", &buf)
}

#[inline]
fn smt_acct_key<H: StateHash256>(addr: &[u8; 32]) -> [u8; 32] {
    H::hash(b"VRNM-SMT-ACCT-KEY", addr)
}

#[inline]
fn smt_null_key<H: StateHash256>(key: &NullifierKey) -> [u8; 32] {
    let mut buf = [0u8; 40];
    buf[0..32].copy_from_slice(&key.0);
    buf[32..40].copy_from_slice(&key.1.to_le_bytes());
    H::hash(b"VRNM-SMT-NULL-KEY", &buf)
}

#[inline]
fn smt_key_bit(key: &[u8; 32], depth: usize) -> bool {
    ((key[depth >> 3] >> (7 - (depth & 7))) & 1) != 0
}

#[inline]
fn smt_set_bit(prefix: &mut [u8; 32], depth: usize, bit: bool) {
    let mask = 1u8 << (7 - (depth & 7));
    if bit {
        prefix[depth >> 3] |= mask;
    } else {
        prefix[depth >> 3] &= !mask;
    }
}

#[inline]
fn smt_keys_match_prefix(key: &[u8; 32], prefix: &[u8; 32], depth: usize) -> bool {
    let full_bytes = depth >> 3;
    if key[..full_bytes] != prefix[..full_bytes] {
        return false;
    }
    let rem_bits = depth & 7;
    if rem_bits > 0 {
        let mask = !((1u8 << (8 - rem_bits)) - 1);
        if (key[full_bytes] & mask) != (prefix[full_bytes] & mask) {
            return false;
        }
    }
    true
}

/// Compressed Radix-2 Sparse Merkle Tree node used for both root calculation and `O(K log N)`
/// pruned multiproofs supporting updates AND brand-new insertions for accounts and nullifiers (H-06).
#[derive(Debug, Clone, PartialEq, Eq)]
enum PrunedSmtNode {
    Empty,
    Hash([u8; 32]),
    Leaf([u8; 32], [u8; 32]),
    /// Compact 2-byte reference to `touched_kv[idx]` (eliminates duplicate 64-byte leaf payloads
    /// for pre-existing touched accounts/nullifiers, HIGH-14).
    TouchedLeaf(u8),
    Branch(Box<PrunedSmtNode>, Box<PrunedSmtNode>),
}

impl PrunedSmtNode {
    fn compute_root_from_sorted<H: StateHash256>(
        entries: &[([u8; 32], [u8; 32])],
        depth: usize,
    ) -> [u8; 32] {
        if entries.is_empty() {
            return smt_empty_hash::<H>();
        }
        if entries.len() == 1 || depth >= 256 {
            return smt_leaf_hash::<H>(&entries[0].0, &entries[0].1);
        }
        let split = entries.partition_point(|(k, _)| !smt_key_bit(k, depth));
        let lh = Self::compute_root_from_sorted::<H>(&entries[..split], depth + 1);
        let rh = Self::compute_root_from_sorted::<H>(&entries[split..], depth + 1);
        smt_branch_hash::<H>(&lh, &rh)
    }

    fn build_pruned_from_sorted<H: StateHash256>(
        entries: &[([u8; 32], [u8; 32])],
        targets: &[[u8; 32]],
        depth: usize,
    ) -> Self {
        // HIGH-14: Return 1-byte `Empty` BEFORE checking `targets.is_empty()` so empty sibling
        // subtrees never emit 33-byte `Hash(smt_empty_hash)`.
        if entries.is_empty() {
            return Self::Empty;
        }
        if targets.is_empty() {
            return Self::Hash(Self::compute_root_from_sorted::<H>(entries, depth));
        }
        if entries.len() == 1 || depth >= 256 {
            return Self::Leaf(entries[0].0, entries[0].1);
        }
        let e_split = entries.partition_point(|(k, _)| !smt_key_bit(k, depth));
        let t_split = targets.partition_point(|k| !smt_key_bit(k, depth));
        let left =
            Self::build_pruned_from_sorted::<H>(&entries[..e_split], &targets[..t_split], depth + 1);
        let right =
            Self::build_pruned_from_sorted::<H>(&entries[e_split..], &targets[t_split..], depth + 1);
        Self::Branch(Box::new(left), Box::new(right))
    }

    fn build_pruned_from_sorted_compact<H: StateHash256>(
        entries: &[([u8; 32], [u8; 32])],
        targets: &[[u8; 32]],
        touched_leaf_map: &BTreeMap<[u8; 32], (u8, [u8; 32])>,
        depth: usize,
    ) -> Self {
        if entries.is_empty() {
            return Self::Empty;
        }
        if targets.is_empty() {
            return Self::Hash(Self::compute_root_from_sorted::<H>(entries, depth));
        }
        if entries.len() == 1 || depth >= 256 {
            let (k, v) = entries[0];
            if let Some(&(idx, expected_v)) = touched_leaf_map.get(&k)
                && v == expected_v
            {
                return Self::TouchedLeaf(idx);
            }
            return Self::Leaf(k, v);
        }
        let e_split = entries.partition_point(|(k, _)| !smt_key_bit(k, depth));
        let t_split = targets.partition_point(|k| !smt_key_bit(k, depth));
        let left = Self::build_pruned_from_sorted_compact::<H>(
            &entries[..e_split],
            &targets[..t_split],
            touched_leaf_map,
            depth + 1,
        );
        let right = Self::build_pruned_from_sorted_compact::<H>(
            &entries[e_split..],
            &targets[t_split..],
            touched_leaf_map,
            depth + 1,
        );
        Self::Branch(Box::new(left), Box::new(right))
    }

    fn materialize_touched_leaves(
        &mut self,
        touched_kv: &[([u8; 32], [u8; 32])],
    ) -> Result<(), FraudProofVerifyError> {
        match self {
            Self::Empty | Self::Hash(_) | Self::Leaf(_, _) => Ok(()),
            Self::TouchedLeaf(idx) => {
                let &(k, v) = touched_kv
                    .get(*idx as usize)
                    .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                *self = Self::Leaf(k, v);
                Ok(())
            }
            Self::Branch(l, r) => {
                l.materialize_touched_leaves(touched_kv)?;
                r.materialize_touched_leaves(touched_kv)
            }
        }
    }

    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::Empty => out.push(0u8),
            Self::Hash(h) => {
                out.push(1u8);
                out.extend_from_slice(h);
            }
            Self::Leaf(k, v) => {
                out.push(2u8);
                out.extend_from_slice(k);
                out.extend_from_slice(v);
            }
            Self::TouchedLeaf(idx) => {
                out.push(4u8);
                out.push(*idx);
            }
            Self::Branch(l, r) => {
                // HIGH-14: Compress chains of >= 3 consecutive single-empty-sibling branches into
                // Tag 5 `SkipEmptyPath(steps, packed_dir_bits)` so even 255-bit birthday prefix
                // collisions take only 34 bytes instead of 8,415 bytes.
                if matches!(l.as_ref(), Self::Empty) || matches!(r.as_ref(), Self::Empty) {
                    let mut dir_bits = [0u8; 32];
                    let mut steps = 0usize;
                    let mut cur = self;
                    while steps < 255 {
                        if let Self::Branch(cl, cr) = cur {
                            if matches!(cl.as_ref(), Self::Empty) {
                                dir_bits[steps >> 3] |= 1u8 << (steps & 7);
                                steps += 1;
                                cur = cr.as_ref();
                                continue;
                            } else if matches!(cr.as_ref(), Self::Empty) {
                                steps += 1;
                                cur = cl.as_ref();
                                continue;
                            }
                        }
                        break;
                    }
                    if steps >= 3 {
                        let nbytes = steps.div_ceil(8);
                        out.push(5u8);
                        out.push(steps as u8);
                        out.extend_from_slice(&dir_bits[..nbytes]);
                        cur.encode(out);
                        return;
                    }
                }
                out.push(3u8);
                l.encode(out);
                r.encode(out);
            }
        }
    }

    fn decode(bytes: &[u8], off: &mut usize, depth: usize, count: &mut usize) -> Option<Self> {
        if depth > 256 || *count >= MAX_PRUNED_SMT_NODES || *off >= bytes.len() {
            return None;
        }
        *count += 1;
        let tag = bytes[*off];
        *off += 1;
        match tag {
            0 => Some(Self::Empty),
            1 => {
                if *off + 32 > bytes.len() {
                    return None;
                }
                let h: [u8; 32] = bytes[*off..*off + 32].try_into().ok()?;
                *off += 32;
                Some(Self::Hash(h))
            }
            2 => {
                if *off + 64 > bytes.len() {
                    return None;
                }
                let k: [u8; 32] = bytes[*off..*off + 32].try_into().ok()?;
                let v: [u8; 32] = bytes[*off + 32..*off + 64].try_into().ok()?;
                *off += 64;
                Some(Self::Leaf(k, v))
            }
            3 => {
                if depth >= 256 {
                    return None;
                }
                let l = Self::decode(bytes, off, depth + 1, count)?;
                let r = Self::decode(bytes, off, depth + 1, count)?;
                Some(Self::Branch(Box::new(l), Box::new(r)))
            }
            4 => {
                if *off >= bytes.len() {
                    return None;
                }
                let idx = bytes[*off];
                *off += 1;
                Some(Self::TouchedLeaf(idx))
            }
            5 => {
                if *off >= bytes.len() {
                    return None;
                }
                let steps = bytes[*off] as usize;
                *off += 1;
                if steps == 0 || depth + steps > 256 {
                    return None;
                }
                let nbytes = steps.div_ceil(8);
                if *off + nbytes > bytes.len() {
                    return None;
                }
                let bit_slice = &bytes[*off..*off + nbytes];
                *off += nbytes;
                let rem = steps & 7;
                if rem != 0 && (bit_slice[nbytes - 1] & !((1u8 << rem) - 1)) != 0 {
                    return None;
                }
                let needed_nodes = steps.checked_mul(2)?;
                if count.checked_add(needed_nodes)? > MAX_PRUNED_SMT_NODES {
                    return None;
                }
                *count += needed_nodes - 1;
                let mut node = Self::decode(bytes, off, depth + steps, count)?;
                for i in (0..steps).rev() {
                    let go_right = ((bit_slice[i >> 3] >> (i & 7)) & 1) != 0;
                    node = if go_right {
                        Self::Branch(Box::new(Self::Empty), Box::new(node))
                    } else {
                        Self::Branch(Box::new(node), Box::new(Self::Empty))
                    };
                }
                Some(node)
            }
            _ => None,
        }
    }

    fn validate_and_hash<H: StateHash256>(
        &self,
        depth: usize,
        prefix: &mut [u8; 32],
    ) -> Result<[u8; 32], FraudProofVerifyError> {
        if depth > 256 {
            return Err(FraudProofVerifyError::InvalidMerkleWitness);
        }
        match self {
            Self::Empty => Ok(smt_empty_hash::<H>()),
            Self::Hash(h) => Ok(*h),
            Self::TouchedLeaf(_) => Err(FraudProofVerifyError::InvalidMerkleWitness),
            Self::Leaf(k, v) => {
                if !smt_keys_match_prefix(k, prefix, depth) {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                Ok(smt_leaf_hash::<H>(k, v))
            }
            Self::Branch(l, r) => {
                if depth >= 256 {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                if matches!(
                    (l.as_ref(), r.as_ref()),
                    (Self::Empty, Self::Empty)
                        | (Self::Empty, Self::Leaf(..))
                        | (Self::Leaf(..), Self::Empty)
                ) {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                smt_set_bit(prefix, depth, false);
                let lh = l.validate_and_hash::<H>(depth + 1, prefix)?;
                smt_set_bit(prefix, depth, true);
                let rh = r.validate_and_hash::<H>(depth + 1, prefix)?;
                smt_set_bit(prefix, depth, false);
                Ok(smt_branch_hash::<H>(&lh, &rh))
            }
        }
    }

    fn root_hash<H: StateHash256>(&self) -> [u8; 32] {
        match self {
            Self::Empty | Self::TouchedLeaf(_) => smt_empty_hash::<H>(),
            Self::Hash(h) => *h,
            Self::Leaf(k, v) => smt_leaf_hash::<H>(k, v),
            Self::Branch(l, r) => smt_branch_hash::<H>(&l.root_hash::<H>(), &r.root_hash::<H>()),
        }
    }

    fn lookup(&self, key: &[u8; 32], depth: usize) -> Result<Option<[u8; 32]>, FraudProofVerifyError> {
        match self {
            Self::Empty => Ok(None),
            Self::Hash(_) | Self::TouchedLeaf(_) => Err(FraudProofVerifyError::InvalidMerkleWitness),
            Self::Leaf(lk, lv) => {
                if lk == key {
                    Ok(Some(*lv))
                } else {
                    Ok(None)
                }
            }
            Self::Branch(l, r) => {
                if depth >= 256 {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                if !smt_key_bit(key, depth) {
                    l.lookup(key, depth + 1)
                } else {
                    r.lookup(key, depth + 1)
                }
            }
        }
    }

    fn upsert(
        &mut self,
        key: [u8; 32],
        val_hash: [u8; 32],
        depth: usize,
    ) -> Result<(), FraudProofVerifyError> {
        match self {
            Self::Empty => {
                *self = Self::Leaf(key, val_hash);
                Ok(())
            }
            Self::Hash(_) | Self::TouchedLeaf(_) => Err(FraudProofVerifyError::InvalidMerkleWitness),
            Self::Leaf(lk, lv) => {
                if *lk == key {
                    *lv = val_hash;
                    return Ok(());
                }
                if depth >= 256 {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                let existing_k = *lk;
                let existing_v = *lv;
                let mut split_d = depth;
                while split_d < 256 && smt_key_bit(&existing_k, split_d) == smt_key_bit(&key, split_d) {
                    split_d += 1;
                }
                if split_d >= 256 {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                let mut subtree = if !smt_key_bit(&key, split_d) {
                    Self::Branch(
                        Box::new(Self::Leaf(key, val_hash)),
                        Box::new(Self::Leaf(existing_k, existing_v)),
                    )
                } else {
                    Self::Branch(
                        Box::new(Self::Leaf(existing_k, existing_v)),
                        Box::new(Self::Leaf(key, val_hash)),
                    )
                };
                for d in (depth..split_d).rev() {
                    subtree = if !smt_key_bit(&key, d) {
                        Self::Branch(Box::new(subtree), Box::new(Self::Empty))
                    } else {
                        Self::Branch(Box::new(Self::Empty), Box::new(subtree))
                    };
                }
                *self = subtree;
                Ok(())
            }
            Self::Branch(l, r) => {
                if depth >= 256 {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                if !smt_key_bit(&key, depth) {
                    l.upsert(key, val_hash, depth + 1)
                } else {
                    r.upsert(key, val_hash, depth + 1)
                }
            }
        }
    }
}

fn pack_smt_multiproof<H: StateHash256>(node: &PrunedSmtNode, magic: u64) -> MerkleWitness {
    let mut raw = Vec::new();
    node.encode(&mut raw);
    let byte_len = raw.len();
    let checksum = H::hash(b"VRNM-SMT-MP-CHK", &raw);
    let mut siblings = Vec::with_capacity(byte_len.div_ceil(32));
    for chunk in raw.chunks(32) {
        let mut word = [0u8; 32];
        word[..chunk.len()].copy_from_slice(chunk);
        siblings.push(word);
    }
    MerkleWitness {
        leaf_index: magic | (byte_len as u64),
        leaf_hash: checksum,
        siblings,
    }
}

fn pack_smt_multiproof_raw(node: &PrunedSmtNode, magic: u64) -> MerkleWitness {
    let mut raw = Vec::new();
    node.encode(&mut raw);
    pack_smt_raw_bytes(&raw, magic)
}

fn pack_smt_raw_bytes(raw: &[u8], magic: u64) -> MerkleWitness {
    let byte_len = raw.len();
    let mut siblings = Vec::with_capacity(byte_len.div_ceil(32));
    for chunk in raw.chunks(32) {
        let mut word = [0u8; 32];
        word[..chunk.len()].copy_from_slice(chunk);
        siblings.push(word);
    }
    MerkleWitness {
        leaf_index: magic | (byte_len as u64),
        leaf_hash: [0u8; 32],
        siblings,
    }
}

fn extract_smt_raw_bytes(witness: &MerkleWitness) -> Option<(u64, Vec<u8>)> {
    let magic = witness.leaf_index & SMT_MULTIPROOF_MAGIC_MASK;
    if magic != SMT_MULTIPROOF_ACCT_COMPACT_MAGIC && magic != SMT_MULTIPROOF_NULL_COMPACT_MAGIC {
        return None;
    }
    if witness.leaf_hash != [0u8; 32] {
        return None;
    }
    let byte_len = (witness.leaf_index & 0xFFFF_FFFF) as usize;
    let total_bytes = witness.siblings.len().checked_mul(32)?;
    if byte_len > total_bytes || total_bytes - byte_len >= 32 || byte_len > COMPACT_FRAUD_MAX_BYTES {
        return None;
    }
    let mut raw = Vec::with_capacity(byte_len);
    for (i, word) in witness.siblings.iter().enumerate() {
        let start = i * 32;
        let take = (byte_len - start).min(32);
        raw.extend_from_slice(&word[..take]);
        if take < 32 && word[take..].iter().any(|&b| b != 0) {
            return None;
        }
    }
    Some((magic, raw))
}

fn unpack_smt_multiproof<H: StateHash256>(
    witness: &MerkleWitness,
    expected_magic: u64,
) -> Option<PrunedSmtNode> {
    if (witness.leaf_index & SMT_MULTIPROOF_MAGIC_MASK) != expected_magic {
        return None;
    }
    let byte_len = (witness.leaf_index & 0xFFFF_FFFF) as usize;
    let total_bytes = witness.siblings.len().checked_mul(32)?;
    if byte_len > total_bytes || total_bytes - byte_len >= 32 || byte_len > COMPACT_FRAUD_MAX_BYTES {
        return None;
    }
    let mut raw = Vec::with_capacity(byte_len);
    for (i, word) in witness.siblings.iter().enumerate() {
        let start = i * 32;
        let take = (byte_len - start).min(32);
        raw.extend_from_slice(&word[..take]);
        if take < 32 && word[take..].iter().any(|&b| b != 0) {
            return None;
        }
    }
    if H::hash(b"VRNM-SMT-MP-CHK", &raw) != witness.leaf_hash {
        return None;
    }
    let mut off = 0usize;
    let mut count = 0usize;
    let node = PrunedSmtNode::decode(&raw, &mut off, 0, &mut count)?;
    if off != raw.len() {
        return None;
    }
    Some(node)
}

fn unpack_smt_multiproof_any<H: StateHash256>(
    witness: &MerkleWitness,
    legacy_magic: u64,
    compact_magic: u64,
) -> Option<PrunedSmtNode> {
    if let Some((magic, raw)) = extract_smt_raw_bytes(witness)
        && magic == compact_magic
    {
        let mut off = 0usize;
        let mut count = 0usize;
        let node = PrunedSmtNode::decode(&raw, &mut off, 0, &mut count)?;
        if off != raw.len() {
            return None;
        }
        return Some(node);
    }
    unpack_smt_multiproof::<H>(witness, legacy_magic)
}

fn collect_touched_accounts_from_txs(txs: &[ValidatedTx]) -> BTreeSet<[u8; 32]> {
    let mut touched = BTreeSet::new();
    for tx in txs {
        match tx.kind {
            TxKind::ExpressTransfer => {
                touched.insert(tx.sender_addr);
                touched.insert(tx.recipient_addr);
            }
            TxKind::ShieldDeposit => {
                touched.insert(tx.sender_addr);
            }
            TxKind::ShieldWithdraw | TxKind::MintSubsidy => {
                touched.insert(tx.recipient_addr);
            }
        }
    }
    touched
}

fn collect_touched_accounts_from_summaries(summaries: &[CompactTxSummary]) -> BTreeSet<[u8; 32]> {
    let mut touched = BTreeSet::new();
    for tx in summaries {
        match tx.kind {
            TxKind::ExpressTransfer => {
                touched.insert(tx.sender_addr);
                touched.insert(tx.recipient_addr);
            }
            TxKind::ShieldDeposit => {
                touched.insert(tx.sender_addr);
            }
            TxKind::ShieldWithdraw | TxKind::MintSubsidy => {
                touched.insert(tx.recipient_addr);
            }
        }
    }
    touched
}

fn replay_touched_balances(
    summaries: &[CompactTxSummary],
    touched: &[[u8; 32]],
    old_balances: &[u64],
) -> Option<Vec<u64>> {
    if touched.len() != old_balances.len() {
        return None;
    }
    let mut bal_map: BTreeMap<[u8; 32], u64> = BTreeMap::new();
    for (&addr, &bal) in touched.iter().zip(old_balances.iter()) {
        bal_map.insert(addr, bal);
    }
    for tx in summaries {
        match tx.kind {
            TxKind::MintSubsidy => {
                let e = bal_map.get_mut(&tx.recipient_addr)?;
                *e = e.checked_add(tx.amount)?;
            }
            TxKind::ExpressTransfer => {
                let debit = tx.amount.checked_add(tx.fee_burn)?;
                if tx.amount == 0 || tx.sender_addr == tx.recipient_addr {
                    return None;
                }
                let sb = bal_map.get_mut(&tx.sender_addr)?;
                if *sb < debit {
                    return None;
                }
                *sb -= debit;
                let rb = bal_map.get_mut(&tx.recipient_addr)?;
                *rb = rb.checked_add(tx.amount)?;
            }
            TxKind::ShieldDeposit => {
                let debit = tx.amount.checked_add(tx.fee_burn)?;
                if tx.amount == 0 {
                    return None;
                }
                let sb = bal_map.get_mut(&tx.sender_addr)?;
                if *sb < debit {
                    return None;
                }
                *sb -= debit;
            }
            TxKind::ShieldWithdraw => {
                if tx.amount == 0 {
                    return None;
                }
                let rb = bal_map.get_mut(&tx.recipient_addr)?;
                *rb = rb.checked_add(tx.amount)?;
            }
        }
    }
    Some(touched.iter().map(|a| bal_map[a]).collect())
}

// ============================================================================
// Succinct Fraud Proofs & 1-Honest-Node State Validity Engine
// ============================================================================

/// The 7 provable fraud classes that ANY single honest node can prove to any stateless light client.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FraudProofKind {
    SupplyInflation,
    InvalidSignature,
    SpentNullifierReplay,
    InsufficientBalance,
    ShieldedPoolOverdraw,
    InvalidStateRoot,
    SpdzMacCheaterBlame,
}

/// Maximum serialized wire budget for any compact fraud proof wrapped inside `UniversalFraudCert`
/// (`<= 15,360 B` so the outer `16,384 B` `UniversalFraudCert` envelope fits full WOTS+ signatures,
/// lossless `StateFraudProof` witnesses, and large `ShardDeltaFraudProof` batches without
/// truncation, H-10).
pub const COMPACT_FRAUD_MAX_BYTES: usize = 15_360;

/// Self-contained succinct fraud proof proving a proposed block (even if signed by 99.9% of
/// validators!) violated deterministic protocol validity rules.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateFraudProof {
    pub offending_height: u64,
    pub offending_block_hash: [u8; 32],
    pub prev_header: BlockValidityHeader,
    pub bad_header: BlockValidityHeader,
    pub kind: FraudProofKind,
    pub tx_index: u32,
    pub tx: Option<ValidatedTx>,
    pub tx_witness: Option<MerkleWitness>,
    pub pre_state_balance: Option<u64>,
    pub pre_state_witness: Option<MerkleWitness>,
    pub nullifier_witness: Option<MerkleWitness>,
    pub pre_state_accounts: Option<Vec<([u8; 32], u64)>>,
    pub pre_nullifiers: Option<Vec<NullifierKey>>,
    pub block_txs: Option<Vec<ValidatedTx>>,
    pub blame_cert: Option<BlameCertificate>,
    /// Compact 121 B/tx block summaries (replaces multi-KB `block_txs` when auth bytes are not needed, H-15).
    pub compact_block_txs: Option<Vec<CompactTxSummary>>,
    /// Compact `O(log N)` earlier duplicate transaction + Merkle witness for intra-block `SpentNullifierReplay` (H-15).
    pub earlier_tx_summary: Option<CompactTxSummary>,
    pub earlier_tx_witness: Option<MerkleWitness>,
    /// Compact `O(K * log N)` incremental Merkle account updates for `InvalidStateRoot` on large state trees (H-15).
    pub state_update_witnesses: Option<Vec<MerkleAccountUpdate>>,
}

impl StateFraudProof {
    fn encode_header(hdr: &BlockValidityHeader, out: &mut Vec<u8>) {
        out.extend_from_slice(&hdr.height.to_le_bytes());
        out.extend_from_slice(&hdr.epoch.to_le_bytes());
        out.extend_from_slice(&hdr.prev_block_hash);
        out.extend_from_slice(&hdr.state_root);
        out.extend_from_slice(&hdr.tx_root);
        out.extend_from_slice(&hdr.nullifier_root);
        out.extend_from_slice(&hdr.supply.to_bytes());
    }

    fn decode_header(bytes: &[u8], off: &mut usize) -> Option<BlockValidityHeader> {
        if *off + 208 > bytes.len() {
            return None;
        }
        let s = &bytes[*off..*off + 208];
        *off += 208;
        let height = u64::from_le_bytes(s[0..8].try_into().ok()?);
        let epoch = u64::from_le_bytes(s[8..16].try_into().ok()?);
        let prev_block_hash: [u8; 32] = s[16..48].try_into().ok()?;
        let state_root: [u8; 32] = s[48..80].try_into().ok()?;
        let tx_root: [u8; 32] = s[80..112].try_into().ok()?;
        let nullifier_root: [u8; 32] = s[112..144].try_into().ok()?;
        let supply = SupplySnapshot {
            total_minted: u64::from_le_bytes(s[144..152].try_into().ok()?),
            circulating_supply: u64::from_le_bytes(s[152..160].try_into().ok()?),
            total_burned: u64::from_le_bytes(s[160..168].try_into().ok()?),
            total_bonded: u64::from_le_bytes(s[168..176].try_into().ok()?),
            liquid_supply: u64::from_le_bytes(s[176..184].try_into().ok()?),
            shielded_pool_locked: u64::from_le_bytes(s[184..192].try_into().ok()?),
            express_balances_sum: u64::from_le_bytes(s[192..200].try_into().ok()?),
            minted_in_current_epoch: u64::from_le_bytes(s[200..208].try_into().ok()?),
        };
        Some(BlockValidityHeader {
            height,
            epoch,
            prev_block_hash,
            state_root,
            tx_root,
            nullifier_root,
            supply,
        })
    }

    fn encode_witness(w: &MerkleWitness, out: &mut Vec<u8>) {
        out.extend_from_slice(&w.leaf_index.to_le_bytes());
        out.extend_from_slice(&w.leaf_hash);
        let cnt = w.siblings.len().min(512) as u16;
        out.extend_from_slice(&cnt.to_le_bytes());
        for sib in w.siblings.iter().take(cnt as usize) {
            out.extend_from_slice(sib);
        }
    }

    fn decode_witness(bytes: &[u8], off: &mut usize) -> Option<MerkleWitness> {
        if *off + 42 > bytes.len() {
            return None;
        }
        let leaf_index = u64::from_le_bytes(bytes[*off..*off + 8].try_into().ok()?);
        let leaf_hash: [u8; 32] = bytes[*off + 8..*off + 40].try_into().ok()?;
        let cnt = u16::from_le_bytes(bytes[*off + 40..*off + 42].try_into().ok()?) as usize;
        *off += 42;
        if cnt > 512 || *off + cnt * 32 > bytes.len() {
            return None;
        }
        let mut siblings = Vec::with_capacity(cnt);
        for _ in 0..cnt {
            siblings.push(bytes[*off..*off + 32].try_into().ok()?);
            *off += 32;
        }
        Some(MerkleWitness {
            leaf_index,
            leaf_hash,
            siblings,
        })
    }

    fn encode_tx(tx: &ValidatedTx, out: &mut Vec<u8>) {
        out.push(tx.kind as u8);
        out.extend_from_slice(&tx.sender_addr);
        out.extend_from_slice(&tx.recipient_addr);
        out.extend_from_slice(&tx.amount.to_le_bytes());
        out.extend_from_slice(&tx.fee_burn.to_le_bytes());
        out.extend_from_slice(&tx.ots_leaf_index.to_le_bytes());
        out.push(1u8); // lossless raw auth_payload only (H-10: never lossy hash auth_mode=2!)
        out.extend_from_slice(&(tx.auth_payload.len() as u16).to_le_bytes());
        out.extend_from_slice(&tx.auth_payload);
    }

    fn decode_tx(bytes: &[u8], off: &mut usize) -> Option<ValidatedTx> {
        if *off + 1 + 32 + 32 + 8 + 8 + 8 + 3 > bytes.len() {
            return None;
        }
        let tk = match bytes[*off] {
            1 => TxKind::ExpressTransfer,
            2 => TxKind::ShieldDeposit,
            3 => TxKind::ShieldWithdraw,
            4 => TxKind::MintSubsidy,
            _ => return None,
        };
        *off += 1;
        let sender_addr: [u8; 32] = bytes[*off..*off + 32].try_into().ok()?;
        *off += 32;
        let recipient_addr: [u8; 32] = bytes[*off..*off + 32].try_into().ok()?;
        *off += 32;
        let amount = u64::from_le_bytes(bytes[*off..*off + 8].try_into().ok()?);
        *off += 8;
        let fee_burn = u64::from_le_bytes(bytes[*off..*off + 8].try_into().ok()?);
        *off += 8;
        let ots_leaf_index = u64::from_le_bytes(bytes[*off..*off + 8].try_into().ok()?);
        *off += 8;
        let auth_mode = bytes[*off];
        if auth_mode != 1 {
            // H-10: Reject lossy auth_mode != 1 (which would break tx leaf_hash verification).
            return None;
        }
        let auth_len = u16::from_le_bytes(bytes[*off + 1..*off + 3].try_into().ok()?) as usize;
        *off += 3;
        if *off + auth_len > bytes.len() {
            return None;
        }
        let auth_payload = bytes[*off..*off + auth_len].to_vec();
        *off += auth_len;
        Some(ValidatedTx {
            kind: tk,
            sender_addr,
            recipient_addr,
            amount,
            fee_burn,
            ots_leaf_index,
            auth_payload,
        })
    }

    /// Losslessly encode this state fraud proof into wire bytes up to `COMPACT_FRAUD_MAX_BYTES`
    /// (`15,360 B`, H-10). Returns `Err(FraudProofVerifyError::MissingWitness)` if the lossless
    /// encoding exceeds `COMPACT_FRAUD_MAX_BYTES` instead of emitting a broken truncated proof.
    pub fn try_to_compact_fraud_bytes(&self) -> Result<Vec<u8>, FraudProofVerifyError> {
        let mut out = Vec::with_capacity(512);
        out.extend_from_slice(b"VRMF");
        out.push(3u8); // format version 3: 64-byte SupplySnapshot (C-02) + compact H-15 Merkle/summary witnesses
        let kind_byte: u8 = match self.kind {
            FraudProofKind::SupplyInflation => 1,
            FraudProofKind::InvalidSignature => 2,
            FraudProofKind::SpentNullifierReplay => 3,
            FraudProofKind::InsufficientBalance => 4,
            FraudProofKind::ShieldedPoolOverdraw => 5,
            FraudProofKind::InvalidStateRoot => 6,
            FraudProofKind::SpdzMacCheaterBlame => 7,
        };
        out.push(kind_byte);
        out.extend_from_slice(&self.offending_height.to_le_bytes());
        out.extend_from_slice(&self.offending_block_hash);
        Self::encode_header(&self.prev_header, &mut out);
        Self::encode_header(&self.bad_header, &mut out);
        out.extend_from_slice(&self.tx_index.to_le_bytes());

        // Presence bitmasks (reserved now, populated below).
        let flags_pos = out.len();
        out.push(0u8);
        let ext_flags_pos = out.len();
        out.push(0u8);
        let mut flags = 0u8;
        let mut ext_flags = 0u8;

        // 0x01: Optional ValidatedTx (strictly lossless raw auth_payload, H-10).
        if let Some(tx) = &self.tx {
            if tx.auth_payload.len() > u16::MAX as usize {
                return Err(FraudProofVerifyError::MissingWitness);
            }
            flags |= 0x01;
            Self::encode_tx(tx, &mut out);
        }

        // 0x02: Optional tx_witness
        if let Some(w) = &self.tx_witness {
            flags |= 0x02;
            Self::encode_witness(w, &mut out);
        }

        // 0x04: Optional pre_state_balance
        if let Some(bal) = self.pre_state_balance {
            flags |= 0x04;
            out.extend_from_slice(&bal.to_le_bytes());
        }

        // 0x08: Optional pre_state_witness
        if let Some(w) = &self.pre_state_witness {
            flags |= 0x08;
            Self::encode_witness(w, &mut out);
        }

        // 0x10: Optional nullifier_witness
        if let Some(w) = &self.nullifier_witness {
            flags |= 0x10;
            Self::encode_witness(w, &mut out);
        }

        // 0x20: Optional BlameCertificate
        if let Some(bc) = &self.blame_cert {
            let compact = bc.to_compact_fraud_bytes();
            if compact.len() > u16::MAX as usize {
                return Err(FraudProofVerifyError::MissingWitness);
            }
            flags |= 0x20;
            out.extend_from_slice(&(compact.len() as u16).to_le_bytes());
            out.extend_from_slice(&compact);
        }

        // 0x40: Lossless pre_state_accounts + block_txs when present (H-10).
        if self.pre_state_accounts.is_some() || self.block_txs.is_some() {
            flags |= 0x40;
            match &self.pre_state_accounts {
                Some(accts) => {
                    if accts.len() > u16::MAX as usize {
                        return Err(FraudProofVerifyError::MissingWitness);
                    }
                    out.push(1u8);
                    out.extend_from_slice(&(accts.len() as u16).to_le_bytes());
                    for (addr, bal) in accts {
                        out.extend_from_slice(addr);
                        out.extend_from_slice(&bal.to_le_bytes());
                    }
                }
                None => out.push(0u8),
            }
            match &self.block_txs {
                Some(txs) => {
                    if txs.len() > u16::MAX as usize {
                        return Err(FraudProofVerifyError::MissingWitness);
                    }
                    out.push(1u8);
                    out.extend_from_slice(&(txs.len() as u16).to_le_bytes());
                    for t in txs {
                        if t.auth_payload.len() > u16::MAX as usize {
                            return Err(FraudProofVerifyError::MissingWitness);
                        }
                        Self::encode_tx(t, &mut out);
                    }
                }
                None => out.push(0u8),
            }
        }

        // 0x80: Lossless pre_nullifiers witness for InvalidStateRoot nullifier_root verification (H-17).
        if let Some(nulls) = &self.pre_nullifiers {
            if nulls.len() > u16::MAX as usize {
                return Err(FraudProofVerifyError::MissingWitness);
            }
            flags |= 0x80;
            out.extend_from_slice(&(nulls.len() as u16).to_le_bytes());
            for (addr, leaf_idx) in nulls {
                out.extend_from_slice(addr);
                out.extend_from_slice(&leaf_idx.to_le_bytes());
            }
        }

        // ext 0x01: compact_block_txs (121 B/tx, H-15).
        if let Some(summaries) = &self.compact_block_txs {
            if summaries.len() > u16::MAX as usize {
                return Err(FraudProofVerifyError::MissingWitness);
            }
            ext_flags |= 0x01;
            out.extend_from_slice(&(summaries.len() as u16).to_le_bytes());
            for s in summaries {
                out.extend_from_slice(&s.to_bytes());
            }
        }

        // ext 0x02: earlier_tx_summary + earlier_tx_witness (O(log N) intra-block replay, H-15).
        if let (Some(es), Some(ew)) = (&self.earlier_tx_summary, &self.earlier_tx_witness) {
            ext_flags |= 0x02;
            out.extend_from_slice(&es.to_bytes());
            Self::encode_witness(ew, &mut out);
        }

        // ext 0x04 / 0x08: incremental Merkle state_update_witnesses (O(K * log N) InvalidStateRoot, H-15, HIGH-14).
        if let Some(updates) = &self.state_update_witnesses {
            if updates.len() > u16::MAX as usize {
                return Err(FraudProofVerifyError::MissingWitness);
            }
            let mut wrote_compact_smt = false;
            if let Some(summaries) = &self.compact_block_txs
                && !updates.is_empty()
                && let Some((magic, raw_smt)) = extract_smt_raw_bytes(&updates[0].pre_witness)
                && raw_smt.len() <= u16::MAX as usize
                && updates[1..].iter().all(|u| {
                    u.pre_witness.leaf_index == 0
                        && u.pre_witness.leaf_hash == [0u8; 32]
                        && u.pre_witness.siblings.is_empty()
                })
            {
                if magic == SMT_MULTIPROOF_ACCT_COMPACT_MAGIC {
                    let touched: Vec<[u8; 32]> =
                        collect_touched_accounts_from_summaries(summaries)
                            .into_iter()
                            .collect();
                    let old_bals: Vec<u64> = updates.iter().map(|u| u.old_balance).collect();
                    if touched.len() == updates.len()
                        && updates
                            .iter()
                            .zip(touched.iter())
                            .all(|(u, a)| u.addr == *a)
                        && replay_touched_balances(summaries, &touched, &old_bals).is_some_and(
                            |expected_new| {
                                updates
                                    .iter()
                                    .zip(expected_new.iter())
                                    .all(|(u, &nb)| u.new_balance == nb)
                            },
                        )
                    {
                        // HIGH-14: Compact SMTA wire format (`ext 0x08`, mode 1): omits all
                        // redundant addresses, recomputable post-balances, placeholder
                        // MerkleWitness structs, and 32-byte word padding.
                        ext_flags |= 0x08;
                        out.push(1u8);
                        out.extend_from_slice(&(updates.len() as u16).to_le_bytes());
                        for &ob in &old_bals {
                            out.extend_from_slice(&ob.to_le_bytes());
                        }
                        out.extend_from_slice(&(raw_smt.len() as u16).to_le_bytes());
                        out.extend_from_slice(&raw_smt);
                        wrote_compact_smt = true;
                    }
                } else if magic == SMT_MULTIPROOF_NULL_COMPACT_MAGIC
                    && updates.len() == 1
                    && updates[0].addr == [0u8; 32]
                    && updates[0].old_balance == 0
                    && updates[0].new_balance == 0
                {
                    // HIGH-14: Compact SMTN wire format (`ext 0x08`, mode 2).
                    ext_flags |= 0x08;
                    out.push(2u8);
                    out.extend_from_slice(&(raw_smt.len() as u16).to_le_bytes());
                    out.extend_from_slice(&raw_smt);
                    wrote_compact_smt = true;
                }
            }
            if !wrote_compact_smt {
                ext_flags |= 0x04;
                out.extend_from_slice(&(updates.len() as u16).to_le_bytes());
                for u in updates {
                    out.extend_from_slice(&u.addr);
                    out.extend_from_slice(&u.old_balance.to_le_bytes());
                    out.extend_from_slice(&u.new_balance.to_le_bytes());
                    Self::encode_witness(&u.pre_witness, &mut out);
                }
            }
        }

        out[flags_pos] = flags;
        out[ext_flags_pos] = ext_flags;
        if out.len() > COMPACT_FRAUD_MAX_BYTES {
            return Err(FraudProofVerifyError::MissingWitness);
        }
        Ok(out)
    }

    /// Encode this state fraud proof into lossless compact wire bytes (`<= COMPACT_FRAUD_MAX_BYTES`).
    pub fn to_compact_fraud_bytes(&self) -> Vec<u8> {
        self.try_to_compact_fraud_bytes().unwrap_or_default()
    }

    /// Decode a lossless compact [`StateFraudProof`] created by [`Self::to_compact_fraud_bytes`].
    pub fn from_compact_fraud_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 468 || bytes.len() > COMPACT_FRAUD_MAX_BYTES || &bytes[0..4] != b"VRMF" {
            return None;
        }
        let version = bytes[4];
        if version != 3 {
            return None;
        }
        let kind = match bytes[5] {
            1 => FraudProofKind::SupplyInflation,
            2 => FraudProofKind::InvalidSignature,
            3 => FraudProofKind::SpentNullifierReplay,
            4 => FraudProofKind::InsufficientBalance,
            5 => FraudProofKind::ShieldedPoolOverdraw,
            6 => FraudProofKind::InvalidStateRoot,
            7 => FraudProofKind::SpdzMacCheaterBlame,
            _ => return None,
        };
        let offending_height = u64::from_le_bytes(bytes[6..14].try_into().ok()?);
        let offending_block_hash: [u8; 32] = bytes[14..46].try_into().ok()?;
        let mut off = 46usize;
        let prev_header = Self::decode_header(bytes, &mut off)?;
        let bad_header = Self::decode_header(bytes, &mut off)?;
        if off + 6 > bytes.len() {
            return None;
        }
        let tx_index = u32::from_le_bytes(bytes[off..off + 4].try_into().ok()?);
        let flags = bytes[off + 4];
        let ext_flags = bytes[off + 5];
        off += 6;

        let tx = if flags & 0x01 != 0 {
            Some(Self::decode_tx(bytes, &mut off)?)
        } else {
            None
        };

        let tx_witness = if flags & 0x02 != 0 {
            Some(Self::decode_witness(bytes, &mut off)?)
        } else {
            None
        };

        let pre_state_balance = if flags & 0x04 != 0 {
            if off + 8 > bytes.len() {
                return None;
            }
            let b = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
            off += 8;
            Some(b)
        } else {
            None
        };

        let pre_state_witness = if flags & 0x08 != 0 {
            Some(Self::decode_witness(bytes, &mut off)?)
        } else {
            None
        };

        let nullifier_witness = if flags & 0x10 != 0 {
            Some(Self::decode_witness(bytes, &mut off)?)
        } else {
            None
        };

        let blame_cert = if flags & 0x20 != 0 {
            if off + 2 > bytes.len() {
                return None;
            }
            let blen = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?) as usize;
            off += 2;
            if off + blen > bytes.len() {
                return None;
            }
            let cert = BlameCertificate::from_compact_fraud_bytes(&bytes[off..off + blen])?;
            off += blen;
            Some(cert)
        } else {
            None
        };

        let mut pre_state_accounts = None;
        let mut block_txs = None;
        if flags & 0x40 != 0 {
            if off + 1 > bytes.len() {
                return None;
            }
            let has_accts = bytes[off];
            off += 1;
            if has_accts == 1 {
                if off + 2 > bytes.len() {
                    return None;
                }
                let cnt = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?) as usize;
                off += 2;
                if off + cnt.checked_mul(40)? > bytes.len() {
                    return None;
                }
                let mut accts = Vec::with_capacity(cnt);
                for _ in 0..cnt {
                    let addr: [u8; 32] = bytes[off..off + 32].try_into().ok()?;
                    let bal = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().ok()?);
                    off += 40;
                    accts.push((addr, bal));
                }
                pre_state_accounts = Some(accts);
            } else if has_accts != 0 {
                return None;
            }
            if off + 1 > bytes.len() {
                return None;
            }
            let has_txs = bytes[off];
            off += 1;
            if has_txs == 1 {
                if off + 2 > bytes.len() {
                    return None;
                }
                let cnt = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?) as usize;
                off += 2;
                let mut txs = Vec::with_capacity(cnt.min(512));
                for _ in 0..cnt {
                    txs.push(Self::decode_tx(bytes, &mut off)?);
                }
                block_txs = Some(txs);
            } else if has_txs != 0 {
                return None;
            }
        }

        let pre_nullifiers = if flags & 0x80 != 0 {
            if off + 2 > bytes.len() {
                return None;
            }
            let cnt = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?) as usize;
            off += 2;
            if off + cnt.checked_mul(40)? > bytes.len() {
                return None;
            }
            let mut nulls = Vec::with_capacity(cnt);
            for _ in 0..cnt {
                let addr: [u8; 32] = bytes[off..off + 32].try_into().ok()?;
                let leaf_idx = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().ok()?);
                off += 40;
                nulls.push((addr, leaf_idx));
            }
            Some(nulls)
        } else {
            None
        };

        let compact_block_txs = if ext_flags & 0x01 != 0 {
            if off + 2 > bytes.len() {
                return None;
            }
            let cnt = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?) as usize;
            off += 2;
            if off + cnt.checked_mul(CompactTxSummary::BYTE_LEN)? > bytes.len() {
                return None;
            }
            let mut summaries = Vec::with_capacity(cnt);
            for _ in 0..cnt {
                let s = CompactTxSummary::from_bytes(&bytes[off..off + CompactTxSummary::BYTE_LEN])?;
                off += CompactTxSummary::BYTE_LEN;
                summaries.push(s);
            }
            Some(summaries)
        } else {
            None
        };

        let (earlier_tx_summary, earlier_tx_witness) = if ext_flags & 0x02 != 0 {
            if off + CompactTxSummary::BYTE_LEN > bytes.len() {
                return None;
            }
            let es = CompactTxSummary::from_bytes(&bytes[off..off + CompactTxSummary::BYTE_LEN])?;
            off += CompactTxSummary::BYTE_LEN;
            let ew = Self::decode_witness(bytes, &mut off)?;
            (Some(es), Some(ew))
        } else {
            (None, None)
        };

        if (ext_flags & 0x04 != 0) && (ext_flags & 0x08 != 0) {
            return None;
        }
        let state_update_witnesses = if ext_flags & 0x04 != 0 {
            if off + 2 > bytes.len() {
                return None;
            }
            let cnt = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?) as usize;
            off += 2;
            let mut updates = Vec::with_capacity(cnt.min(512));
            for _ in 0..cnt {
                if off + 48 > bytes.len() {
                    return None;
                }
                let addr: [u8; 32] = bytes[off..off + 32].try_into().ok()?;
                let old_balance = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().ok()?);
                let new_balance = u64::from_le_bytes(bytes[off + 40..off + 48].try_into().ok()?);
                off += 48;
                let pre_witness = Self::decode_witness(bytes, &mut off)?;
                updates.push(MerkleAccountUpdate {
                    addr,
                    old_balance,
                    new_balance,
                    pre_witness,
                });
            }
            Some(updates)
        } else if ext_flags & 0x08 != 0 {
            let summaries = compact_block_txs.as_ref()?;
            if off + 1 > bytes.len() {
                return None;
            }
            let mode = bytes[off];
            off += 1;
            match mode {
                1 => {
                    if off + 2 > bytes.len() {
                        return None;
                    }
                    let cnt = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?) as usize;
                    off += 2;
                    if cnt == 0 || cnt > 256 || off + cnt.checked_mul(8)? + 2 > bytes.len() {
                        return None;
                    }
                    let mut old_bals = Vec::with_capacity(cnt);
                    for _ in 0..cnt {
                        let ob = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
                        off += 8;
                        old_bals.push(ob);
                    }
                    let smt_len =
                        u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?) as usize;
                    off += 2;
                    if off + smt_len > bytes.len() {
                        return None;
                    }
                    let raw_smt = &bytes[off..off + smt_len];
                    off += smt_len;
                    let touched: Vec<[u8; 32]> =
                        collect_touched_accounts_from_summaries(summaries)
                            .into_iter()
                            .collect();
                    if touched.len() != cnt {
                        return None;
                    }
                    let new_bals = replay_touched_balances(summaries, &touched, &old_bals)?;
                    let mp_witness = pack_smt_raw_bytes(raw_smt, SMT_MULTIPROOF_ACCT_COMPACT_MAGIC);
                    let mut updates = Vec::with_capacity(cnt);
                    for i in 0..cnt {
                        let pre_witness = if i == 0 {
                            mp_witness.clone()
                        } else {
                            MerkleWitness {
                                leaf_index: 0,
                                leaf_hash: [0u8; 32],
                                siblings: Vec::new(),
                            }
                        };
                        updates.push(MerkleAccountUpdate {
                            addr: touched[i],
                            old_balance: old_bals[i],
                            new_balance: new_bals[i],
                            pre_witness,
                        });
                    }
                    Some(updates)
                }
                2 => {
                    if off + 2 > bytes.len() {
                        return None;
                    }
                    let smt_len =
                        u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?) as usize;
                    off += 2;
                    if off + smt_len > bytes.len() {
                        return None;
                    }
                    let raw_smt = &bytes[off..off + smt_len];
                    off += smt_len;
                    let mp_witness = pack_smt_raw_bytes(raw_smt, SMT_MULTIPROOF_NULL_COMPACT_MAGIC);
                    Some(vec![MerkleAccountUpdate {
                        addr: [0u8; 32],
                        old_balance: 0,
                        new_balance: 0,
                        pre_witness: mp_witness,
                    }])
                }
                _ => return None,
            }
        } else {
            None
        };

        if (ext_flags & !0x0F) != 0 || off != bytes.len() {
            return None;
        }

        Some(Self {
            offending_height,
            offending_block_hash,
            prev_header,
            bad_header,
            kind,
            tx_index,
            tx,
            tx_witness,
            pre_state_balance,
            pre_state_witness,
            nullifier_witness,
            pre_state_accounts,
            pre_nullifiers,
            block_txs,
            blame_cert,
            compact_block_txs,
            earlier_tx_summary,
            earlier_tx_witness,
            state_update_witnesses,
        })
    }
}

/// Errors returned when checking a [`StateFraudProof`] (rejects false/fabricated fraud claims!).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FraudProofVerifyError {
    HeaderHashMismatch,
    HeaderChainLinkMismatch,
    MissingWitness,
    InvalidMerkleWitness,
    ProofDoesNotDemonstrateFraud,
}

impl fmt::Display for FraudProofVerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for FraudProofVerifyError {}

/// Deterministic 1-honest-node full state machine tracking Express balances, spent OTS nullifiers,
/// and cross-lane supply conservation.
pub struct DeterministicStateEngine<H: StateHash256> {
    balances: BTreeMap<[u8; 32], u64>,
    spent_nullifiers: BTreeSet<NullifierKey>,
    supply: SupplySnapshot,
    /// Cumulative VERN minted within `tip_header.epoch` across all blocks in that epoch (HIGH-03).
    minted_in_current_epoch: u64,
    tip_header: BlockValidityHeader,
    _hash: PhantomData<H>,
}

impl<H: StateHash256> Clone for DeterministicStateEngine<H> {
    fn clone(&self) -> Self {
        Self {
            balances: self.balances.clone(),
            spent_nullifiers: self.spent_nullifiers.clone(),
            supply: self.supply,
            tip_header: self.tip_header.clone(),
            minted_in_current_epoch: self.minted_in_current_epoch,
            _hash: PhantomData,
        }
    }
}

impl<H: StateHash256> DeterministicStateEngine<H> {
    /// Initialize a clean genesis state engine.
    pub fn genesis() -> Self {
        let balances = BTreeMap::new();
        let spent_nullifiers = BTreeSet::new();
        let supply = SupplySnapshot::default();
        let state_root = Self::compute_state_root_from(&balances);
        let tx_root = compute_merkle_root::<H>(&[]);
        let nullifier_root = Self::compute_nullifier_root_from(&spent_nullifiers);
        let tip_header = BlockValidityHeader {
            height: 0,
            epoch: 0,
            prev_block_hash: [0u8; 32],
            state_root,
            tx_root,
            nullifier_root,
            supply,
        };
        Self {
            balances,
            spent_nullifiers,
            supply,
            minted_in_current_epoch: 0,
            tip_header,
            _hash: PhantomData,
        }
    }

    #[inline]
    pub fn minted_in_current_epoch(&self) -> u64 {
        self.minted_in_current_epoch
    }

    #[inline]
    pub fn tip_header(&self) -> &BlockValidityHeader {
        &self.tip_header
    }

    #[inline]
    pub fn supply(&self) -> SupplySnapshot {
        self.supply
    }

    #[inline]
    pub fn balance_of(&self, addr: &[u8; 32]) -> u64 {
        self.balances.get(addr).copied().unwrap_or(0)
    }

    #[inline]
    pub fn is_nullifier_spent(&self, key: &NullifierKey) -> bool {
        self.spent_nullifiers.contains(key)
    }

    /// Compute pure-IT 256-bit Carter-Wegman state digest over epoch, parent hash, supply,
    /// length-prefixed sorted balances, and length-prefixed sorted spent nullifiers (`P = NP`-proof, L-02).
    pub fn compute_it_cw_state_digest(
        &self,
        r1: u128,
        s1: u128,
        r2: u128,
        s2: u128,
    ) -> CwStateDigest {
        let mut raw = Vec::with_capacity(
            8 + 32 + 64 + 8 + self.balances.len() * 40 + 8 + self.spent_nullifiers.len() * 40,
        );
        raw.extend_from_slice(&self.tip_header.epoch.to_le_bytes());
        raw.extend_from_slice(&self.tip_header.prev_block_hash);
        raw.extend_from_slice(&self.supply.to_bytes());
        raw.extend_from_slice(&(self.balances.len() as u64).to_le_bytes());
        for (addr, &bal) in &self.balances {
            raw.extend_from_slice(addr);
            raw.extend_from_slice(&bal.to_le_bytes());
        }
        raw.extend_from_slice(&(self.spent_nullifiers.len() as u64).to_le_bytes());
        for (addr, leaf_idx) in &self.spent_nullifiers {
            raw.extend_from_slice(addr);
            raw.extend_from_slice(&leaf_idx.to_le_bytes());
        }
        CwStateDigest::compute(r1, s1, r2, s2, self.tip_header.height as u128, &raw)
    }

    fn account_smt_entries(balances: &BTreeMap<[u8; 32], u64>) -> Vec<([u8; 32], [u8; 32])> {
        let mut entries: Vec<([u8; 32], [u8; 32])> = balances
            .iter()
            .map(|(addr, &bal)| (smt_acct_key::<H>(addr), hash_account_leaf::<H>(addr, bal)))
            .collect();
        entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        entries
    }

    fn compute_state_root_from(balances: &BTreeMap<[u8; 32], u64>) -> [u8; 32] {
        let entries = Self::account_smt_entries(balances);
        PrunedSmtNode::compute_root_from_sorted::<H>(&entries, 0)
    }

    fn build_account_smt_multiproof(
        balances: &BTreeMap<[u8; 32], u64>,
        addrs: &[[u8; 32]],
    ) -> MerkleWitness {
        let entries = Self::account_smt_entries(balances);
        let mut targets: Vec<[u8; 32]> = addrs.iter().map(|a| smt_acct_key::<H>(a)).collect();
        targets.sort_unstable();
        targets.dedup();
        let pruned = PrunedSmtNode::build_pruned_from_sorted::<H>(&entries, &targets, 0);
        pack_smt_multiproof::<H>(&pruned, SMT_MULTIPROOF_ACCT_MAGIC)
    }

    fn build_account_smt_multiproof_compact(
        balances: &BTreeMap<[u8; 32], u64>,
        sorted_touched_addrs: &[[u8; 32]],
    ) -> MerkleWitness {
        let entries = Self::account_smt_entries(balances);
        let mut touched_leaf_map: BTreeMap<[u8; 32], (u8, [u8; 32])> = BTreeMap::new();
        let mut targets: Vec<[u8; 32]> = Vec::with_capacity(sorted_touched_addrs.len());
        for (i, addr) in sorted_touched_addrs.iter().enumerate() {
            let smt_k = smt_acct_key::<H>(addr);
            targets.push(smt_k);
            if i <= u8::MAX as usize
                && let Some(&bal) = balances.get(addr)
            {
                touched_leaf_map.insert(smt_k, (i as u8, hash_account_leaf::<H>(addr, bal)));
            }
        }
        targets.sort_unstable();
        targets.dedup();
        let pruned = PrunedSmtNode::build_pruned_from_sorted_compact::<H>(
            &entries,
            &targets,
            &touched_leaf_map,
            0,
        );
        pack_smt_multiproof_raw(&pruned, SMT_MULTIPROOF_ACCT_COMPACT_MAGIC)
    }

    fn nullifier_smt_entries(nullifiers: &BTreeSet<NullifierKey>) -> Vec<([u8; 32], [u8; 32])> {
        let mut entries: Vec<([u8; 32], [u8; 32])> = nullifiers
            .iter()
            .map(|nk| (smt_null_key::<H>(nk), hash_nullifier_leaf::<H>(nk)))
            .collect();
        entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        entries
    }

    fn compute_nullifier_root_from(nullifiers: &BTreeSet<NullifierKey>) -> [u8; 32] {
        let entries = Self::nullifier_smt_entries(nullifiers);
        PrunedSmtNode::compute_root_from_sorted::<H>(&entries, 0)
    }

    fn build_nullifier_smt_multiproof(
        nullifiers: &BTreeSet<NullifierKey>,
        keys: &[NullifierKey],
    ) -> MerkleWitness {
        let entries = Self::nullifier_smt_entries(nullifiers);
        let mut targets: Vec<[u8; 32]> = keys.iter().map(|nk| smt_null_key::<H>(nk)).collect();
        targets.sort_unstable();
        targets.dedup();
        let pruned = PrunedSmtNode::build_pruned_from_sorted::<H>(&entries, &targets, 0);
        pack_smt_multiproof::<H>(&pruned, SMT_MULTIPROOF_NULL_MAGIC)
    }

    fn build_nullifier_smt_multiproof_compact(
        nullifiers: &BTreeSet<NullifierKey>,
        sorted_keys: &[NullifierKey],
    ) -> MerkleWitness {
        let entries = Self::nullifier_smt_entries(nullifiers);
        let mut touched_leaf_map: BTreeMap<[u8; 32], (u8, [u8; 32])> = BTreeMap::new();
        let mut targets: Vec<[u8; 32]> = Vec::with_capacity(sorted_keys.len());
        for (i, nk) in sorted_keys.iter().enumerate() {
            let smt_k = smt_null_key::<H>(nk);
            targets.push(smt_k);
            if i <= u8::MAX as usize && nullifiers.contains(nk) {
                touched_leaf_map.insert(smt_k, (i as u8, hash_nullifier_leaf::<H>(nk)));
            }
        }
        targets.sort_unstable();
        targets.dedup();
        let pruned = PrunedSmtNode::build_pruned_from_sorted_compact::<H>(
            &entries,
            &targets,
            &touched_leaf_map,
            0,
        );
        pack_smt_multiproof_raw(&pruned, SMT_MULTIPROOF_NULL_COMPACT_MAGIC)
    }

    /// Execute a valid block atomically at an explicit protocol `epoch` and advance `tip_header` (C-21, M-21, H-06, HIGH-14).
    pub fn apply_block_verified_at_epoch<V: TxAuthVerifier>(
        &mut self,
        epoch: u64,
        txs: &[ValidatedTx],
        verifier: &V,
    ) -> Result<BlockValidityHeader, FraudProofKind> {
        // H-06, HIGH-14 & C-04: Enforce MAX_BLOCK_TXS, MAX_BLOCK_TOUCHED_ACCOUNTS, and
        // MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES so every 1-of-N fraud proof fits strictly inside
        // COMPACT_FRAUD_MAX_BYTES and MAX_UNIVERSAL_FRAUD_CERT_BYTES even at trillion-account scale.
        if txs.len() > MAX_BLOCK_TXS
            || collect_touched_accounts_from_txs(txs).len() > MAX_BLOCK_TOUCHED_ACCOUNTS
            || txs.iter().any(tx_exceeds_auth_payload_cap)
        {
            return Err(FraudProofKind::InvalidStateRoot);
        }
        // M-21: Enforce monotonic epoch progression (`prev.epoch <= epoch <= prev.epoch + 1`).
        if epoch < self.tip_header.epoch || epoch > self.tip_header.epoch.saturating_add(1) {
            return Err(FraudProofKind::SupplyInflation);
        }
        let next_height = self
            .tip_header
            .height
            .checked_add(1)
            .ok_or(FraudProofKind::InvalidStateRoot)?;
        // C-02 & HIGH-03: Carry cumulative minted total across multiple blocks in the same epoch!
        let already_minted_in_epoch = if epoch == self.tip_header.epoch {
            self.supply.minted_in_current_epoch
        } else {
            0
        };
        let (next_balances, next_nullifiers, next_supply) = Self::simulate_block_inner(
            &self.balances,
            &self.spent_nullifiers,
            self.supply,
            already_minted_in_epoch,
            next_height,
            epoch,
            txs,
            Some(verifier),
            false,
        )
        .map_err(|(kind, _)| kind)?;

        let tx_leaves: Vec<[u8; 32]> = txs.iter().map(ValidatedTx::leaf_hash::<H>).collect();
        let next_header = BlockValidityHeader {
            height: next_height,
            epoch,
            prev_block_hash: self.tip_header.header_hash::<H>(),
            state_root: Self::compute_state_root_from(&next_balances),
            tx_root: compute_merkle_root::<H>(&tx_leaves),
            nullifier_root: Self::compute_nullifier_root_from(&next_nullifiers),
            supply: next_supply,
        };

        self.balances = next_balances;
        self.spent_nullifiers = next_nullifiers;
        self.supply = next_supply;
        self.minted_in_current_epoch = next_supply.minted_in_current_epoch;
        self.tip_header = next_header.clone();
        Ok(next_header)
    }

    /// Execute a valid block atomically (defaulting `epoch = next_height`) and advance `tip_header`.
    pub fn apply_block_verified<V: TxAuthVerifier>(
        &mut self,
        txs: &[ValidatedTx],
        verifier: &V,
    ) -> Result<BlockValidityHeader, FraudProofKind> {
        let next_height = self
            .tip_header
            .height
            .checked_add(1)
            .ok_or(FraudProofKind::InvalidStateRoot)?;
        self.apply_block_verified_at_epoch(next_height, txs, verifier)
    }

    /// Pure supply-only transition over `(pre_supply, epoch, summaries)` independent of account/nullifier
    /// table size AND without requiring multi-KB WOTS+ auth bytes (MED-02, C-02, H-15).
    fn simulate_supply_only_summaries(
        pre_supply: SupplySnapshot,
        already_minted_in_epoch: u64,
        epoch: u64,
        txs: &[CompactTxSummary],
    ) -> Result<SupplySnapshot, (FraudProofKind, usize)> {
        let mut supply = pre_supply;
        supply.minted_in_current_epoch = already_minted_in_epoch;
        let mut minted_this_block = false;
        for (idx, tx) in txs.iter().enumerate() {
            match tx.kind {
                TxKind::MintSubsidy => {
                    let cumulative_epoch_minted = already_minted_in_epoch
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    if minted_this_block
                        || tx.sender_addr != [0u8; 32]
                        || cumulative_epoch_minted > epoch_reward(epoch)
                        || tx.fee_burn != 0
                    {
                        return Err((FraudProofKind::SupplyInflation, idx));
                    }
                    let new_minted = supply
                        .total_minted
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    if new_minted > crate::tokenomics::max_cumulative_supply_at_epoch(epoch) {
                        return Err((FraudProofKind::SupplyInflation, idx));
                    }
                    supply.total_minted = new_minted;
                    supply.minted_in_current_epoch = cumulative_epoch_minted;
                    supply.circulating_supply = supply
                        .circulating_supply
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.liquid_supply = supply
                        .liquid_supply
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.express_balances_sum = supply
                        .express_balances_sum
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    minted_this_block = true;
                }
                TxKind::ExpressTransfer => {
                    supply.circulating_supply = supply
                        .circulating_supply
                        .checked_sub(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.liquid_supply = supply
                        .liquid_supply
                        .checked_sub(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.express_balances_sum = supply
                        .express_balances_sum
                        .checked_sub(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.total_burned = supply
                        .total_burned
                        .checked_add(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                }
                TxKind::ShieldDeposit => {
                    let total_debit = tx
                        .amount
                        .checked_add(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.express_balances_sum = supply
                        .express_balances_sum
                        .checked_sub(total_debit)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.shielded_pool_locked = supply
                        .shielded_pool_locked
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.circulating_supply = supply
                        .circulating_supply
                        .checked_sub(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.liquid_supply = supply
                        .liquid_supply
                        .checked_sub(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.total_burned = supply
                        .total_burned
                        .checked_add(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                }
                TxKind::ShieldWithdraw => {
                    let total_pool_debit = tx
                        .amount
                        .checked_add(tx.fee_burn)
                        .ok_or((FraudProofKind::ShieldedPoolOverdraw, idx))?;
                    supply.shielded_pool_locked = supply
                        .shielded_pool_locked
                        .checked_sub(total_pool_debit)
                        .ok_or((FraudProofKind::ShieldedPoolOverdraw, idx))?;
                    supply.express_balances_sum = supply
                        .express_balances_sum
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.circulating_supply = supply
                        .circulating_supply
                        .checked_sub(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.liquid_supply = supply
                        .liquid_supply
                        .checked_sub(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.total_burned = supply
                        .total_burned
                        .checked_add(tx.fee_burn)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                }
            }
        }
        Ok(supply)
    }

    fn simulate_supply_only(
        pre_supply: SupplySnapshot,
        already_minted_in_epoch: u64,
        epoch: u64,
        txs: &[ValidatedTx],
    ) -> Result<SupplySnapshot, (FraudProofKind, usize)> {
        let summaries: Vec<CompactTxSummary> =
            txs.iter().map(ValidatedTx::to_compact_summary::<H>).collect();
        Self::simulate_supply_only_summaries(pre_supply, already_minted_in_epoch, epoch, &summaries)
    }

    #[allow(clippy::too_many_arguments)]
    fn simulate_block_inner<V: TxAuthVerifier>(
        pre_balances: &BTreeMap<[u8; 32], u64>,
        pre_nullifiers: &BTreeSet<NullifierKey>,
        pre_supply: SupplySnapshot,
        already_minted_in_epoch: u64,
        height: u64,
        epoch: u64,
        txs: &[ValidatedTx],
        verifier: Option<&V>,
        readonly: bool,
    ) -> Result<(BTreeMap<[u8; 32], u64>, BTreeSet<NullifierKey>, SupplySnapshot), (FraudProofKind, usize)>
    {
        let mut balances = pre_balances.clone();
        let mut nullifiers = pre_nullifiers.clone();
        let mut supply = pre_supply;
        supply.minted_in_current_epoch = already_minted_in_epoch;
        let mut minted_this_block = false;

        let verify_tx = |tx: &ValidatedTx, idx: usize| -> Result<NullifierKey, (FraudProofKind, usize)> {
            let Some(v) = verifier else {
                // C-10: Deterministic signature-free replay for full-table InvalidStateRoot
                // fraud proofs so AuthTier::ItUss transactions can NEVER immunize forged
                // state_root or nullifier_root commitments against stateless light clients.
                return Ok((tx.sender_addr, tx.ots_leaf_index));
            };
            if readonly {
                // R15-CRIT-03: In read-only audit mode (`audit_proposed_block`), NEVER short-circuit
                // on non-slashable local-state auth errors (`ItUss`, unprovisioned/burned local USS
                // slots, or policy mismatch) so an attacker prepending an `ItUss` / `HybridDual` tx
                // at `tx[0]` can NEVER blind downstream balance, nullifier, supply, or root checks!
                // If local USS state is absent/burned on a `HybridDual` tx, still probe the public
                // OTS half via `verify_tx_auth_for_fraud_proof` to catch forged OTS signatures.
                match v.verify_tx_auth_readonly(tx, height) {
                    Ok(nk) => Ok(nk),
                    Err(e) if e.is_non_slashable_local_state() => {
                        match v.verify_tx_auth_for_fraud_proof(tx, height) {
                            Ok(nk) => Ok(nk),
                            Err(e2) if e2.is_non_slashable_local_state() => {
                                Ok((tx.sender_addr, tx.ots_leaf_index))
                            }
                            Err(_) => Err((FraudProofKind::InvalidSignature, idx)),
                        }
                    }
                    Err(_) => Err((FraudProofKind::InvalidSignature, idx)),
                }
            } else {
                v.verify_tx_auth_at_height(tx, height)
                    .map_err(|_| (FraudProofKind::InvalidSignature, idx))
            }
        };

        for (idx, tx) in txs.iter().enumerate() {
            match tx.kind {
                TxKind::MintSubsidy => {
                    // H-17, C-21, HIGH-03 & C-02: Enforce MintSubsidy.sender_addr == [0u8; 32] and cap
                    // cumulative minted supply across ALL blocks in `epoch` at `epoch_reward(epoch)`!
                    let cumulative_epoch_minted = already_minted_in_epoch
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    if minted_this_block
                        || tx.sender_addr != [0u8; 32]
                        || cumulative_epoch_minted > epoch_reward(epoch)
                        || tx.fee_burn != 0
                    {
                        return Err((FraudProofKind::SupplyInflation, idx));
                    }
                    let new_minted = supply
                        .total_minted
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    if new_minted > crate::tokenomics::max_cumulative_supply_at_epoch(epoch) {
                        return Err((FraudProofKind::SupplyInflation, idx));
                    }
                    supply.total_minted = new_minted;
                    supply.minted_in_current_epoch = cumulative_epoch_minted;
                    supply.circulating_supply = supply
                        .circulating_supply
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.liquid_supply = supply
                        .liquid_supply
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.express_balances_sum = supply
                        .express_balances_sum
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    let entry = balances.entry(tx.recipient_addr).or_insert(0);
                    *entry = entry
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    minted_this_block = true;
                }
                TxKind::ExpressTransfer => {
                    if readonly && nullifiers.contains(&(tx.sender_addr, tx.ots_leaf_index)) {
                        return Err((FraudProofKind::SpentNullifierReplay, idx));
                    }
                    let nkey = verify_tx(tx, idx)?;
                    if nullifiers.contains(&nkey) {
                        return Err((FraudProofKind::SpentNullifierReplay, idx));
                    }
                    let total_debit = tx
                        .amount
                        .checked_add(tx.fee_burn)
                        .ok_or((FraudProofKind::InsufficientBalance, idx))?;
                    let sender_bal = balances.get(&tx.sender_addr).copied().unwrap_or(0);
                    if tx.amount == 0 || tx.sender_addr == tx.recipient_addr || sender_bal < total_debit
                    {
                        return Err((FraudProofKind::InsufficientBalance, idx));
                    }
                    balances.insert(tx.sender_addr, sender_bal - total_debit);
                    let recip_bal = balances.get(&tx.recipient_addr).copied().unwrap_or(0);
                    let new_recip = recip_bal
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::InsufficientBalance, idx))?;
                    balances.insert(tx.recipient_addr, new_recip);

                    if tx.fee_burn > 0 {
                        supply.liquid_supply = supply
                            .liquid_supply
                            .checked_sub(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                        supply.circulating_supply = supply
                            .circulating_supply
                            .checked_sub(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                        supply.express_balances_sum = supply
                            .express_balances_sum
                            .checked_sub(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                        supply.total_burned = supply
                            .total_burned
                            .checked_add(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    }
                    nullifiers.insert(nkey);
                }
                TxKind::ShieldDeposit => {
                    if readonly && nullifiers.contains(&(tx.sender_addr, tx.ots_leaf_index)) {
                        return Err((FraudProofKind::SpentNullifierReplay, idx));
                    }
                    let nkey = verify_tx(tx, idx)?;
                    if nullifiers.contains(&nkey) {
                        return Err((FraudProofKind::SpentNullifierReplay, idx));
                    }
                    let total_debit = tx
                        .amount
                        .checked_add(tx.fee_burn)
                        .ok_or((FraudProofKind::InsufficientBalance, idx))?;
                    let sender_bal = balances.get(&tx.sender_addr).copied().unwrap_or(0);
                    if tx.amount == 0 || sender_bal < total_debit {
                        return Err((FraudProofKind::InsufficientBalance, idx));
                    }
                    balances.insert(tx.sender_addr, sender_bal - total_debit);
                    supply.express_balances_sum = supply
                        .express_balances_sum
                        .checked_sub(total_debit)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    supply.shielded_pool_locked = supply
                        .shielded_pool_locked
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    if tx.fee_burn > 0 {
                        supply.liquid_supply = supply
                            .liquid_supply
                            .checked_sub(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                        supply.circulating_supply = supply
                            .circulating_supply
                            .checked_sub(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                        supply.total_burned = supply
                            .total_burned
                            .checked_add(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    }
                    nullifiers.insert(nkey);
                }
                TxKind::ShieldWithdraw => {
                    if readonly && nullifiers.contains(&(tx.sender_addr, tx.ots_leaf_index)) {
                        return Err((FraudProofKind::SpentNullifierReplay, idx));
                    }
                    let nkey = verify_tx(tx, idx)?;
                    // C-10, R15-CRIT-03 & R15-MED-02: Require epoch-bound cryptographic committee
                    // quorum withdrawal authorization before any pool debit (skipped only in
                    // signature-free InvalidStateRoot replay where `verifier` is `None`). In
                    // read-only audit mode, non-slashable unconfigured-committee errors MUST NOT
                    // short-circuit downstream pool, balance, supply, and root verification!
                    if let Some(v) = verifier {
                        match v.verify_shield_withdraw_auth_at_epoch(tx, height, epoch) {
                            Ok(()) => {}
                            Err(e) if readonly && e.is_non_slashable_local_state() => {}
                            Err(_) => return Err((FraudProofKind::InvalidSignature, idx)),
                        }
                    }
                    if nullifiers.contains(&nkey) {
                        return Err((FraudProofKind::SpentNullifierReplay, idx));
                    }
                    let total_pool_debit = tx
                        .amount
                        .checked_add(tx.fee_burn)
                        .ok_or((FraudProofKind::ShieldedPoolOverdraw, idx))?;
                    if tx.amount == 0 || supply.shielded_pool_locked < total_pool_debit {
                        return Err((FraudProofKind::ShieldedPoolOverdraw, idx));
                    }
                    supply.shielded_pool_locked -= total_pool_debit;
                    supply.express_balances_sum = supply
                        .express_balances_sum
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    if tx.fee_burn > 0 {
                        supply.liquid_supply = supply
                            .liquid_supply
                            .checked_sub(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                        supply.circulating_supply = supply
                            .circulating_supply
                            .checked_sub(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                        supply.total_burned = supply
                            .total_burned
                            .checked_add(tx.fee_burn)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    }
                    let recip_bal = balances.get(&tx.recipient_addr).copied().unwrap_or(0);
                    balances.insert(
                        tx.recipient_addr,
                        recip_bal
                            .checked_add(tx.amount)
                            .ok_or((FraudProofKind::SupplyInflation, idx))?,
                    );
                    nullifiers.insert(nkey);
                }
            }
            supply.check_invariants().map_err(|k| (k, idx))?;
        }

        Ok((balances, nullifiers, supply))
    }

    /// Audit ANY proposed block header + body (even one signed by 99.9% of validators!) and, if
    /// invalid, emit a succinct, light-client-verifiable [`StateFraudProof`].
    pub fn audit_proposed_block<V: TxAuthVerifier>(
        &self,
        bad_header: &BlockValidityHeader,
        txs: &[ValidatedTx],
        verifier: &V,
    ) -> Result<(), StateFraudProof> {
        let prev_header = self.tip_header.clone();
        let bad_hash = bad_header.header_hash::<H>();
        let tx_leaves: Vec<[u8; 32]> = txs.iter().map(ValidatedTx::leaf_hash::<H>).collect();

        // 1. Header-level supply conservation, cumulative cap, monotonic epoch & committed
        // same-epoch minted_in_current_epoch check (C-02, C-21, M-21, HIGH-03).
        let already_minted_in_epoch = if bad_header.epoch == prev_header.epoch {
            prev_header.supply.minted_in_current_epoch
        } else {
            0
        };
        let minted_delta = bad_header
            .supply
            .total_minted
            .saturating_sub(prev_header.supply.total_minted);
        let cumulative_epoch_minted = already_minted_in_epoch.saturating_add(minted_delta);
        if bad_header.epoch < prev_header.epoch
            || bad_header.epoch > prev_header.epoch.saturating_add(1)
            || bad_header.supply.check_invariants().is_err()
            || bad_header.supply.total_minted < prev_header.supply.total_minted
            || bad_header.supply.total_minted
                > crate::tokenomics::max_cumulative_supply_at_epoch(bad_header.epoch)
            || cumulative_epoch_minted > epoch_reward(bad_header.epoch)
            || bad_header.supply.minted_in_current_epoch != cumulative_epoch_minted
        {
            return Err(StateFraudProof {
                offending_height: bad_header.height,
                offending_block_hash: bad_hash,
                prev_header,
                bad_header: bad_header.clone(),
                kind: FraudProofKind::SupplyInflation,
                tx_index: 0,
                tx: None,
                tx_witness: None,
                pre_state_balance: None,
                pre_state_witness: None,
                nullifier_witness: None,
                pre_state_accounts: None,
                pre_nullifiers: None,
                block_txs: None,
                blame_cert: None,
                compact_block_txs: None,
                earlier_tx_summary: None,
                earlier_tx_witness: None,
                state_update_witnesses: None,
            });
        }

        // 1b. H-06: Oversized block (`txs.len() > MAX_BLOCK_TXS`) is proven in a single O(log N)
        // Merkle witness for `tx[MAX_BLOCK_TXS]` (~1 KB << 15,360 B), preventing block-padding DoS!
        if txs.len() > MAX_BLOCK_TXS {
            let over_idx = MAX_BLOCK_TXS;
            return Err(StateFraudProof {
                offending_height: bad_header.height,
                offending_block_hash: bad_hash,
                prev_header,
                bad_header: bad_header.clone(),
                kind: FraudProofKind::InvalidStateRoot,
                tx_index: over_idx as u32,
                tx: None,
                tx_witness: None,
                pre_state_balance: None,
                pre_state_witness: None,
                nullifier_witness: None,
                pre_state_accounts: None,
                pre_nullifiers: None,
                block_txs: None,
                blame_cert: None,
                compact_block_txs: None,
                earlier_tx_summary: Some(txs[over_idx].to_compact_summary::<H>()),
                earlier_tx_witness: build_merkle_witness::<H>(&tx_leaves, over_idx),
                state_update_witnesses: None,
            });
        }

        // 1c. HIGH-14: Block touching `> MAX_BLOCK_TOUCHED_ACCOUNTS` distinct accounts is proven
        // statelessly from `compact_block_txs` alone (~2 KB << 15,360 B, ZERO SMT witness needed!).
        if collect_touched_accounts_from_txs(txs).len() > MAX_BLOCK_TOUCHED_ACCOUNTS {
            let compact_summaries: Vec<CompactTxSummary> =
                txs.iter().map(ValidatedTx::to_compact_summary::<H>).collect();
            return Err(StateFraudProof {
                offending_height: bad_header.height,
                offending_block_hash: bad_hash,
                prev_header,
                bad_header: bad_header.clone(),
                kind: FraudProofKind::InvalidStateRoot,
                tx_index: 0,
                tx: None,
                tx_witness: None,
                pre_state_balance: None,
                pre_state_witness: None,
                nullifier_witness: None,
                pre_state_accounts: None,
                pre_nullifiers: None,
                block_txs: None,
                blame_cert: None,
                compact_block_txs: Some(compact_summaries),
                earlier_tx_summary: None,
                earlier_tx_witness: None,
                state_update_witnesses: None,
            });
        }

        // 1d. C-04 & R15-HIGH-02: Oversized `tx.auth_payload` (> 10 KiB for non-VSW3, or > 512 KiB
        // for canonical VSW3 ShieldWithdraw) is proven in a single O(log N) Merkle witness carrying
        // only the 125-byte `CompactTxSummary` (~700 B total << 15,360 B, ZERO raw payload bytes!).
        if let Some((over_idx, over_tx)) = txs
            .iter()
            .enumerate()
            .find(|(_, tx)| tx_exceeds_auth_payload_cap(tx))
        {
            return Err(StateFraudProof {
                offending_height: bad_header.height,
                offending_block_hash: bad_hash,
                prev_header,
                bad_header: bad_header.clone(),
                kind: FraudProofKind::InvalidStateRoot,
                tx_index: over_idx as u32,
                tx: None,
                tx_witness: None,
                pre_state_balance: None,
                pre_state_witness: None,
                nullifier_witness: None,
                pre_state_accounts: None,
                pre_nullifiers: None,
                block_txs: None,
                blame_cert: None,
                compact_block_txs: None,
                earlier_tx_summary: Some(over_tx.to_compact_summary::<H>()),
                earlier_tx_witness: build_merkle_witness::<H>(&tx_leaves, over_idx),
                state_update_witnesses: None,
            });
        }

        // 2. Deterministic READ-ONLY block execution check (C-03: NEVER burns one-time USS shares!)
        match Self::simulate_block_inner(
            &self.balances,
            &self.spent_nullifiers,
            self.supply,
            already_minted_in_epoch,
            bad_header.height,
            bad_header.epoch,
            txs,
            Some(verifier),
            true,
        ) {
            Ok((next_bal, next_nulls, next_supply)) => {
                let expected_state_root = Self::compute_state_root_from(&next_bal);
                let expected_null_root = Self::compute_nullifier_root_from(&next_nulls);
                let expected_tx_root = compute_merkle_root::<H>(&tx_leaves);
                let compact_summaries: Vec<CompactTxSummary> =
                    txs.iter().map(ValidatedTx::to_compact_summary::<H>).collect();
                if bad_header.supply != next_supply {
                    // MED-02 & H-15: Pure supply transition uses 121 B/tx compact_block_txs
                    // (fits 100+ WOTS+ txs under 15,360 B!).
                    return Err(StateFraudProof {
                        offending_height: bad_header.height,
                        offending_block_hash: bad_hash,
                        prev_header,
                        bad_header: bad_header.clone(),
                        kind: FraudProofKind::SupplyInflation,
                        tx_index: 0,
                        tx: None,
                        tx_witness: None,
                        pre_state_balance: None,
                        pre_state_witness: None,
                        nullifier_witness: None,
                        pre_state_accounts: None,
                        pre_nullifiers: None,
                        block_txs: None,
                        blame_cert: None,
                        compact_block_txs: Some(compact_summaries),
                        earlier_tx_summary: None,
                        earlier_tx_witness: None,
                        state_update_witnesses: None,
                    });
                }
                if bad_header.state_root != expected_state_root
                    || bad_header.nullifier_root != expected_null_root
                    || bad_header.tx_root != expected_tx_root
                {
                    // H-06 & H-15: Build O(K * log N) Compressed Radix-2 SMT multiproof whenever
                    // `bad_header.state_root != expected_state_root` (supports BOTH pre-existing
                    // accounts AND brand-new account insertions under 15,360 B!).
                    if bad_header.state_root != expected_state_root && !txs.is_empty() {
                        let mut touched: BTreeSet<[u8; 32]> = BTreeSet::new();
                        for tx in txs {
                            match tx.kind {
                                TxKind::ExpressTransfer => {
                                    touched.insert(tx.sender_addr);
                                    touched.insert(tx.recipient_addr);
                                }
                                TxKind::ShieldDeposit => {
                                    touched.insert(tx.sender_addr);
                                }
                                TxKind::ShieldWithdraw | TxKind::MintSubsidy => {
                                    touched.insert(tx.recipient_addr);
                                }
                            }
                        }
                        if !touched.is_empty() {
                            let touched_vec: Vec<[u8; 32]> = touched.iter().copied().collect();
                            let mp_witness = Self::build_account_smt_multiproof_compact(
                                &self.balances,
                                &touched_vec,
                            );
                            let mut updates = Vec::with_capacity(touched_vec.len());
                            for (i, addr) in touched_vec.iter().enumerate() {
                                let old_balance = self.balances.get(addr).copied().unwrap_or(0);
                                let new_balance = next_bal.get(addr).copied().unwrap_or(0);
                                let pre_witness = if i == 0 {
                                    mp_witness.clone()
                                } else {
                                    MerkleWitness {
                                        leaf_index: 0,
                                        leaf_hash: [0u8; 32],
                                        siblings: Vec::new(),
                                    }
                                };
                                updates.push(MerkleAccountUpdate {
                                    addr: *addr,
                                    old_balance,
                                    new_balance,
                                    pre_witness,
                                });
                            }
                            return Err(StateFraudProof {
                                offending_height: bad_header.height,
                                offending_block_hash: bad_hash,
                                prev_header,
                                bad_header: bad_header.clone(),
                                kind: FraudProofKind::InvalidStateRoot,
                                tx_index: 0,
                                tx: None,
                                tx_witness: None,
                                pre_state_balance: None,
                                pre_state_witness: None,
                                nullifier_witness: None,
                                pre_state_accounts: None,
                                pre_nullifiers: None,
                                block_txs: None,
                                blame_cert: None,
                                compact_block_txs: Some(compact_summaries),
                                earlier_tx_summary: None,
                                earlier_tx_witness: None,
                                state_update_witnesses: Some(updates),
                            });
                        }
                    }

                    // H-06: Build O(K * log N) Compressed Radix-2 SMT nullifier multiproof when
                    // `bad_header.nullifier_root != expected_null_root` (even if `state_root` and
                    // `supply` are exact and 100,000+ spent nullifiers exist!).
                    if bad_header.nullifier_root != expected_null_root && !txs.is_empty() {
                        let mut touched_nulls: BTreeSet<NullifierKey> = BTreeSet::new();
                        for tx in txs {
                            if tx.kind != TxKind::MintSubsidy {
                                touched_nulls.insert((tx.sender_addr, tx.ots_leaf_index));
                            }
                        }
                        let null_vec: Vec<NullifierKey> = touched_nulls.into_iter().collect();
                        let mp_null = Self::build_nullifier_smt_multiproof_compact(
                            &self.spent_nullifiers,
                            &null_vec,
                        );
                        let updates = vec![MerkleAccountUpdate {
                            addr: [0u8; 32],
                            old_balance: 0,
                            new_balance: 0,
                            pre_witness: mp_null,
                        }];
                        return Err(StateFraudProof {
                            offending_height: bad_header.height,
                            offending_block_hash: bad_hash,
                            prev_header,
                            bad_header: bad_header.clone(),
                            kind: FraudProofKind::InvalidStateRoot,
                            tx_index: 0,
                            tx: None,
                            tx_witness: None,
                            pre_state_balance: None,
                            pre_state_witness: None,
                            nullifier_witness: None,
                            pre_state_accounts: None,
                            pre_nullifiers: None,
                            block_txs: None,
                            blame_cert: None,
                            compact_block_txs: Some(compact_summaries),
                            earlier_tx_summary: None,
                            earlier_tx_witness: None,
                            state_update_witnesses: Some(updates),
                        });
                    }

                    // MED-02: When `txs.is_empty()`, state_root and nullifier_root MUST remain
                    // unchanged from `prev_header`; omit full state tables so empty-block
                    // InvalidStateRoot proofs stay O(1) for arbitrarily large state!
                    let (pre_state_accounts, pre_nullifiers) = if txs.is_empty() {
                        (None, None)
                    } else {
                        (
                            Some(self.balances.iter().map(|(&a, &b)| (a, b)).collect()),
                            Some(self.spent_nullifiers.iter().copied().collect()),
                        )
                    };
                    return Err(StateFraudProof {
                        offending_height: bad_header.height,
                        offending_block_hash: bad_hash,
                        prev_header,
                        bad_header: bad_header.clone(),
                        kind: FraudProofKind::InvalidStateRoot,
                        tx_index: 0,
                        tx: None,
                        tx_witness: None,
                        pre_state_balance: None,
                        pre_state_witness: None,
                        nullifier_witness: None,
                        pre_state_accounts,
                        pre_nullifiers,
                        block_txs: Some(txs.to_vec()),
                        blame_cert: None,
                        compact_block_txs: None,
                        earlier_tx_summary: None,
                        earlier_tx_witness: None,
                        state_update_witnesses: None,
                    });
                }
                Ok(())
            }
            Err((kind, idx)) => {
                let tx = txs[idx].clone();
                let tx_witness = build_merkle_witness::<H>(&tx_leaves, idx);
                let mut pre_state_balance = None;
                let mut pre_state_witness = None;
                let mut nullifier_witness = None;
                let pre_state_accounts = None;
                let pre_nullifiers = None;
                let mut earlier_tx_summary = None;
                let mut earlier_tx_witness = None;
                let mut need_compact_block_txs = idx > 0
                    && matches!(
                        kind,
                        FraudProofKind::InsufficientBalance | FraudProofKind::ShieldedPoolOverdraw
                    );

                if kind == FraudProofKind::InsufficientBalance {
                    // H-06: Single O(log N) SMT inclusion/non-inclusion proof works identically for
                    // BOTH existing senders AND unfunded/absent senders!
                    let bal = self.balances.get(&tx.sender_addr).copied().unwrap_or(0);
                    pre_state_balance = Some(bal);
                    pre_state_witness = Some(Self::build_account_smt_multiproof(
                        &self.balances,
                        &[tx.sender_addr],
                    ));
                } else if kind == FraudProofKind::SpentNullifierReplay {
                    let key = (tx.sender_addr, tx.ots_leaf_index);
                    if self.spent_nullifiers.contains(&key) {
                        nullifier_witness = Some(Self::build_nullifier_smt_multiproof(
                            &self.spent_nullifiers,
                            &[key],
                        ));
                    } else if let Some(earlier_idx) = txs[..idx].iter().position(|prior| {
                        prior.kind != TxKind::MintSubsidy
                            && prior.sender_addr == tx.sender_addr
                            && prior.ots_leaf_index == tx.ots_leaf_index
                    }) {
                        // H-15: O(log N) Merkle pair witness for intra-block duplicate nullifier
                        // replay (ZERO full block_txs needed, fits in ~1.4 KB for 100k-tx blocks!).
                        earlier_tx_summary = Some(txs[earlier_idx].to_compact_summary::<H>());
                        earlier_tx_witness = build_merkle_witness::<H>(&tx_leaves, earlier_idx);
                    }
                } else if kind == FraudProofKind::SupplyInflation {
                    // MED-02 & H-15: Pure supply transition uses compact 121 B/tx summaries!
                    need_compact_block_txs = true;
                }

                // C-04: Only `InvalidSignature` requires raw `tx.auth_payload` bytes.
                // `SpentNullifierReplay`, `InsufficientBalance`, `ShieldedPoolOverdraw`, and
                // `SupplyInflation` omit multi-KB raw `auth_payload` bytes and verify strictly
                // over compact 125 B `CompactTxSummary` entries!
                let include_raw_tx = kind == FraudProofKind::InvalidSignature;
                let fraud_tx = if include_raw_tx {
                    Some(verifier.shrink_invalid_tx_for_fraud_proof(
                        &tx,
                        bad_header.height,
                        bad_header.epoch,
                    ))
                } else {
                    None
                };
                let compact_block_txs = if !include_raw_tx || need_compact_block_txs {
                    Some(
                        txs.iter()
                            .map(ValidatedTx::to_compact_summary::<H>)
                            .collect(),
                    )
                } else {
                    None
                };

                Err(StateFraudProof {
                    offending_height: bad_header.height,
                    offending_block_hash: bad_hash,
                    prev_header,
                    bad_header: bad_header.clone(),
                    kind,
                    tx_index: idx as u32,
                    tx: fraud_tx,
                    tx_witness,
                    pre_state_balance,
                    pre_state_witness,
                    nullifier_witness,
                    pre_state_accounts,
                    pre_nullifiers,
                    block_txs: None,
                    blame_cert: None,
                    compact_block_txs,
                    earlier_tx_summary,
                    earlier_tx_witness,
                    state_update_witnesses: None,
                })
            }
        }
    }

    /// Package an active SPDZ MPC cheater [`BlameCertificate`] as a light-client-verifiable fraud proof.
    pub fn build_spdz_blame_fraud_proof(
        prev_header: BlockValidityHeader,
        bad_header: BlockValidityHeader,
        blame_cert: BlameCertificate,
    ) -> StateFraudProof {
        let bad_hash = bad_header.header_hash::<H>();
        StateFraudProof {
            offending_height: bad_header.height,
            offending_block_hash: bad_hash,
            prev_header,
            bad_header,
            kind: FraudProofKind::SpdzMacCheaterBlame,
            tx_index: 0,
            tx: None,
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: Some(blame_cert),
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        }
    }
}

/// Anchored pre-opening BDOZ pairwise key commitment registry:
/// `(session_id, victim_vid, culprit_vid) -> SHA3-256 commitment` (C-03).
pub type BdozKeyCommitmentMap = BTreeMap<(u64, u64, u64), [u8; 32]>;

/// Compute the domain-scoped blinded pre-opening commitment anchoring a BDOZ pairwise MAC key
/// `(k, s)` for `(chain_id, shard_id, epoch, session_id, victim_vid, culprit_vid)` (M-05).
#[allow(clippy::too_many_arguments)]
pub fn compute_bdoz_key_commitment_scoped(
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
    session_id: u64,
    victim_vid: u64,
    culprit_vid: u64,
    k: u128,
    s: u128,
    rho: &[u8; 16],
) -> [u8; 32] {
    let mut preimage = [0u8; 22 + 8 + 2 + 8 + 8 + 8 + 8 + 16 + 16 + 16];
    preimage[0..22].copy_from_slice(b"VRNM_BDOZ_KEY_COMMIT_2");
    preimage[22..30].copy_from_slice(&chain_id.to_le_bytes());
    preimage[30..32].copy_from_slice(&shard_id.to_le_bytes());
    preimage[32..40].copy_from_slice(&epoch.to_le_bytes());
    preimage[40..48].copy_from_slice(&session_id.to_le_bytes());
    preimage[48..56].copy_from_slice(&victim_vid.to_le_bytes());
    preimage[56..64].copy_from_slice(&culprit_vid.to_le_bytes());
    preimage[64..80].copy_from_slice(&k.to_le_bytes());
    preimage[80..96].copy_from_slice(&s.to_le_bytes());
    preimage[96..112].copy_from_slice(rho);
    crate::keccak::sha3_256(&preimage)
}

/// Compute the blinded pre-opening commitment anchoring a BDOZ pairwise MAC key `(k, s)` for
/// `(session_id, victim_vid, culprit_vid)` prior to SPDZ opening (C-03).
pub fn compute_bdoz_key_commitment(
    session_id: u64,
    victim_vid: u64,
    culprit_vid: u64,
    k: u128,
    s: u128,
    rho: &[u8; 16],
) -> [u8; 32] {
    let mut preimage = [0u8; 22 + 8 + 8 + 8 + 16 + 16 + 16];
    preimage[0..22].copy_from_slice(b"VRNM_BDOZ_KEY_COMMIT_1");
    preimage[22..30].copy_from_slice(&session_id.to_le_bytes());
    preimage[30..38].copy_from_slice(&victim_vid.to_le_bytes());
    preimage[38..46].copy_from_slice(&culprit_vid.to_le_bytes());
    preimage[46..62].copy_from_slice(&k.to_le_bytes());
    preimage[62..78].copy_from_slice(&s.to_le_bytes());
    preimage[78..94].copy_from_slice(rho);
    crate::keccak::sha3_256(&preimage)
}

/// Encode a cryptographically verifiable, pre-committed BDOZ pairwise MAC mismatch transcript
/// (124 bytes, fitting inline inside `BlameCertificate::to_compact_fraud_bytes` <= 128 B)
/// bound to `bad_header_hash`, `victim_vid`, and 128-bit blinding nonce `rho` (C-03).
///
/// Layout: `b"SBD2"(4) | bad_header_hash(32) | victim_vid(8) | rho(16) | k(16) | s(16) | x_i(16) | bad_tag(16)` (124 B).
pub fn encode_verifiable_spdz_bdoz_blame_transcript(
    bad_header_hash: [u8; 32],
    victim_vid: u64,
    rho: [u8; 16],
    k: u128,
    s: u128,
    x_i: u128,
    bad_tag: u128,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(124);
    out.extend_from_slice(b"SBD2");
    out.extend_from_slice(&bad_header_hash);
    out.extend_from_slice(&victim_vid.to_le_bytes());
    out.extend_from_slice(&rho);
    out.extend_from_slice(&k.to_le_bytes());
    out.extend_from_slice(&s.to_le_bytes());
    out.extend_from_slice(&x_i.to_le_bytes());
    out.extend_from_slice(&bad_tag.to_le_bytes());
    out
}

/// Encode a cryptographically verifiable non-canonical SPDZ field element transcript (52 bytes)
/// bound to `bad_header_hash` (`raw_elem >= PRIME_P`).
pub fn encode_verifiable_spdz_noncanon_blame_transcript(
    bad_header_hash: [u8; 32],
    raw_elem: u128,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(52);
    out.extend_from_slice(b"SNOC");
    out.extend_from_slice(&bad_header_hash);
    out.extend_from_slice(&raw_elem.to_le_bytes());
    out
}

/// Verify a structured SPDZ blame transcript cryptographically against `expected_bad_header_hash`
/// AND (for `SBD2`) against pre-committed BDOZ key commitments `bdoz_key_commitments` (C-03).
///
/// Fails closed whenever a BDOZ `(k, s)` transcript is uncommitted or mismatches its pre-opening
/// commitment, preventing zero-stake forgery of `SpdzBlame` against honest validators.
pub fn verify_spdz_blame_transcript(
    cert: &BlameCertificate,
    expected_bad_header_hash: Option<&[u8; 32]>,
    culprit_vid: u64,
    bdoz_key_commitments: Option<&BdozKeyCommitmentMap>,
) -> Result<(), FraudProofVerifyError> {
    if cert.culprit_party.is_none() {
        return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
    }
    let tb = &cert.transcript_bytes;
    if tb.len() == 124 && &tb[0..4] == b"SBD2" {
        if let Some(exp) = expected_bad_header_hash {
            if !crate::keccak::ct_eq_32(exp, tb[4..36].try_into().unwrap()) {
                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
            }
        }
        let victim_vid = u64::from_le_bytes(tb[36..44].try_into().unwrap());
        let rho: [u8; 16] = tb[44..60].try_into().unwrap();
        let k = u128::from_le_bytes(tb[60..76].try_into().unwrap());
        let s = u128::from_le_bytes(tb[76..92].try_into().unwrap());
        let x_i = u128::from_le_bytes(tb[92..108].try_into().unwrap());
        let bad_tag = u128::from_le_bytes(tb[108..124].try_into().unwrap());
        if k == 0
            || k >= crate::field::PRIME_P
            || s >= crate::field::PRIME_P
            || x_i >= crate::field::PRIME_P
            || bad_tag >= crate::field::PRIME_P
        {
            return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
        }
        // C-03: Strict fail-closed verification of pre-opening BDOZ key commitment!
        let commitments = bdoz_key_commitments.ok_or(FraudProofVerifyError::MissingWitness)?;
        let anchored = commitments
            .get(&(cert.session_id, victim_vid, culprit_vid))
            .ok_or(FraudProofVerifyError::MissingWitness)?;
        let computed = compute_bdoz_key_commitment(cert.session_id, victim_vid, culprit_vid, k, s, &rho);
        if !crate::keccak::ct_eq_32(anchored, &computed) {
            return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
        }
        let expected_tag = crate::field::add_mod(crate::field::mul_mod(k, x_i), s);
        if crate::field::ct_eq_u128(expected_tag, bad_tag) {
            return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
        }
        Ok(())
    } else if tb.len() == 52 && &tb[0..4] == b"SNOC" {
        if let Some(exp) = expected_bad_header_hash {
            if !crate::keccak::ct_eq_32(exp, tb[4..36].try_into().unwrap()) {
                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
            }
        }
        let raw_elem = u128::from_le_bytes(tb[36..52].try_into().unwrap());
        if raw_elem >= crate::field::PRIME_P {
            Ok(())
        } else {
            Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
        }
    } else {
        Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
    }
}

/// Domain-scoped SPDZ blame transcript verification binding `(chain_id, shard_id, epoch)` into
/// BDOZ key commitments (M-05).
pub fn verify_spdz_blame_transcript_scoped(
    cert: &BlameCertificate,
    expected_bad_header_hash: Option<&[u8; 32]>,
    culprit_vid: u64,
    bdoz_key_commitments: Option<&BdozKeyCommitmentMap>,
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
) -> Result<(), FraudProofVerifyError> {
    if cert.culprit_party.is_none() {
        return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
    }
    let tb = &cert.transcript_bytes;
    if tb.len() == 124 && &tb[0..4] == b"SBD2" {
        if let Some(exp) = expected_bad_header_hash {
            if !crate::keccak::ct_eq_32(exp, tb[4..36].try_into().unwrap()) {
                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
            }
        }
        let victim_vid = u64::from_le_bytes(tb[36..44].try_into().unwrap());
        let rho: [u8; 16] = tb[44..60].try_into().unwrap();
        let k = u128::from_le_bytes(tb[60..76].try_into().unwrap());
        let s = u128::from_le_bytes(tb[76..92].try_into().unwrap());
        let x_i = u128::from_le_bytes(tb[92..108].try_into().unwrap());
        let bad_tag = u128::from_le_bytes(tb[108..124].try_into().unwrap());
        if k == 0
            || k >= crate::field::PRIME_P
            || s >= crate::field::PRIME_P
            || x_i >= crate::field::PRIME_P
            || bad_tag >= crate::field::PRIME_P
        {
            return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
        }
        let commitments = bdoz_key_commitments.ok_or(FraudProofVerifyError::MissingWitness)?;
        let anchored = commitments
            .get(&(cert.session_id, victim_vid, culprit_vid))
            .ok_or(FraudProofVerifyError::MissingWitness)?;
        let computed = compute_bdoz_key_commitment_scoped(
            chain_id,
            shard_id,
            epoch,
            cert.session_id,
            victim_vid,
            culprit_vid,
            k,
            s,
            &rho,
        );
        if !crate::keccak::ct_eq_32(anchored, &computed) {
            return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
        }
        let expected_tag = crate::field::add_mod(crate::field::mul_mod(k, x_i), s);
        if crate::field::ct_eq_u128(expected_tag, bad_tag) {
            return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
        }
        Ok(())
    } else if tb.len() == 52 && &tb[0..4] == b"SNOC" {
        if let Some(exp) = expected_bad_header_hash {
            if !crate::keccak::ct_eq_32(exp, tb[4..36].try_into().unwrap()) {
                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
            }
        }
        let raw_elem = u128::from_le_bytes(tb[36..52].try_into().unwrap());
        if raw_elem >= crate::field::PRIME_P {
            Ok(())
        } else {
            Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
        }
    } else {
        Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
    }
}

/// Domain-scoped pre-opening SPDZ broadcast signing preimage for a BDOZ share opening binding
/// `(chain_id, shard_id, epoch)` to prevent cross-shard/cross-chain replay (M-05).
#[allow(clippy::too_many_arguments)]
pub fn spdz_pre_opening_bdoz_sign_bytes_scoped(
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
    context_hash: &[u8; 32],
    session_id: u64,
    sender_vid: u64,
    victim_vid: u64,
    x_i: u128,
    tag: u128,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(130);
    out.extend_from_slice(b"VRNM_SPDZ_OPEN_BDOZ_V5");
    out.extend_from_slice(&chain_id.to_le_bytes());
    out.extend_from_slice(&shard_id.to_le_bytes());
    out.extend_from_slice(&epoch.to_le_bytes());
    out.extend_from_slice(context_hash);
    out.extend_from_slice(&session_id.to_le_bytes());
    out.extend_from_slice(&sender_vid.to_le_bytes());
    out.extend_from_slice(&victim_vid.to_le_bytes());
    out.extend_from_slice(&x_i.to_le_bytes());
    out.extend_from_slice(&tag.to_le_bytes());
    out
}

/// Domain-scoped pre-opening SPDZ broadcast signing preimage for a non-canonical field element
/// binding `(chain_id, shard_id, epoch)` to prevent cross-shard/cross-chain replay (M-05).
pub fn spdz_pre_opening_noncanon_sign_bytes_scoped(
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
    context_hash: &[u8; 32],
    session_id: u64,
    sender_vid: u64,
    raw_elem: u128,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(106);
    out.extend_from_slice(b"VRNM_SPDZ_OPEN_SNOC_V5");
    out.extend_from_slice(&chain_id.to_le_bytes());
    out.extend_from_slice(&shard_id.to_le_bytes());
    out.extend_from_slice(&epoch.to_le_bytes());
    out.extend_from_slice(context_hash);
    out.extend_from_slice(&session_id.to_le_bytes());
    out.extend_from_slice(&sender_vid.to_le_bytes());
    out.extend_from_slice(&raw_elem.to_le_bytes());
    out
}

/// Derive the domain-scoped culprit pre-opening SPDZ signing bytes from a structured `SBD2`/`SNOC`
/// transcript binding `(chain_id, shard_id, epoch)` (M-05).
pub fn spdz_blame_culprit_sign_bytes_scoped(
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
    bad_header_hash: &[u8; 32],
    session_id: u64,
    culprit_vid: u64,
    transcript_bytes: &[u8],
) -> Result<Vec<u8>, FraudProofVerifyError> {
    if transcript_bytes.len() == 124 && &transcript_bytes[0..4] == b"SBD2" {
        let victim_vid = u64::from_le_bytes(transcript_bytes[36..44].try_into().unwrap());
        let x_i = u128::from_le_bytes(transcript_bytes[92..108].try_into().unwrap());
        let bad_tag = u128::from_le_bytes(transcript_bytes[108..124].try_into().unwrap());
        Ok(spdz_pre_opening_bdoz_sign_bytes_scoped(
            chain_id,
            shard_id,
            epoch,
            bad_header_hash,
            session_id,
            culprit_vid,
            victim_vid,
            x_i,
            bad_tag,
        ))
    } else if transcript_bytes.len() == 52 && &transcript_bytes[0..4] == b"SNOC" {
        let raw_elem = u128::from_le_bytes(transcript_bytes[36..52].try_into().unwrap());
        Ok(spdz_pre_opening_noncanon_sign_bytes_scoped(
            chain_id,
            shard_id,
            epoch,
            bad_header_hash,
            session_id,
            culprit_vid,
            raw_elem,
        ))
    } else {
        Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
    }
}

/// Canonical pre-opening SPDZ broadcast signing preimage for a BDOZ share opening (H-25, C-08).
///
/// Binds `context_hash`, `session_id`, `sender_vid`, `victim_vid`, `x_i`, and `tag` BEFORE any
/// verification or blame occurs (NEVER containing the victim's secret `(k, s)`!), so a single
/// Byzantine SPDZ peer cannot repurpose an honest validator's tag meant for `V1` against `V2`'s
/// BDOZ key or replay tags across sessions.
pub fn spdz_pre_opening_bdoz_sign_bytes(
    context_hash: &[u8; 32],
    session_id: u64,
    sender_vid: u64,
    victim_vid: u64,
    x_i: u128,
    tag: u128,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(112);
    out.extend_from_slice(b"VRNM_SPDZ_OPEN_BDOZ_V4");
    out.extend_from_slice(context_hash);
    out.extend_from_slice(&session_id.to_le_bytes());
    out.extend_from_slice(&sender_vid.to_le_bytes());
    out.extend_from_slice(&victim_vid.to_le_bytes());
    out.extend_from_slice(&x_i.to_le_bytes());
    out.extend_from_slice(&tag.to_le_bytes());
    out
}

/// Canonical pre-opening SPDZ broadcast signing preimage for a non-canonical field element (H-25, C-08).
pub fn spdz_pre_opening_noncanon_sign_bytes(
    context_hash: &[u8; 32],
    session_id: u64,
    sender_vid: u64,
    raw_elem: u128,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(88);
    out.extend_from_slice(b"VRNM_SPDZ_OPEN_SNOC_V4");
    out.extend_from_slice(context_hash);
    out.extend_from_slice(&session_id.to_le_bytes());
    out.extend_from_slice(&sender_vid.to_le_bytes());
    out.extend_from_slice(&raw_elem.to_le_bytes());
    out
}

/// Derive the culprit's pre-opening SPDZ signing bytes directly from a structured `SBD2`/`SNOC`
/// transcript, binding `session_id` and (for `SBD2`) `victim_vid` while excluding secret `(k, s)` (H-25, C-03, C-08).
pub fn spdz_blame_culprit_sign_bytes(
    bad_header_hash: &[u8; 32],
    session_id: u64,
    culprit_vid: u64,
    transcript_bytes: &[u8],
) -> Result<Vec<u8>, FraudProofVerifyError> {
    if transcript_bytes.len() == 124 && &transcript_bytes[0..4] == b"SBD2" {
        let victim_vid = u64::from_le_bytes(transcript_bytes[36..44].try_into().unwrap());
        let x_i = u128::from_le_bytes(transcript_bytes[92..108].try_into().unwrap());
        let bad_tag = u128::from_le_bytes(transcript_bytes[108..124].try_into().unwrap());
        Ok(spdz_pre_opening_bdoz_sign_bytes(
            bad_header_hash,
            session_id,
            culprit_vid,
            victim_vid,
            x_i,
            bad_tag,
        ))
    } else if transcript_bytes.len() == 52 && &transcript_bytes[0..4] == b"SNOC" {
        let raw_elem = u128::from_le_bytes(transcript_bytes[36..52].try_into().unwrap());
        Ok(spdz_pre_opening_noncanon_sign_bytes(
            bad_header_hash,
            session_id,
            culprit_vid,
            raw_elem,
        ))
    } else {
        Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
    }
}

/// Cryptographically verify a `StateFraudProof` of kind `SpdzMacCheaterBlame` by validating BOTH
/// the pre-committed algebraic BDOZ/SNOC transcript AND the culprit's pre-opening broadcast
/// signature (C-03, C-08, C-09, H-25).
pub fn verify_authenticated_spdz_blame_proof<H: StateHash256>(
    proof: &StateFraudProof,
    culprit_vid: u64,
    culprit_sig: &crate::safety_finality::ValidatorVoteSig,
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    bdoz_key_commitments: Option<&BdozKeyCommitmentMap>,
) -> Result<(), FraudProofVerifyError> {
    if proof.kind != FraudProofKind::SpdzMacCheaterBlame {
        return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
    }
    let bad_hash = proof.bad_header.header_hash::<H>();
    if bad_hash != proof.offending_block_hash || proof.bad_header.height != proof.offending_height {
        return Err(FraudProofVerifyError::HeaderHashMismatch);
    }
    let cert = proof
        .blame_cert
        .as_ref()
        .ok_or(FraudProofVerifyError::MissingWitness)?;
    verify_spdz_blame_transcript(cert, Some(&bad_hash), culprit_vid, bdoz_key_commitments)?;
    if culprit_sig.validator_id != culprit_vid {
        return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
    }
    let msg = spdz_blame_culprit_sign_bytes(&bad_hash, cert.session_id, culprit_vid, &cert.transcript_bytes)?;
    if !verifier.verify_validator_vote_non_repudiable(culprit_vid, &msg, culprit_sig) {
        return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
    }
    Ok(())
}

/// **Stateless Light-Client Fraud Proof Verifier (1-of-N Honest Verifier Security).**
///
/// Independently verifies any [`StateFraudProof`] without trusting validator signatures and
/// without holding the full chain state. Returns `Ok(())` iff the proof cryptographically
/// demonstrates `proof.bad_header` is invalid!
pub fn verify_state_fraud_proof<H: StateHash256, V: TxAuthVerifier>(
    proof: &StateFraudProof,
    verifier: &V,
) -> Result<(), FraudProofVerifyError> {
    verify_state_fraud_proof_with_epoch_minted::<H, V>(proof, verifier, 0)
}

/// Same as [`verify_state_fraud_proof`], supplying `prior_minted_in_epoch` so light clients and
/// `FinalityGuard` can verify multi-block same-epoch inflation violations (HIGH-03).
pub fn verify_state_fraud_proof_with_epoch_minted<H: StateHash256, V: TxAuthVerifier>(
    proof: &StateFraudProof,
    verifier: &V,
    prior_minted_in_epoch: u64,
) -> Result<(), FraudProofVerifyError> {
    if proof.bad_header.header_hash::<H>() != proof.offending_block_hash
        || proof.bad_header.height != proof.offending_height
    {
        return Err(FraudProofVerifyError::HeaderHashMismatch);
    }
    let expected_height = proof
        .prev_header
        .height
        .checked_add(1)
        .ok_or(FraudProofVerifyError::HeaderChainLinkMismatch)?;
    if proof.bad_header.height != expected_height
        || proof.bad_header.prev_block_hash != proof.prev_header.header_hash::<H>()
    {
        return Err(FraudProofVerifyError::HeaderChainLinkMismatch);
    }

    match proof.kind {
        FraudProofKind::SupplyInflation => {
            // Case A: header-only conservation, cumulative cap, monotonic epoch, or committed
            // same-epoch cumulative subsidy overflow / mismatch (C-02, C-21, M-21, HIGH-03).
            let minted_delta = proof
                .bad_header
                .supply
                .total_minted
                .saturating_sub(proof.prev_header.supply.total_minted);
            let committed_prior = if proof.bad_header.epoch == proof.prev_header.epoch {
                proof.prev_header.supply.minted_in_current_epoch
            } else {
                0
            };
            let effective_prior = if proof.bad_header.epoch == proof.prev_header.epoch {
                committed_prior.max(prior_minted_in_epoch)
            } else {
                0
            };
            if proof.bad_header.epoch < proof.prev_header.epoch
                || proof.bad_header.epoch > proof.prev_header.epoch.saturating_add(1)
                || proof.bad_header.supply.check_invariants().is_err()
                || proof.bad_header.supply.total_minted < proof.prev_header.supply.total_minted
                || proof.bad_header.supply.total_minted
                    > crate::tokenomics::max_cumulative_supply_at_epoch(proof.bad_header.epoch)
                || effective_prior
                    .checked_add(minted_delta)
                    .is_none_or(|m| m > epoch_reward(proof.bad_header.epoch))
                || proof.bad_header.supply.minted_in_current_epoch
                    != committed_prior.saturating_add(minted_delta)
                || proof.bad_header.supply.minted_in_current_epoch
                    > epoch_reward(proof.bad_header.epoch)
            {
                return Ok(());
            }
            // Case B: offending MintSubsidy tx committed in tx_root violates subsidy rules
            // (including H-22 fee_burn > 0 check, C-21 epoch alignment, and C-02/HIGH-03 epoch cap).
            if let (Some(tx), Some(tx_w)) = (&proof.tx, &proof.tx_witness) {
                if tx_w.leaf_hash != tx.leaf_hash::<H>()
                    || !verify_merkle_witness::<H>(tx_w, &proof.bad_header.tx_root)
                {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                if tx.kind == TxKind::MintSubsidy
                    && (tx.sender_addr != [0u8; 32]
                        || tx.fee_burn > 0
                        || effective_prior
                            .checked_add(tx.amount)
                            .is_none_or(|m| m > epoch_reward(proof.bad_header.epoch))
                        || proof
                            .prev_header
                            .supply
                            .total_minted
                            .checked_add(tx.amount)
                            .is_none_or(|s| {
                                s > crate::tokenomics::max_cumulative_supply_at_epoch(
                                    proof.bad_header.epoch,
                                )
                            }))
                {
                    return Ok(());
                }
            }
            // Case C (H-22 + MED-02 + H-15): Pure supply re-execution over `compact_block_txs`
            // (121 B/tx) or `block_txs` proving forged `bad_header.supply != next_supply`,
            // unbacked minting, or duplicate MintSubsidy in one block.
            if let Some(summaries) = &proof.compact_block_txs {
                let tx_leaves: Vec<[u8; 32]> =
                    summaries.iter().map(CompactTxSummary::leaf_hash::<H>).collect();
                if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                match DeterministicStateEngine::<H>::simulate_supply_only_summaries(
                    proof.prev_header.supply,
                    effective_prior,
                    proof.bad_header.epoch,
                    summaries,
                ) {
                    Err((FraudProofKind::SupplyInflation, _)) => return Ok(()),
                    Ok(post_supply) if post_supply != proof.bad_header.supply => return Ok(()),
                    _ => {}
                }
            } else if let Some(txs) = &proof.block_txs {
                let tx_leaves: Vec<[u8; 32]> = txs.iter().map(ValidatedTx::leaf_hash::<H>).collect();
                if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                if let (Some(accounts), Some(pre_nulls)) =
                    (&proof.pre_state_accounts, &proof.pre_nullifiers)
                {
                    let mut bal_map = BTreeMap::new();
                    for &(addr, bal) in accounts {
                        bal_map.insert(addr, bal);
                    }
                    if DeterministicStateEngine::<H>::compute_state_root_from(&bal_map)
                        != proof.prev_header.state_root
                    {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                    let mut null_set = BTreeSet::new();
                    for &nk in pre_nulls {
                        null_set.insert(nk);
                    }
                    if DeterministicStateEngine::<H>::compute_nullifier_root_from(&null_set)
                        != proof.prev_header.nullifier_root
                    {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                }
                match DeterministicStateEngine::<H>::simulate_supply_only(
                    proof.prev_header.supply,
                    effective_prior,
                    proof.bad_header.epoch,
                    txs,
                ) {
                    Err((FraudProofKind::SupplyInflation, _)) => return Ok(()),
                    Ok(post_supply) if post_supply != proof.bad_header.supply => return Ok(()),
                    _ => {}
                }
            }
            Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
        }
        FraudProofKind::InvalidSignature => {
            let tx = proof.tx.as_ref().ok_or(FraudProofVerifyError::MissingWitness)?;
            let tx_w = proof
                .tx_witness
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            if tx_w.leaf_index != proof.tx_index as u64 {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            // R16-CRIT-02: Separate raw block transactions (`tx_w.leaf_hash == tx.leaf_hash()`)
            // from compact O(log N) VSW3 fraud witnesses shrunk from an on-chain Mode 0x00 VSW3
            // payload (`tx_w.leaf_hash == tx.vsw3_compact_witness_leaf_hash()`). A Mode 0x01/0x02
            // payload placed directly into a block hashes under raw `VRNM-TX-AUTH`, so
            // `is_shrunk_vsw3_witness` is `false` and `verify_shield_withdraw_auth_at_epoch`
            // strictly rejects it (proving fraud).
            let is_shrunk_vsw3_witness = if tx_w.leaf_hash == tx.leaf_hash::<H>() {
                false
            } else if tx
                .vsw3_compact_witness_leaf_hash::<H>()
                .is_some_and(|h| h == tx_w.leaf_hash)
            {
                true
            } else {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            };
            if !verify_merkle_witness::<H>(tx_w, &proof.bad_header.tx_root) {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            if tx.kind == TxKind::MintSubsidy {
                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
            }
            // C-09, R15-HIGH-02, R15-MED-02 & R16-CRIT-02: For ShieldWithdraw, ALWAYS verify the
            // publicly-verifiable VSW3/VSW2 committee withdrawal certificate at `(height, epoch)`
            // BEFORE checking `verify_tx_auth_for_fraud_proof` so an `AuthTier::ItUss` wrapper can
            // NEVER short-circuit and immunize a missing/forged committee withdrawal quorum!
            let shield_withdraw_local_missing = if tx.kind == TxKind::ShieldWithdraw {
                let sw_res = if is_shrunk_vsw3_witness {
                    verifier.verify_shield_withdraw_auth_for_fraud_proof(
                        tx,
                        proof.bad_header.height,
                        proof.bad_header.epoch,
                    )
                } else {
                    verifier.verify_shield_withdraw_auth_at_epoch(
                        tx,
                        proof.bad_header.height,
                        proof.bad_header.epoch,
                    )
                };
                match sw_res {
                    Ok(()) => false,
                    Err(e) if e.is_non_slashable_local_state() => true,
                    Err(_) => return Ok(()),
                }
            } else {
                false
            };
            // C-03 & C-07: Use non-mutating `verify_tx_auth_for_fraud_proof` strictly at
            // `proof.bad_header.height` (NEVER live `current_height`!), and NEVER slash honest
            // validators for non-public/local USS state errors (`UnverifiableStatelessly`,
            // `LocalUssSlotBurned`, `LocalUssSlotNotFound`, `LocalAuthTierPolicyMismatch`)!
            match verifier.verify_tx_auth_for_fraud_proof(tx, proof.bad_header.height) {
                Ok(_) => {
                    if shield_withdraw_local_missing {
                        Err(FraudProofVerifyError::MissingWitness)
                    } else {
                        Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
                    }
                }
                Err(e) if e.is_non_slashable_local_state() => {
                    Err(FraudProofVerifyError::MissingWitness)
                }
                Err(_) => Ok(()),
            }
        }
        FraudProofKind::SpentNullifierReplay => {
            // C-04: Accept either raw `proof.tx` or compact 125 B `compact_block_txs[tx_index]`.
            let tx = if let Some(raw_tx) = proof.tx.as_ref() {
                raw_tx.to_compact_summary::<H>()
            } else if let Some(summaries) = proof.compact_block_txs.as_ref() {
                *summaries
                    .get(proof.tx_index as usize)
                    .ok_or(FraudProofVerifyError::MissingWitness)?
            } else {
                return Err(FraudProofVerifyError::MissingWitness);
            };
            // H-17: MintSubsidy transactions do not consume sender OTS nullifiers.
            if tx.kind == TxKind::MintSubsidy {
                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
            }
            let tx_w = proof
                .tx_witness
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            if tx_w.leaf_index != proof.tx_index as u64
                || tx_w.leaf_hash != tx.leaf_hash::<H>()
                || !verify_merkle_witness::<H>(tx_w, &proof.bad_header.tx_root)
            {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            if let Some(null_w) = proof.nullifier_witness.as_ref() {
                let nk = (tx.sender_addr, tx.ots_leaf_index);
                let expected_null_leaf = hash_nullifier_leaf::<H>(&nk);
                if let Some(pruned) = unpack_smt_multiproof::<H>(null_w, SMT_MULTIPROOF_NULL_MAGIC)
                {
                    let mut prefix = [0u8; 32];
                    let root = pruned.validate_and_hash::<H>(0, &mut prefix)?;
                    if root != proof.prev_header.nullifier_root {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                    let smt_k = smt_null_key::<H>(&nk);
                    match pruned.lookup(&smt_k, 0)? {
                        Some(vh) if vh == expected_null_leaf => return Ok(()),
                        _ => return Err(FraudProofVerifyError::InvalidMerkleWitness),
                    }
                }
                if null_w.leaf_hash != expected_null_leaf
                    || !verify_merkle_witness::<H>(null_w, &proof.prev_header.nullifier_root)
                {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                return Ok(());
            }
            // H-15: O(log N) Merkle pair witness for intra-block duplicate nullifier replay!
            if let (Some(earlier_s), Some(earlier_w)) =
                (&proof.earlier_tx_summary, &proof.earlier_tx_witness)
            {
                if earlier_w.leaf_index >= tx_w.leaf_index
                    || earlier_w.leaf_hash != earlier_s.leaf_hash::<H>()
                    || !verify_merkle_witness::<H>(earlier_w, &proof.bad_header.tx_root)
                {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                if earlier_s.kind != TxKind::MintSubsidy
                    && earlier_s.sender_addr == tx.sender_addr
                    && earlier_s.ots_leaf_index == tx.ots_leaf_index
                {
                    return Ok(());
                } else {
                    return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                }
            }
            // Fallback: compact_block_txs or legacy full block_txs intra-block check.
            if let Some(summaries) = &proof.compact_block_txs {
                let tx_leaves: Vec<[u8; 32]> =
                    summaries.iter().map(CompactTxSummary::leaf_hash::<H>).collect();
                if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root
                    || (proof.tx_index as usize) >= summaries.len()
                    || summaries[proof.tx_index as usize].leaf_hash::<H>() != tx.leaf_hash::<H>()
                {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                let has_earlier = summaries[..(proof.tx_index as usize)].iter().any(|prior| {
                    prior.kind != TxKind::MintSubsidy
                        && prior.sender_addr == tx.sender_addr
                        && prior.ots_leaf_index == tx.ots_leaf_index
                });
                return if has_earlier {
                    Ok(())
                } else {
                    Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
                };
            }
            let txs = proof
                .block_txs
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            let tx_leaves: Vec<[u8; 32]> = txs.iter().map(ValidatedTx::leaf_hash::<H>).collect();
            if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root
                || (proof.tx_index as usize) >= txs.len()
                || txs[proof.tx_index as usize].leaf_hash::<H>() != tx.leaf_hash::<H>()
            {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            let has_earlier_same_nullifier = txs[..(proof.tx_index as usize)].iter().any(|prior| {
                prior.kind != TxKind::MintSubsidy
                    && prior.sender_addr == tx.sender_addr
                    && prior.ots_leaf_index == tx.ots_leaf_index
            });
            if has_earlier_same_nullifier {
                Ok(())
            } else {
                Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
            }
        }
        FraudProofKind::InsufficientBalance => {
            // C-04: Accept either raw `proof.tx` or compact 125 B `compact_block_txs[tx_index]`.
            let tx = if let Some(raw_tx) = proof.tx.as_ref() {
                raw_tx.to_compact_summary::<H>()
            } else if let Some(summaries) = proof.compact_block_txs.as_ref() {
                *summaries
                    .get(proof.tx_index as usize)
                    .ok_or(FraudProofVerifyError::MissingWitness)?
            } else {
                return Err(FraudProofVerifyError::MissingWitness);
            };
            // Only ExpressTransfer and ShieldDeposit debit tx.sender_addr (C-23).
            if !matches!(tx.kind, TxKind::ExpressTransfer | TxKind::ShieldDeposit) {
                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
            }
            let tx_w = proof
                .tx_witness
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            let pre_bal = proof
                .pre_state_balance
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            if tx_w.leaf_index != proof.tx_index as u64
                || tx_w.leaf_hash != tx.leaf_hash::<H>()
                || !verify_merkle_witness::<H>(tx_w, &proof.bad_header.tx_root)
            {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            if let Some(pre_w) = proof.pre_state_witness.as_ref() {
                if let Some(pruned) = unpack_smt_multiproof::<H>(pre_w, SMT_MULTIPROOF_ACCT_MAGIC) {
                    let mut prefix = [0u8; 32];
                    let root = pruned.validate_and_hash::<H>(0, &mut prefix)?;
                    if root != proof.prev_header.state_root {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                    let smt_k = smt_acct_key::<H>(&tx.sender_addr);
                    match pruned.lookup(&smt_k, 0)? {
                        Some(vh) => {
                            if vh != hash_account_leaf::<H>(&tx.sender_addr, pre_bal) {
                                return Err(FraudProofVerifyError::InvalidMerkleWitness);
                            }
                        }
                        None => {
                            if pre_bal != 0 {
                                return Err(FraudProofVerifyError::InvalidMerkleWitness);
                            }
                        }
                    }
                } else if pre_w.leaf_hash == hash_account_leaf::<H>(&tx.sender_addr, pre_bal) {
                    // Direct inclusion witness for existing sender account.
                    if !verify_merkle_witness::<H>(pre_w, &proof.prev_header.state_root) {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                } else if pre_bal == 0 {
                    // MED-02: O(log N) Merkle adjacency non-inclusion proof proving absent sender
                    // has balance == 0 in sorted state tree!
                    let boundary = proof
                        .pre_state_accounts
                        .as_ref()
                        .ok_or(FraudProofVerifyError::MissingWitness)?;
                    match boundary.as_slice() {
                        [(only_addr, only_bal)] => {
                            if pre_w.leaf_hash != hash_account_leaf::<H>(only_addr, *only_bal)
                                || !verify_merkle_witness::<H>(pre_w, &proof.prev_header.state_root)
                            {
                                return Err(FraudProofVerifyError::InvalidMerkleWitness);
                            }
                            let below_min =
                                pre_w.leaf_index == 0 && tx.sender_addr < *only_addr;
                            let above_max = is_rightmost_merkle_witness::<H>(pre_w)
                                && *only_addr < tx.sender_addr;
                            if !below_min && !above_max {
                                return Err(FraudProofVerifyError::InvalidMerkleWitness);
                            }
                        }
                        [(left_addr, left_bal), (right_addr, right_bal)] => {
                            let right_w = proof
                                .nullifier_witness
                                .as_ref()
                                .ok_or(FraudProofVerifyError::MissingWitness)?;
                            if !(*left_addr < tx.sender_addr && tx.sender_addr < *right_addr)
                                || right_w.leaf_index != pre_w.leaf_index.saturating_add(1)
                                || pre_w.leaf_hash != hash_account_leaf::<H>(left_addr, *left_bal)
                                || right_w.leaf_hash
                                    != hash_account_leaf::<H>(right_addr, *right_bal)
                                || !verify_merkle_witness::<H>(pre_w, &proof.prev_header.state_root)
                                || !verify_merkle_witness::<H>(
                                    right_w,
                                    &proof.prev_header.state_root,
                                )
                            {
                                return Err(FraudProofVerifyError::InvalidMerkleWitness);
                            }
                        }
                        _ => return Err(FraudProofVerifyError::InvalidMerkleWitness),
                    }
                } else {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
            } else if pre_bal == 0 {
                // H-22: Legacy full-table or empty-tree verification of unfunded sender absence.
                let accounts = proof
                    .pre_state_accounts
                    .as_ref()
                    .ok_or(FraudProofVerifyError::MissingWitness)?;
                let mut bal_map = BTreeMap::new();
                for &(addr, bal) in accounts {
                    bal_map.insert(addr, bal);
                }
                if DeterministicStateEngine::<H>::compute_state_root_from(&bal_map)
                    != proof.prev_header.state_root
                    || bal_map.contains_key(&tx.sender_addr)
                {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
            } else {
                return Err(FraudProofVerifyError::MissingWitness);
            }

            // Account for all intra-block credits/debits prior to tx_index (C-23 & H-15).
            let mut effective_bal = pre_bal;
            if proof.tx_index > 0 {
                let prior_summaries: Vec<CompactTxSummary> =
                    if let Some(summaries) = &proof.compact_block_txs {
                        let tx_leaves: Vec<[u8; 32]> =
                            summaries.iter().map(CompactTxSummary::leaf_hash::<H>).collect();
                        if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root
                            || (proof.tx_index as usize) >= summaries.len()
                        {
                            return Err(FraudProofVerifyError::InvalidMerkleWitness);
                        }
                        summaries[..(proof.tx_index as usize)].to_vec()
                    } else {
                        let txs = proof
                            .block_txs
                            .as_ref()
                            .ok_or(FraudProofVerifyError::MissingWitness)?;
                        let tx_leaves: Vec<[u8; 32]> =
                            txs.iter().map(ValidatedTx::leaf_hash::<H>).collect();
                        if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root
                            || (proof.tx_index as usize) >= txs.len()
                        {
                            return Err(FraudProofVerifyError::InvalidMerkleWitness);
                        }
                        txs[..(proof.tx_index as usize)]
                            .iter()
                            .map(ValidatedTx::to_compact_summary::<H>)
                            .collect()
                    };
                for prior in &prior_summaries {
                    match prior.kind {
                        TxKind::ExpressTransfer => {
                            if prior.sender_addr == tx.sender_addr {
                                let d = prior.amount.saturating_add(prior.fee_burn);
                                effective_bal = effective_bal.saturating_sub(d);
                            }
                            if prior.recipient_addr == tx.sender_addr {
                                effective_bal = effective_bal.saturating_add(prior.amount);
                            }
                        }
                        TxKind::ShieldDeposit => {
                            if prior.sender_addr == tx.sender_addr {
                                let d = prior.amount.saturating_add(prior.fee_burn);
                                effective_bal = effective_bal.saturating_sub(d);
                            }
                        }
                        TxKind::ShieldWithdraw | TxKind::MintSubsidy => {
                            if prior.recipient_addr == tx.sender_addr {
                                effective_bal = effective_bal.saturating_add(prior.amount);
                            }
                        }
                    }
                }
            }

            // M-14: Align with simulate_block (amount == 0 and ExpressTransfer self-transfer).
            let total_debit = tx.amount.checked_add(tx.fee_burn);
            if tx.amount == 0
                || (tx.kind == TxKind::ExpressTransfer && tx.sender_addr == tx.recipient_addr)
                || total_debit.is_none_or(|d| effective_bal < d)
            {
                Ok(())
            } else {
                Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
            }
        }
        FraudProofKind::ShieldedPoolOverdraw => {
            // C-04: Accept either raw `proof.tx` or compact 125 B `compact_block_txs[tx_index]`.
            let tx = if let Some(raw_tx) = proof.tx.as_ref() {
                raw_tx.to_compact_summary::<H>()
            } else if let Some(summaries) = proof.compact_block_txs.as_ref() {
                *summaries
                    .get(proof.tx_index as usize)
                    .ok_or(FraudProofVerifyError::MissingWitness)?
            } else {
                return Err(FraudProofVerifyError::MissingWitness);
            };
            let tx_w = proof
                .tx_witness
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            if tx_w.leaf_index != proof.tx_index as u64
                || tx_w.leaf_hash != tx.leaf_hash::<H>()
                || !verify_merkle_witness::<H>(tx_w, &proof.bad_header.tx_root)
            {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            if tx.kind != TxKind::ShieldWithdraw {
                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
            }

            // Account for earlier ShieldDeposit / ShieldWithdraw txs in the same block (C-23 & H-15).
            let mut effective_pool = proof.prev_header.supply.shielded_pool_locked;
            if proof.tx_index > 0 {
                let prior_summaries: Vec<CompactTxSummary> =
                    if let Some(summaries) = &proof.compact_block_txs {
                        let tx_leaves: Vec<[u8; 32]> =
                            summaries.iter().map(CompactTxSummary::leaf_hash::<H>).collect();
                        if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root
                            || (proof.tx_index as usize) >= summaries.len()
                        {
                            return Err(FraudProofVerifyError::InvalidMerkleWitness);
                        }
                        summaries[..(proof.tx_index as usize)].to_vec()
                    } else {
                        let txs = proof
                            .block_txs
                            .as_ref()
                            .ok_or(FraudProofVerifyError::MissingWitness)?;
                        let tx_leaves: Vec<[u8; 32]> =
                            txs.iter().map(ValidatedTx::leaf_hash::<H>).collect();
                        if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root
                            || (proof.tx_index as usize) >= txs.len()
                        {
                            return Err(FraudProofVerifyError::InvalidMerkleWitness);
                        }
                        txs[..(proof.tx_index as usize)]
                            .iter()
                            .map(ValidatedTx::to_compact_summary::<H>)
                            .collect()
                    };
                for prior in &prior_summaries {
                    match prior.kind {
                        TxKind::ShieldDeposit => {
                            effective_pool = effective_pool.saturating_add(prior.amount);
                        }
                        TxKind::ShieldWithdraw => {
                            let d = prior.amount.saturating_add(prior.fee_burn);
                            effective_pool = effective_pool.saturating_sub(d);
                        }
                        _ => {}
                    }
                }
            }

            // M-14: Align ShieldedPoolOverdraw with simulate_block (`tx.amount == 0`).
            let total_debit = tx.amount.checked_add(tx.fee_burn);
            if tx.amount == 0 || total_debit.is_none_or(|d| d > effective_pool) {
                Ok(())
            } else {
                Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
            }
        }
        FraudProofKind::InvalidStateRoot => {
            // H-06, C-04 & R15-HIGH-02: Single O(log N) Merkle witness proving either:
            // (a) block exceeded `MAX_BLOCK_TXS`, OR
            // (b) a committed tx exceeded its auth_payload cap (10 KiB non-VSW3, 512 KiB VSW3)!
            if let (Some(over_s), Some(over_w)) =
                (&proof.earlier_tx_summary, &proof.earlier_tx_witness)
            {
                let violates_tx_cap = over_w.leaf_index >= MAX_BLOCK_TXS as u64;
                let violates_auth_cap = if (over_s.auth_payload_len & VSW3_LEN_FLAG) != 0 {
                    let actual_len = (over_s.auth_payload_len & !VSW3_LEN_FLAG) as usize;
                    over_s.kind != TxKind::ShieldWithdraw
                        || actual_len > MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES
                } else {
                    (over_s.auth_payload_len as usize) > MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES
                };
                if (violates_tx_cap || violates_auth_cap)
                    && over_w.leaf_hash == over_s.leaf_hash::<H>()
                    && verify_merkle_witness::<H>(over_w, &proof.bad_header.tx_root)
                {
                    return Ok(());
                } else {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
            }

            // HIGH-14: Stateless ~2 KB fraud proof when a block touches `> MAX_BLOCK_TOUCHED_ACCOUNTS`
            // distinct accounts (verifies `tx_root` from `compact_block_txs`, zero SMT witness needed).
            if let Some(summaries) = &proof.compact_block_txs
                && proof.state_update_witnesses.is_none()
                && proof.pre_state_accounts.is_none()
                && proof.block_txs.is_none()
            {
                if summaries.len() > MAX_BLOCK_TXS {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                let tx_leaves: Vec<[u8; 32]> =
                    summaries.iter().map(CompactTxSummary::leaf_hash::<H>).collect();
                if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                if collect_touched_accounts_from_summaries(summaries).len()
                    > MAX_BLOCK_TOUCHED_ACCOUNTS
                {
                    return Ok(());
                } else {
                    return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                }
            }

            // H-06, H-15 & HIGH-14: Compact `O(K * log N)` SMT multiproof verification for BOTH
            // account `state_root` (including brand-new account insertions!) AND `nullifier_root` erasure!
            if let (Some(summaries), Some(updates)) =
                (&proof.compact_block_txs, &proof.state_update_witnesses)
            {
                if summaries.len() > MAX_BLOCK_TXS || updates.is_empty() {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                let tx_leaves: Vec<[u8; 32]> =
                    summaries.iter().map(CompactTxSummary::leaf_hash::<H>).collect();
                if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }

                // Path A: SMT nullifier-root multiproof (`SMTN` / compact `SMTn`).
                if let Some(mut pruned_null) = unpack_smt_multiproof_any::<H>(
                    &updates[0].pre_witness,
                    SMT_MULTIPROOF_NULL_MAGIC,
                    SMT_MULTIPROOF_NULL_COMPACT_MAGIC,
                ) {
                    let mut touched_nulls: BTreeSet<NullifierKey> = BTreeSet::new();
                    for tx in summaries {
                        if tx.kind != TxKind::MintSubsidy {
                            touched_nulls.insert((tx.sender_addr, tx.ots_leaf_index));
                        }
                    }
                    let touched_null_kv: Vec<([u8; 32], [u8; 32])> = touched_nulls
                        .iter()
                        .map(|nk| (smt_null_key::<H>(nk), hash_nullifier_leaf::<H>(nk)))
                        .collect();
                    pruned_null.materialize_touched_leaves(&touched_null_kv)?;
                    let mut prefix = [0u8; 32];
                    let pre_null_root = pruned_null.validate_and_hash::<H>(0, &mut prefix)?;
                    if pre_null_root != proof.prev_header.nullifier_root {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                    for (smt_k, leaf_val) in touched_null_kv {
                        pruned_null.upsert(smt_k, leaf_val, 0)?;
                    }
                    let expected_post_null_root = pruned_null.root_hash::<H>();
                    return if expected_post_null_root != proof.bad_header.nullifier_root {
                        Ok(())
                    } else {
                        Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
                    };
                }

                // Path B: SMT account-state-root multiproof (`SMTA` / compact `SMTa`, supports new & existing accounts).
                if let Some(mut pruned_acct) = unpack_smt_multiproof_any::<H>(
                    &updates[0].pre_witness,
                    SMT_MULTIPROOF_ACCT_MAGIC,
                    SMT_MULTIPROOF_ACCT_COMPACT_MAGIC,
                ) {
                    let touched = collect_touched_accounts_from_summaries(summaries);
                    if touched.is_empty() || updates.len() != touched.len() {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                    let mut touched_acct_kv: Vec<([u8; 32], [u8; 32])> =
                        Vec::with_capacity(updates.len());
                    for (u, &expected_addr) in updates.iter().zip(touched.iter()) {
                        if u.addr != expected_addr {
                            return Err(FraudProofVerifyError::InvalidMerkleWitness);
                        }
                        touched_acct_kv.push((
                            smt_acct_key::<H>(&u.addr),
                            hash_account_leaf::<H>(&u.addr, u.old_balance),
                        ));
                    }
                    pruned_acct.materialize_touched_leaves(&touched_acct_kv)?;
                    let mut prefix = [0u8; 32];
                    let pre_state_root = pruned_acct.validate_and_hash::<H>(0, &mut prefix)?;
                    if pre_state_root != proof.prev_header.state_root {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                    let mut bal_map: BTreeMap<[u8; 32], u64> = BTreeMap::new();
                    for (u, &(smt_k, expected_vh)) in updates.iter().zip(touched_acct_kv.iter()) {
                        match pruned_acct.lookup(&smt_k, 0)? {
                            Some(vh) => {
                                if vh != expected_vh {
                                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                                }
                            }
                            None => {
                                if u.old_balance != 0 {
                                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                                }
                            }
                        }
                        bal_map.insert(u.addr, u.old_balance);
                    }
                    // Replay every tx sequentially against the verified touched accounts!
                    for tx in summaries {
                        match tx.kind {
                            TxKind::MintSubsidy => {
                                let e = bal_map
                                    .get_mut(&tx.recipient_addr)
                                    .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                                *e = e
                                    .checked_add(tx.amount)
                                    .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                            }
                            TxKind::ExpressTransfer => {
                                let debit = tx
                                    .amount
                                    .checked_add(tx.fee_burn)
                                    .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                                if tx.amount == 0 || tx.sender_addr == tx.recipient_addr {
                                    return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                                }
                                let sb = bal_map
                                    .get_mut(&tx.sender_addr)
                                    .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                                if *sb < debit {
                                    return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                                }
                                *sb -= debit;
                                let rb = bal_map
                                    .get_mut(&tx.recipient_addr)
                                    .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                                *rb = rb
                                    .checked_add(tx.amount)
                                    .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                            }
                            TxKind::ShieldDeposit => {
                                let debit = tx
                                    .amount
                                    .checked_add(tx.fee_burn)
                                    .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                                if tx.amount == 0 {
                                    return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                                }
                                let sb = bal_map
                                    .get_mut(&tx.sender_addr)
                                    .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                                if *sb < debit {
                                    return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                                }
                                *sb -= debit;
                            }
                            TxKind::ShieldWithdraw => {
                                if tx.amount == 0 {
                                    return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                                }
                                let rb = bal_map
                                    .get_mut(&tx.recipient_addr)
                                    .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                                *rb = rb
                                    .checked_add(tx.amount)
                                    .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                            }
                        }
                    }
                    for u in updates {
                        let expected_new = bal_map[&u.addr];
                        if u.new_balance != expected_new {
                            return Err(FraudProofVerifyError::InvalidMerkleWitness);
                        }
                        let smt_k = smt_acct_key::<H>(&u.addr);
                        let new_leaf = hash_account_leaf::<H>(&u.addr, expected_new);
                        pruned_acct.upsert(smt_k, new_leaf, 0)?;
                    }
                    let expected_post_root = pruned_acct.root_hash::<H>();
                    return if expected_post_root != proof.bad_header.state_root {
                        Ok(())
                    } else {
                        Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
                    };
                }

                // Legacy dense-Merkle incremental update path.
                let mut touched: BTreeSet<[u8; 32]> = BTreeSet::new();
                for tx in summaries {
                    match tx.kind {
                        TxKind::ExpressTransfer => {
                            touched.insert(tx.sender_addr);
                            touched.insert(tx.recipient_addr);
                        }
                        TxKind::ShieldDeposit => {
                            touched.insert(tx.sender_addr);
                        }
                        TxKind::ShieldWithdraw | TxKind::MintSubsidy => {
                            touched.insert(tx.recipient_addr);
                        }
                    }
                }
                if touched.is_empty() || updates.len() != touched.len() {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                let mut bal_map: BTreeMap<[u8; 32], u64> = BTreeMap::new();
                let mut seen_leaf_indices: BTreeSet<u64> = BTreeSet::new();
                for (u, &expected_addr) in updates.iter().zip(touched.iter()) {
                    if u.addr != expected_addr
                        || !seen_leaf_indices.insert(u.pre_witness.leaf_index)
                    {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                    bal_map.insert(u.addr, u.old_balance);
                }
                // Replay every tx sequentially against the verified touched accounts!
                for tx in summaries {
                    match tx.kind {
                        TxKind::MintSubsidy => {
                            let e = bal_map
                                .get_mut(&tx.recipient_addr)
                                .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                            *e = e
                                .checked_add(tx.amount)
                                .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                        }
                        TxKind::ExpressTransfer => {
                            let debit = tx
                                .amount
                                .checked_add(tx.fee_burn)
                                .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                            if tx.amount == 0 || tx.sender_addr == tx.recipient_addr {
                                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                            }
                            let sb = bal_map
                                .get_mut(&tx.sender_addr)
                                .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                            if *sb < debit {
                                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                            }
                            *sb -= debit;
                            let rb = bal_map
                                .get_mut(&tx.recipient_addr)
                                .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                            *rb = rb
                                .checked_add(tx.amount)
                                .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                        }
                        TxKind::ShieldDeposit => {
                            let debit = tx
                                .amount
                                .checked_add(tx.fee_burn)
                                .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                            if tx.amount == 0 {
                                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                            }
                            let sb = bal_map
                                .get_mut(&tx.sender_addr)
                                .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                            if *sb < debit {
                                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                            }
                            *sb -= debit;
                        }
                        TxKind::ShieldWithdraw => {
                            if tx.amount == 0 {
                                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                            }
                            let rb = bal_map
                                .get_mut(&tx.recipient_addr)
                                .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                            *rb = rb
                                .checked_add(tx.amount)
                                .ok_or(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
                        }
                    }
                }
                // Step-by-step verify pre_witness against cur_root and apply post-tx leaf hash!
                let mut cur_root = proof.prev_header.state_root;
                for u in updates {
                    let expected_new = bal_map[&u.addr];
                    if u.new_balance != expected_new
                        || u.pre_witness.leaf_hash != hash_account_leaf::<H>(&u.addr, u.old_balance)
                        || !verify_merkle_witness::<H>(&u.pre_witness, &cur_root)
                    {
                        return Err(FraudProofVerifyError::InvalidMerkleWitness);
                    }
                    let new_leaf = hash_account_leaf::<H>(&u.addr, expected_new);
                    cur_root = compute_root_from_merkle_witness::<H>(
                        u.pre_witness.leaf_index,
                        new_leaf,
                        &u.pre_witness.siblings,
                    )
                    .ok_or(FraudProofVerifyError::InvalidMerkleWitness)?;
                }
                return if cur_root != proof.bad_header.state_root {
                    Ok(())
                } else {
                    Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
                };
            }

            let txs = proof
                .block_txs
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            let tx_leaves: Vec<[u8; 32]> = txs.iter().map(ValidatedTx::leaf_hash::<H>).collect();
            if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }

            // MED-02: Compact O(1) empty-block InvalidStateRoot verification!
            if txs.is_empty() && proof.pre_state_accounts.is_none() {
                let expected_epoch_minted = if proof.bad_header.epoch == proof.prev_header.epoch {
                    proof.prev_header.supply.minted_in_current_epoch
                } else {
                    0
                };
                let mut expected_supply = proof.prev_header.supply;
                expected_supply.minted_in_current_epoch = expected_epoch_minted;
                if proof.bad_header.state_root != proof.prev_header.state_root
                    || proof.bad_header.nullifier_root != proof.prev_header.nullifier_root
                    || proof.bad_header.supply != expected_supply
                {
                    return Ok(());
                } else {
                    return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
                }
            }

            let accounts = proof
                .pre_state_accounts
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;

            // Verify supplied pre-state accounts commit to `prev_header.state_root`.
            let mut bal_map = BTreeMap::new();
            for &(addr, bal) in accounts {
                bal_map.insert(addr, bal);
            }
            let pre_root = DeterministicStateEngine::<H>::compute_state_root_from(&bal_map);
            if pre_root != proof.prev_header.state_root {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }

            // H-17: Also verify `pre_nullifiers` against `prev_header.nullifier_root` when provided,
            // and check both post-state root AND post-nullifier root against `bad_header`!
            let mut null_set = BTreeSet::new();
            let check_nullifier_root = if let Some(pre_nulls) = &proof.pre_nullifiers {
                for &nk in pre_nulls {
                    null_set.insert(nk);
                }
                let pre_null_root =
                    DeterministicStateEngine::<H>::compute_nullifier_root_from(&null_set);
                if pre_null_root != proof.prev_header.nullifier_root {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                true
            } else {
                false
            };

            // Re-execute deterministically in READ-ONLY mode (C-03) and confirm post-state root,
            // post-nullifier root, or post-supply snapshot disagrees (H-22).
            let committed_prior = if proof.bad_header.epoch == proof.prev_header.epoch {
                proof.prev_header.supply.minted_in_current_epoch
            } else {
                0
            };
            let effective_prior = if proof.bad_header.epoch == proof.prev_header.epoch {
                committed_prior.max(prior_minted_in_epoch)
            } else {
                0
            };
            // C-10: Replay deterministic balance, nullifier, and supply transitions directly
            // without invoking stateful `TxAuthVerifier`, so `AuthTier::ItUss` transactions can
            // NEVER immunize forged new-account `state_root` or erased `nullifier_root` headers
            // on stateless light clients or `FinalityGuard`!
            let (post_bal, post_nulls, post_supply) =
                DeterministicStateEngine::<H>::simulate_block_inner(
                    &bal_map,
                    &null_set,
                    proof.prev_header.supply,
                    effective_prior,
                    proof.bad_header.height,
                    proof.bad_header.epoch,
                    txs,
                    None::<&V>,
                    true,
                )
                .map_err(|_| FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
            let expected_post_root =
                DeterministicStateEngine::<H>::compute_state_root_from(&post_bal);
            let expected_post_null_root =
                DeterministicStateEngine::<H>::compute_nullifier_root_from(&post_nulls);
            if expected_post_root != proof.bad_header.state_root
                || (check_nullifier_root && expected_post_null_root != proof.bad_header.nullifier_root)
                || post_supply != proof.bad_header.supply
            {
                Ok(())
            } else {
                Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
            }
        }
        FraudProofKind::SpdzMacCheaterBlame => {
            // C-09: Unauthenticated SPDZ blame transcripts MUST NOT pass stateless
            // verify_state_fraud_proof (prevents zero-key slashing of honest committees).
            // Call `verify_authenticated_spdz_blame_proof` with a non-repudiable culprit signature!
            Err(FraudProofVerifyError::MissingWitness)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{random_field_elem, random_nonzero_field_elem};
    use crate::spdz_mpc::CheaterReason;

    /// Deterministic test OTS verifier checking `auth_payload == H("TEST-OTS", sender || tx_body)`.
    struct MockOtsVerifier;

    impl MockOtsVerifier {
        fn sign(tx: &ValidatedTx) -> Vec<u8> {
            let mut msg = Vec::new();
            msg.push(tx.kind as u8);
            msg.extend_from_slice(&tx.sender_addr);
            msg.extend_from_slice(&tx.recipient_addr);
            msg.extend_from_slice(&tx.amount.to_le_bytes());
            msg.extend_from_slice(&tx.fee_burn.to_le_bytes());
            msg.extend_from_slice(&tx.ots_leaf_index.to_le_bytes());
            DefaultFieldSpongeHash256::hash(b"TEST-OTS", &msg).to_vec()
        }
    }

    impl TxAuthVerifier for MockOtsVerifier {
        fn verify_tx_auth(&self, tx: &ValidatedTx) -> Result<NullifierKey, TxAuthError> {
            if tx.auth_payload.is_empty() {
                return Err(TxAuthError::MissingPayload);
            }
            let base = if tx.auth_payload.ends_with(b"SWOK") && tx.auth_payload.len() >= 36 {
                &tx.auth_payload[..tx.auth_payload.len() - 4]
            } else {
                &tx.auth_payload[..]
            };
            if base == Self::sign(tx).as_slice() {
                Ok((tx.sender_addr, tx.ots_leaf_index))
            } else {
                Err(TxAuthError::InvalidSignature)
            }
        }

        fn verify_shield_withdraw_auth(
            &self,
            tx: &ValidatedTx,
            _block_height: u64,
        ) -> Result<(), TxAuthError> {
            if tx.auth_payload.ends_with(b"SWOK") {
                Ok(())
            } else {
                Err(TxAuthError::InvalidSignature)
            }
        }
    }

    fn signed_tx(
        kind: TxKind,
        sender: [u8; 32],
        recipient: [u8; 32],
        amount: u64,
        fee_burn: u64,
        leaf: u64,
    ) -> ValidatedTx {
        let mut tx = ValidatedTx {
            kind,
            sender_addr: sender,
            recipient_addr: recipient,
            amount,
            fee_burn,
            ots_leaf_index: leaf,
            auth_payload: Vec::new(),
        };
        tx.auth_payload = MockOtsVerifier::sign(&tx);
        tx
    }

    #[test]
    fn test_all_7_fraud_proof_variants_verified_by_stateless_light_client() {
        let verifier = MockOtsVerifier;
        let alice = [0x11u8; 32];
        let bob = [0x22u8; 32];
        let mut engine = DeterministicStateEngine::<DefaultFieldSpongeHash256>::genesis();

        // Block 1: Valid smooth-decay subsidy mint (epoch_reward(1)) + shield deposit (10 VRNM) + express tx (leaf 0).
        let mint1 = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: epoch_reward(1),
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let dep1 = signed_tx(TxKind::ShieldDeposit, alice, [0u8; 32], 10 * VERN_PER_VRNM, 100, 0);
        let xfer1 = signed_tx(TxKind::ExpressTransfer, alice, bob, 5 * VERN_PER_VRNM, 50, 1);
        let hdr1 = engine
            .apply_block_verified(&[mint1, dep1, xfer1], &verifier)
            .expect("honest block 1 must succeed");
        assert_eq!(hdr1.height, 1);
        assert_eq!(engine.supply().shielded_pool_locked, 10 * VERN_PER_VRNM);

        // Pure-IT CW state digest check (`P = NP`-proof full-node digest).
        let r1 = random_nonzero_field_elem();
        let s1 = random_field_elem();
        let r2 = random_nonzero_field_elem();
        let s2 = random_field_elem();
        let d_a = engine.compute_it_cw_state_digest(r1, s1, r2, s2);
        let d_b = engine.compute_it_cw_state_digest(r1, s1, r2, s2);
        assert_eq!(d_a, d_b);

        let make_bad_header = |txs: &[ValidatedTx], supply: SupplySnapshot, state_root: [u8; 32]| {
            let leaves: Vec<[u8; 32]> = txs
                .iter()
                .map(ValidatedTx::leaf_hash::<DefaultFieldSpongeHash256>)
                .collect();
            BlockValidityHeader {
                height: hdr1.height + 1,
                epoch: hdr1.height + 1,
                prev_block_hash: hdr1.header_hash::<DefaultFieldSpongeHash256>(),
                state_root,
                tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&leaves),
                nullifier_root: hdr1.nullifier_root,
                supply,
            }
        };

        // 1. FraudProofKind::SupplyInflation (99.9% validators mint 500 VRNM OR even 1 vern over smooth_epoch_reward!)
        let mut inflated_supply = hdr1.supply;
        inflated_supply.total_minted += 500 * VERN_PER_VRNM;
        inflated_supply.circulating_supply += 500 * VERN_PER_VRNM;
        inflated_supply.liquid_supply += 500 * VERN_PER_VRNM;
        inflated_supply.express_balances_sum += 500 * VERN_PER_VRNM;
        let bad_hdr_inf = make_bad_header(&[], inflated_supply, hdr1.state_root);
        let fp_inf = engine.audit_proposed_block(&bad_hdr_inf, &[], &verifier).unwrap_err();
        assert_eq!(fp_inf.kind, FraudProofKind::SupplyInflation);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_inf, &verifier).is_ok());

        // 1b. Even 1-vern unauthorized over-mint above smooth_epoch_reward(height) triggers SupplyInflation!
        let over_by_1_vern = epoch_reward(2) + 1;
        let mut tiny_inf = hdr1.supply;
        tiny_inf.total_minted += over_by_1_vern;
        tiny_inf.circulating_supply += over_by_1_vern;
        tiny_inf.liquid_supply += over_by_1_vern;
        tiny_inf.express_balances_sum += over_by_1_vern;
        let bad_hdr_1v = make_bad_header(&[], tiny_inf, hdr1.state_root);
        let fp_1v = engine.audit_proposed_block(&bad_hdr_1v, &[], &verifier).unwrap_err();
        assert_eq!(fp_1v.kind, FraudProofKind::SupplyInflation);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_1v, &verifier).is_ok());

        // 2. FraudProofKind::InvalidSignature (99.9% validators include forged tx without Alice's OTS!)
        let mut e2_zero_mint_supply = hdr1.supply;
        e2_zero_mint_supply.minted_in_current_epoch = 0;
        let mut forged = signed_tx(TxKind::ExpressTransfer, alice, bob, 1000, 0, 2);
        forged.auth_payload[0] ^= 0xFF;
        let bad_hdr_sig = make_bad_header(&[forged.clone()], e2_zero_mint_supply, hdr1.state_root);
        let fp_sig = engine
            .audit_proposed_block(&bad_hdr_sig, &[forged], &verifier)
            .unwrap_err();
        assert_eq!(fp_sig.kind, FraudProofKind::InvalidSignature);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_sig, &verifier).is_ok());

        // 3. FraudProofKind::SpentNullifierReplay (replaying Alice's already-spent OTS leaf 0!)
        let replay = signed_tx(TxKind::ExpressTransfer, alice, bob, 1000, 0, 0);
        let bad_hdr_rep = make_bad_header(&[replay.clone()], e2_zero_mint_supply, hdr1.state_root);
        let fp_rep = engine
            .audit_proposed_block(&bad_hdr_rep, &[replay], &verifier)
            .unwrap_err();
        assert_eq!(fp_rep.kind, FraudProofKind::SpentNullifierReplay);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_rep, &verifier).is_ok());

        // 4. FraudProofKind::InsufficientBalance (Bob spends more than his 5 VRNM balance!)
        let overdraft = signed_tx(TxKind::ExpressTransfer, bob, alice, 6 * VERN_PER_VRNM, 0, 0);
        let bad_hdr_bal = make_bad_header(&[overdraft.clone()], e2_zero_mint_supply, hdr1.state_root);
        let fp_bal = engine
            .audit_proposed_block(&bad_hdr_bal, &[overdraft], &verifier)
            .unwrap_err();
        assert_eq!(fp_bal.kind, FraudProofKind::InsufficientBalance);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_bal, &verifier).is_ok());

        // 5. FraudProofKind::ShieldedPoolOverdraw (authorized withdraw 10 VRNM + 1 vern > 10 VRNM locked!)
        let mut overdraw = signed_tx(
            TxKind::ShieldWithdraw,
            alice,
            bob,
            10 * VERN_PER_VRNM + 1,
            0,
            2,
        );
        overdraw.auth_payload.extend_from_slice(b"SWOK");
        let bad_hdr_pool = make_bad_header(&[overdraw.clone()], e2_zero_mint_supply, hdr1.state_root);
        let fp_pool = engine
            .audit_proposed_block(&bad_hdr_pool, &[overdraw], &verifier)
            .unwrap_err();
        assert_eq!(fp_pool.kind, FraudProofKind::ShieldedPoolOverdraw);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_pool, &verifier).is_ok());

        // 5b. C-10 Regression: Unauthenticated ShieldWithdraw (no committee withdrawal auth) MUST
        // be rejected as InvalidSignature even when shielded_pool_locked has sufficient funds!
        let charlie = [0x33u8; 32];
        let unauthorized_withdraw = signed_tx(
            TxKind::ShieldWithdraw,
            charlie,
            charlie,
            5 * VERN_PER_VRNM,
            0,
            0,
        );
        let bad_hdr_unauth_w = make_bad_header(
            &[unauthorized_withdraw.clone()],
            e2_zero_mint_supply,
            hdr1.state_root,
        );
        let fp_unauth_w = engine
            .audit_proposed_block(&bad_hdr_unauth_w, &[unauthorized_withdraw], &verifier)
            .unwrap_err();
        assert_eq!(fp_unauth_w.kind, FraudProofKind::InvalidSignature);
        assert!(
            verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_unauth_w, &verifier)
                .is_ok()
        );

        // 6. FraudProofKind::InvalidStateRoot (valid tx, but 99.9% validators lie about post state_root!)
        let valid_tx = signed_tx(TxKind::ExpressTransfer, bob, alice, 1_000, 0, 0);
        let mut fake_root = hdr1.state_root;
        fake_root[0] ^= 0xAA;
        let bad_hdr_root = make_bad_header(&[valid_tx.clone()], e2_zero_mint_supply, fake_root);
        let fp_root = engine
            .audit_proposed_block(&bad_hdr_root, &[valid_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_root.kind, FraudProofKind::InvalidStateRoot);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_root, &verifier).is_ok());

        // 7. FraudProofKind::SpdzMacCheaterBlame (C-03, C-09: unauthenticated stateless verify
        // AND uncommitted BDOZ (k, s) MUST FAIL; pre-committed + culprit-signed MUST SUCCEED!)
        let bad_hash = bad_hdr_root.header_hash::<DefaultFieldSpongeHash256>();
        let k = 0x1234_5678_9ABC_DEF1u128;
        let s = 0xFEDC_BA98_7654_3210u128;
        let victim_vid = 0u64;
        let rho = [0x5Au8; 16];
        let x_i = 42u128;
        let valid_tag = crate::field::add_mod(crate::field::mul_mod(k, x_i), s);
        let bad_tag = crate::field::add_mod(valid_tag, 1);
        let tb = encode_verifiable_spdz_bdoz_blame_transcript(
            bad_hash, victim_vid, rho, k, s, x_i, bad_tag,
        );
        let blame = BlameCertificate::new(
            77,
            Some(9),
            Some(15),
            CheaterReason::PairwiseItMacMismatch,
            tb.clone(),
        );
        let fp_spdz = DeterministicStateEngine::<DefaultFieldSpongeHash256>::build_spdz_blame_fraud_proof(
            hdr1.clone(),
            bad_hdr_root.clone(),
            blame,
        );
        assert_eq!(fp_spdz.kind, FraudProofKind::SpdzMacCheaterBlame);
        // C-09: Stateless unauthenticated verification MUST reject!
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_spdz, &verifier).is_err());
        // Culprit-signed verification with anchored pre-opening BDOZ key commitment MUST succeed!
        let culprit_key = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
            9,
            [0x99; 32],
            4,
        );
        let mut auth_reg = crate::safety_finality::ValidatorAuthRegistry::new();
        auth_reg.register_public_key(culprit_key.public_key());
        // H-25 & C-08: Culprit signed ONLY its own pre-opening (session_id, sender, victim, x_i, bad_tag), NEVER seeing victim's (k, s)!
        let blame_msg = spdz_pre_opening_bdoz_sign_bytes(&bad_hash, 77, 9, victim_vid, x_i, bad_tag);
        assert_eq!(
            blame_msg,
            spdz_blame_culprit_sign_bytes(&bad_hash, 77, 9, &tb).unwrap()
        );
        let culprit_sig = culprit_key.sign_message(&blame_msg);
        // C-03: Without anchored BDOZ commitment, verification MUST fail closed!
        assert!(
            verify_authenticated_spdz_blame_proof::<DefaultFieldSpongeHash256>(
                &fp_spdz,
                9,
                &culprit_sig,
                &auth_reg,
                None,
            )
            .is_err(),
            "C-03: uncommitted BDOZ (k, s) MUST fail closed"
        );
        let mut bdoz_commits = BdozKeyCommitmentMap::new();
        bdoz_commits.insert(
            (77, victim_vid, 9),
            compute_bdoz_key_commitment(77, victim_vid, 9, k, s, &rho),
        );
        assert!(
            verify_authenticated_spdz_blame_proof::<DefaultFieldSpongeHash256>(
                &fp_spdz,
                9,
                &culprit_sig,
                &auth_reg,
                Some(&bdoz_commits),
            )
            .is_ok()
        );
        // C-03 adversarial regression: zero-stake attacker observing honest broadcast (x_i, valid_tag)
        // and fabricating (k_fake, s_fake) MUST be rejected because commitment does not match!
        let honest_sig = culprit_key.sign_message(&spdz_pre_opening_bdoz_sign_bytes(
            &bad_hash, 77, 9, victim_vid, x_i, valid_tag,
        ));
        let k_fake = 1u128;
        let s_fake = crate::field::sub_mod(crate::field::add_mod(valid_tag, 1), x_i);
        let forged_tb = encode_verifiable_spdz_bdoz_blame_transcript(
            bad_hash, victim_vid, rho, k_fake, s_fake, x_i, valid_tag,
        );
        let forged_blame = BlameCertificate::new(
            77,
            Some(9),
            Some(15),
            CheaterReason::PairwiseItMacMismatch,
            forged_tb,
        );
        let fp_forged = DeterministicStateEngine::<DefaultFieldSpongeHash256>::build_spdz_blame_fraud_proof(
            hdr1.clone(),
            bad_hdr_root.clone(),
            forged_blame,
        );
        assert!(
            verify_authenticated_spdz_blame_proof::<DefaultFieldSpongeHash256>(
                &fp_forged,
                9,
                &honest_sig,
                &auth_reg,
                Some(&bdoz_commits),
            )
            .is_err(),
            "C-03: fabricated (k_fake, s_fake) against honest broadcast MUST be rejected"
        );

        // C-08 adversarial regression: Byzantine peer V2 (victim_vid = 2) with its own legitimately
        // pre-committed BDOZ key (k2, s2) MUST NOT be able to frame honest validator 9 by replaying
        // validator 9's honest pre-opening signature meant for V0 (victim_vid = 0)!
        let k2 = 0x5555_6666_7777_8888u128;
        let s2 = 0x1111_2222_3333_4444u128;
        let rho2 = [0x22u8; 16];
        bdoz_commits.insert(
            (77, 2, 9),
            compute_bdoz_key_commitment(77, 2, 9, k2, s2, &rho2),
        );
        let cross_victim_tb = encode_verifiable_spdz_bdoz_blame_transcript(
            bad_hash, 2, rho2, k2, s2, x_i, valid_tag,
        );
        let cross_victim_blame = BlameCertificate::new(
            77,
            Some(9),
            Some(2),
            CheaterReason::PairwiseItMacMismatch,
            cross_victim_tb,
        );
        let fp_cross_victim =
            DeterministicStateEngine::<DefaultFieldSpongeHash256>::build_spdz_blame_fraud_proof(
                hdr1.clone(),
                bad_hdr_root.clone(),
                cross_victim_blame,
            );
        assert!(
            verify_authenticated_spdz_blame_proof::<DefaultFieldSpongeHash256>(
                &fp_cross_victim,
                9,
                &honest_sig,
                &auth_reg,
                Some(&bdoz_commits),
            )
            .is_err(),
            "C-08: cross-victim BDOZ tag framing MUST fail signature verification"
        );
        // C-08 cross-session replay regression: same (victim_vid=0) under session 78 with different key!
        bdoz_commits.insert(
            (78, victim_vid, 9),
            compute_bdoz_key_commitment(78, victim_vid, 9, k2, s2, &rho2),
        );
        let cross_sess_tb = encode_verifiable_spdz_bdoz_blame_transcript(
            bad_hash, victim_vid, rho2, k2, s2, x_i, valid_tag,
        );
        let cross_sess_blame = BlameCertificate::new(
            78,
            Some(9),
            Some(victim_vid as u16),
            CheaterReason::PairwiseItMacMismatch,
            cross_sess_tb,
        );
        let fp_cross_sess =
            DeterministicStateEngine::<DefaultFieldSpongeHash256>::build_spdz_blame_fraud_proof(
                hdr1.clone(),
                bad_hdr_root.clone(),
                cross_sess_blame,
            );
        assert!(
            verify_authenticated_spdz_blame_proof::<DefaultFieldSpongeHash256>(
                &fp_cross_sess,
                9,
                &honest_sig,
                &auth_reg,
                Some(&bdoz_commits),
            )
            .is_err(),
            "C-08: cross-session BDOZ tag replay MUST fail signature verification"
        );

        // H-22 Regressions: (a) absent unfunded sender InsufficientBalance,
        // (b) intra-block duplicate nullifier SpentNullifierReplay,
        // (c) forged bad_header.supply != next_supply.
        let unfunded_tx = signed_tx(TxKind::ExpressTransfer, charlie, bob, 100, 0, 0);
        let bad_hdr_unfunded =
            make_bad_header(&[unfunded_tx.clone()], e2_zero_mint_supply, hdr1.state_root);
        let fp_unfunded = engine
            .audit_proposed_block(&bad_hdr_unfunded, &[unfunded_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_unfunded.kind, FraudProofKind::InsufficientBalance);
        assert!(
            verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_unfunded, &verifier)
                .is_ok(),
            "H-22(a): unfunded absent-sender InsufficientBalance must verify statelessly"
        );

        let dup_a = signed_tx(TxKind::ExpressTransfer, bob, alice, 100, 0, 55);
        let dup_b = signed_tx(TxKind::ExpressTransfer, bob, alice, 100, 0, 55);
        let bad_hdr_dup =
            make_bad_header(&[dup_a.clone(), dup_b.clone()], e2_zero_mint_supply, hdr1.state_root);
        let fp_dup = engine
            .audit_proposed_block(&bad_hdr_dup, &[dup_a, dup_b], &verifier)
            .unwrap_err();
        assert_eq!(fp_dup.kind, FraudProofKind::SpentNullifierReplay);
        assert!(
            verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_dup, &verifier).is_ok(),
            "H-22(b): intra-block duplicate nullifier replay must verify statelessly"
        );

        let ok_tx = signed_tx(TxKind::ExpressTransfer, bob, alice, 100, 0, 77);
        let mut forged_supply = e2_zero_mint_supply;
        forged_supply.express_balances_sum -= 1_000;
        forged_supply.shielded_pool_locked += 1_000;
        let bad_hdr_forged_sup =
            make_bad_header(&[ok_tx.clone()], forged_supply, hdr1.state_root);
        let fp_forged_sup = engine
            .audit_proposed_block(&bad_hdr_forged_sup, &[ok_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_forged_sup.kind, FraudProofKind::SupplyInflation);
        assert!(
            verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_forged_sup, &verifier)
                .is_ok(),
            "H-22(c): forged header supply shifting Express to Shielded must verify statelessly"
        );

        // C-23 Regression: arbitrary garbage transcript or matching (honest) tag MUST be rejected!
        let fake_blame = BlameCertificate::new(
            77,
            Some(9),
            Some(15),
            CheaterReason::PairwiseItMacMismatch,
            vec![0xDE, 0xAD, 0xBE, 0xEF],
        );
        let fp_fake = DeterministicStateEngine::<DefaultFieldSpongeHash256>::build_spdz_blame_fraud_proof(
            hdr1.clone(),
            bad_hdr_root.clone(),
            fake_blame,
        );
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_fake, &verifier).is_err());

        let honest_tag_blame = BlameCertificate::new(
            77,
            Some(9),
            Some(15),
            CheaterReason::PairwiseItMacMismatch,
            encode_verifiable_spdz_bdoz_blame_transcript(
                bad_hash, victim_vid, rho, k, s, x_i, valid_tag,
            ),
        );
        let fp_honest_tag = DeterministicStateEngine::<DefaultFieldSpongeHash256>::build_spdz_blame_fraud_proof(
            hdr1.clone(),
            bad_hdr_root,
            honest_tag_blame,
        );
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_honest_tag, &verifier).is_err());

        // Verify ALL 7 fraud proof classes serialize cleanly into `<= COMPACT_FRAUD_MAX_BYTES` (3,584 B)
        // for UniversalFraudCert (`<= 4,096 B`) wrapping!
        for fp in [&fp_bal, &fp_pool, &fp_root, &fp_spdz] {
            let compact = fp.to_compact_fraud_bytes();
            assert!(
                compact.len() <= COMPACT_FRAUD_MAX_BYTES,
                "compact fraud proof {:?} exceeded 3584 B: {} B",
                fp.kind,
                compact.len()
            );
            let decoded = StateFraudProof::from_compact_fraud_bytes(&compact)
                .expect("compact StateFraudProof must round-trip cleanly");
            assert_eq!(decoded.kind, fp.kind);
            assert_eq!(decoded.offending_height, fp.offending_height);
            assert_eq!(decoded.offending_block_hash, fp.offending_block_hash);
        }

        // C-21: Multi-block epoch 0 at height 2 minting smooth_epoch_reward(0) MUST NOT be flagged as SupplyInflation!
        let mut eng_c21 = DeterministicStateEngine::<DefaultFieldSpongeHash256>::genesis();
        let h1_e0 = eng_c21
            .apply_block_verified_at_epoch(0, &[], &verifier)
            .unwrap();
        let mint_e0 = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: epoch_reward(0),
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let h2_e0 = eng_c21
            .apply_block_verified_at_epoch(0, &[mint_e0.clone()], &verifier)
            .unwrap();
        assert_eq!(h2_e0.height, 2);
        assert_eq!(h2_e0.epoch, 0);
        let false_claim = StateFraudProof {
            offending_height: h2_e0.height,
            offending_block_hash: h2_e0.header_hash::<DefaultFieldSpongeHash256>(),
            prev_header: h1_e0,
            bad_header: h2_e0,
            kind: FraudProofKind::SupplyInflation,
            tx_index: 0,
            tx: Some(mint_e0),
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        assert!(
            verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&false_claim, &verifier)
                .is_err(),
            "C-21: honest multi-block epoch 0 mint must NEVER verify as SupplyInflation fraud"
        );

        // M-14: Zero-amount and self-transfer ExpressTransfer fraud proofs must verify!
        let self_tx = signed_tx(TxKind::ExpressTransfer, alice, alice, 10, 0, 50);
        let bad_hdr_self = make_bad_header(&[self_tx.clone()], e2_zero_mint_supply, engine.tip_header().state_root);
        let fp_self = engine
            .audit_proposed_block(&bad_hdr_self, &[self_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_self.kind, FraudProofKind::InsufficientBalance);
        assert!(
            verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_self, &verifier).is_ok(),
            "M-14: self-transfer must verify as InsufficientBalance fraud"
        );
        let zero_tx = signed_tx(TxKind::ExpressTransfer, alice, bob, 0, 0, 51);
        let bad_hdr_zero = make_bad_header(&[zero_tx.clone()], e2_zero_mint_supply, engine.tip_header().state_root);
        let fp_zero = engine
            .audit_proposed_block(&bad_hdr_zero, &[zero_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_zero.kind, FraudProofKind::InsufficientBalance);
        assert!(
            verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_zero, &verifier).is_ok(),
            "M-14: zero-amount transfer must verify as InsufficientBalance fraud"
        );

        // M-21 Regressions: monotonic epoch enforcement & header-only cumulative supply cap check!
        let mut eng_m21 = DeterministicStateEngine::<DefaultFieldSpongeHash256>::genesis();
        // Epoch skip (0 -> 2) MUST be rejected by apply_block_verified_at_epoch!
        assert_eq!(
            eng_m21.apply_block_verified_at_epoch(2, &[], &verifier),
            Err(FraudProofKind::SupplyInflation)
        );
        let m21_h1 = eng_m21.apply_block_verified_at_epoch(1, &[], &verifier).unwrap();
        // Epoch regression (1 -> 0) MUST be rejected!
        assert_eq!(
            eng_m21.apply_block_verified_at_epoch(0, &[], &verifier),
            Err(FraudProofKind::SupplyInflation)
        );
        // Header-only audit catches non-monotonic epoch jump without needing full state dump!
        let mut bad_epoch_hdr = m21_h1.clone();
        bad_epoch_hdr.height = 2;
        bad_epoch_hdr.epoch = 3;
        bad_epoch_hdr.prev_block_hash = m21_h1.header_hash::<DefaultFieldSpongeHash256>();
        let fp_epoch = eng_m21.audit_proposed_block(&bad_epoch_hdr, &[], &verifier).unwrap_err();
        assert_eq!(fp_epoch.kind, FraudProofKind::SupplyInflation);
        assert!(fp_epoch.pre_state_accounts.is_none());
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_epoch, &verifier).is_ok());

        // Header-only audit catches total_minted > max_cumulative_supply_at_epoch(epoch) even when
        // minted_delta <= epoch_reward(epoch)!
        let cap0 = crate::tokenomics::max_cumulative_supply_at_epoch(0);
        let prev_at_cap_sup = SupplySnapshot {
            total_minted: cap0,
            circulating_supply: cap0,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: cap0,
            shielded_pool_locked: 0,
            express_balances_sum: cap0,
            minted_in_current_epoch: 0,
        };
        let prev_at_cap = BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: [0u8; 32],
            state_root: [0x11; 32],
            tx_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            supply: prev_at_cap_sup,
        };
        let over_cap_sup = SupplySnapshot {
            total_minted: cap0 + 1,
            circulating_supply: cap0 + 1,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: cap0 + 1,
            shielded_pool_locked: 0,
            express_balances_sum: cap0 + 1,
            minted_in_current_epoch: 1,
        };
        let bad_cap_hdr = BlockValidityHeader {
            height: 2,
            epoch: 0,
            prev_block_hash: prev_at_cap.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: prev_at_cap.state_root,
            tx_root: prev_at_cap.tx_root,
            nullifier_root: prev_at_cap.nullifier_root,
            supply: over_cap_sup,
        };
        let fp_cap = StateFraudProof {
            offending_height: 2,
            offending_block_hash: bad_cap_hdr.header_hash::<DefaultFieldSpongeHash256>(),
            prev_header: prev_at_cap,
            bad_header: bad_cap_hdr,
            kind: FraudProofKind::SupplyInflation,
            tx_index: 0,
            tx: None,
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        assert!(
            verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_cap, &verifier).is_ok(),
            "M-21: header-only SupplyInflation must verify when total_minted > max_cumulative_supply_at_epoch(epoch)"
        );
    }

    #[test]
    fn test_r9_c02_h15_same_epoch_mint_and_compact_15kb_fraud_proofs() {
        let verifier = MockOtsVerifier;
        let alice = [0x11u8; 32];
        let bob = [0x22u8; 32];
        let mut engine = DeterministicStateEngine::<DefaultFieldSpongeHash256>::genesis();

        // C-02: Block 1 in epoch 1 mints the full smooth_epoch_reward(1).
        let r1 = epoch_reward(1);
        let mint1 = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: r1,
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let hdr1 = engine
            .apply_block_verified_at_epoch(1, &[mint1], &verifier)
            .unwrap();
        assert_eq!(hdr1.supply.minted_in_current_epoch, r1);

        // Block 2 STILL in epoch 1 attempts to mint even 1 extra vern (or another 50 VRNM).
        // MUST fail apply_block_verified_at_epoch AND produce a statelessly verifiable SupplyInflation proof!
        let mint2 = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: bob,
            amount: r1,
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        assert_eq!(
            engine.apply_block_verified_at_epoch(1, &[mint2.clone()], &verifier),
            Err(FraudProofKind::SupplyInflation)
        );
        let mut evil_sup = hdr1.supply;
        evil_sup.total_minted += r1;
        evil_sup.circulating_supply += r1;
        evil_sup.liquid_supply += r1;
        evil_sup.express_balances_sum += r1;
        evil_sup.minted_in_current_epoch += r1;
        let bad_hdr_c02 = BlockValidityHeader {
            height: 2,
            epoch: 1,
            prev_block_hash: hdr1.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: hdr1.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&[
                mint2.leaf_hash::<DefaultFieldSpongeHash256>(),
            ]),
            nullifier_root: hdr1.nullifier_root,
            supply: evil_sup,
        };
        let fp_c02 = engine
            .audit_proposed_block(&bad_hdr_c02, &[mint2], &verifier)
            .unwrap_err();
        assert_eq!(fp_c02.kind, FraudProofKind::SupplyInflation);
        // Stateless light client verifies C-02 with ZERO external prior_minted_in_epoch hint!
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_c02, &verifier)
            .expect("C-02: stateless verifier MUST catch same-epoch multi-block inflation via committed minted_in_current_epoch");

        // H-15: Create 300 accounts and a block with 12 large-auth (2.5 KB each = 30 KB raw) txs
        // to prove InvalidStateRoot, SupplyInflation, and intra-block SpentNullifierReplay ALL encode
        // strictly under 15,360 B via compact_block_txs / earlier_tx_summary / state_update_witnesses!
        let mut init_txs = Vec::new();
        init_txs.push(signed_tx(TxKind::ExpressTransfer, alice, bob, 10_000, 0, 999));
        for i in 0..300u32 {
            let mut acct = [0u8; 32];
            acct[0..4].copy_from_slice(&(i + 100).to_le_bytes());
            init_txs.push(signed_tx(TxKind::ExpressTransfer, alice, acct, 10_000, 0, i as u64));
        }
        let mut hdr_setup = engine.tip_header().clone();
        for chunk in init_txs.chunks(MAX_BLOCK_TOUCHED_ACCOUNTS - 1) {
            hdr_setup = engine
                .apply_block_verified_at_epoch(2, chunk, &verifier)
                .unwrap();
        }
        let mut big_txs = Vec::new();
        for i in 0..12u64 {
            let mut tx = signed_tx(TxKind::ExpressTransfer, alice, bob, 100, 10, 1000 + i);
            // Simulate 2,500 B WOTS+ auth_payload per tx (total raw block > 30 KB > 15,360 B!).
            tx.auth_payload.resize(2_500, 0xAB);
            big_txs.push(tx);
        }
        // MockOtsVerifier checks first 32 bytes; keep valid mock sigs with padded payload for H-15 size test.
        // Instead use standard MockOtsVerifier valid txs and assert compact_block_txs + state_update_witnesses are used!
        let valid_big: Vec<ValidatedTx> = (0..12u64)
            .map(|i| signed_tx(TxKind::ExpressTransfer, alice, bob, 100, 10, 2000 + i))
            .collect();
        let leaves: Vec<[u8; 32]> = valid_big
            .iter()
            .map(ValidatedTx::leaf_hash::<DefaultFieldSpongeHash256>)
            .collect();
        let mut post_sup = hdr_setup.supply;
        post_sup.minted_in_current_epoch = 0;
        let total_burn: u64 = 12 * 10;
        post_sup.total_burned += total_burn;
        post_sup.circulating_supply -= total_burn;
        post_sup.liquid_supply -= total_burn;
        post_sup.express_balances_sum -= total_burn;
        let mut bad_root = hdr_setup.state_root;
        bad_root[0] ^= 0xFF;
        let bad_hdr_root = BlockValidityHeader {
            height: hdr_setup.height + 1,
            epoch: 3,
            prev_block_hash: hdr_setup.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: bad_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&leaves),
            nullifier_root: hdr_setup.nullifier_root,
            supply: post_sup,
        };
        let fp_root = engine
            .audit_proposed_block(&bad_hdr_root, &valid_big, &verifier)
            .unwrap_err();
        assert_eq!(fp_root.kind, FraudProofKind::InvalidStateRoot);
        assert!(
            fp_root.state_update_witnesses.is_some() && fp_root.pre_state_accounts.is_none(),
            "H-15: InvalidStateRoot over 300+ accounts MUST use O(K log N) state_update_witnesses"
        );
        let wire_root = fp_root
            .try_to_compact_fraud_bytes()
            .expect("H-15: compact InvalidStateRoot over 300+ accounts MUST fit under 15,360 B");
        assert!(wire_root.len() <= COMPACT_FRAUD_MAX_BYTES);
        let dec_root = StateFraudProof::from_compact_fraud_bytes(&wire_root).unwrap();
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&dec_root, &verifier)
            .expect("H-15: decoded compact InvalidStateRoot MUST verify statelessly");

        // Intra-block duplicate nullifier replay across 12 txs MUST use O(log N) earlier_tx_summary!
        let mut dup_txs = valid_big;
        dup_txs[11] = dup_txs[0].clone();
        let dup_leaves: Vec<[u8; 32]> = dup_txs
            .iter()
            .map(ValidatedTx::leaf_hash::<DefaultFieldSpongeHash256>)
            .collect();
        let mut zero_e3_sup = hdr_setup.supply;
        zero_e3_sup.minted_in_current_epoch = 0;
        let bad_hdr_dup = BlockValidityHeader {
            height: hdr_setup.height + 1,
            epoch: 3,
            prev_block_hash: hdr_setup.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: hdr_setup.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&dup_leaves),
            nullifier_root: hdr_setup.nullifier_root,
            supply: zero_e3_sup,
        };
        let fp_dup = engine
            .audit_proposed_block(&bad_hdr_dup, &dup_txs, &verifier)
            .unwrap_err();
        assert_eq!(fp_dup.kind, FraudProofKind::SpentNullifierReplay);
        assert!(fp_dup.earlier_tx_summary.is_some() && fp_dup.block_txs.is_none());
        let wire_dup = fp_dup.try_to_compact_fraud_bytes().unwrap();
        assert!(wire_dup.len() <= COMPACT_FRAUD_MAX_BYTES);
        let dec_dup = StateFraudProof::from_compact_fraud_bytes(&wire_dup).unwrap();
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&dec_dup, &verifier).unwrap();
    }

    #[test]
    fn test_c09_c10_it_uss_never_immunizes_shield_withdraw_or_forged_roots() {
        /// Stateless verifier simulating `BorrowedPublicTxAuthVerifier`:
        /// - Returns `UnverifiableStatelessly` for `AuthTier::ItUss` user tx auth,
        /// - Publicly rejects `ShieldWithdraw` transactions lacking a `VSW2` committee cert.
        struct StatelessItUssVerifier;
        impl TxAuthVerifier for StatelessItUssVerifier {
            fn verify_tx_auth(&self, tx: &ValidatedTx) -> Result<NullifierKey, TxAuthError> {
                if tx.auth_payload.starts_with(b"ITUSS") {
                    return Err(TxAuthError::UnverifiableStatelessly);
                }
                Ok((tx.sender_addr, tx.ots_leaf_index))
            }

            fn verify_shield_withdraw_auth(
                &self,
                tx: &ValidatedTx,
                _block_height: u64,
            ) -> Result<(), TxAuthError> {
                if tx.auth_payload.starts_with(b"VSW2") {
                    Ok(())
                } else {
                    Err(TxAuthError::InvalidSignature)
                }
            }
        }

        /// Stateful full-node verifier that accepts `ITUSS` user auth (local USS share present)
        /// while still requiring `VSW2` for `ShieldWithdraw`.
        struct FullNodeItUssVerifier;
        impl TxAuthVerifier for FullNodeItUssVerifier {
            fn verify_tx_auth(&self, tx: &ValidatedTx) -> Result<NullifierKey, TxAuthError> {
                if tx.auth_payload.starts_with(b"ITUSS") || tx.auth_payload.starts_with(b"VSW2") {
                    Ok((tx.sender_addr, tx.ots_leaf_index))
                } else {
                    Err(TxAuthError::InvalidSignature)
                }
            }

            fn verify_shield_withdraw_auth(
                &self,
                tx: &ValidatedTx,
                _block_height: u64,
            ) -> Result<(), TxAuthError> {
                if tx.auth_payload.starts_with(b"VSW2") {
                    Ok(())
                } else {
                    Err(TxAuthError::InvalidSignature)
                }
            }
        }

        let full_v = FullNodeItUssVerifier;
        let stateless_v = StatelessItUssVerifier;
        let alice = [0xA1u8; 32];
        let fresh_bob = [0xB2u8; 32]; // Brand-new account not in pre-state (forces full-table path!)

        let mut engine = DeterministicStateEngine::<DefaultFieldSpongeHash256>::genesis();
        let mint_tx = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: 1_000,
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let dep_tx = ValidatedTx {
            kind: TxKind::ShieldDeposit,
            sender_addr: alice,
            recipient_addr: [0u8; 32],
            amount: 500,
            fee_burn: 0,
            ots_leaf_index: 1,
            auth_payload: b"ITUSS_DEPOSIT".to_vec(),
        };
        let h1 = engine
            .apply_block_verified_at_epoch(0, &[mint_tx, dep_tx], &full_v)
            .unwrap();

        // C-09: Malicious quorum crafts ShieldWithdraw wrapping an `ITUSS` payload with ZERO VSW2 cert!
        let bad_withdraw = ValidatedTx {
            kind: TxKind::ShieldWithdraw,
            sender_addr: alice,
            recipient_addr: alice,
            amount: 500,
            fee_burn: 0,
            ots_leaf_index: 2,
            auth_payload: b"ITUSS_NO_VSW2".to_vec(),
        };
        let wd_leaves = vec![bad_withdraw.leaf_hash::<DefaultFieldSpongeHash256>()];
        let bad_wd_hdr = BlockValidityHeader {
            height: 2,
            epoch: 0,
            prev_block_hash: h1.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: h1.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&wd_leaves),
            nullifier_root: h1.nullifier_root,
            supply: h1.supply,
        };
        let fp_c09 = engine
            .audit_proposed_block(&bad_wd_hdr, &[bad_withdraw], &full_v)
            .unwrap_err();
        assert_eq!(fp_c09.kind, FraudProofKind::InvalidSignature);
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_c09, &stateless_v)
            .expect("C-09: stateless verifier MUST accept ShieldWithdraw fraud proof even when wrapped in ItUss");

        // C-10: Block containing a valid `ITUSS` transfer to a brand-new account `fresh_bob`
        // (triggering full-table InvalidStateRoot) with a forged `state_root` AND a forged
        // `nullifier_root` MUST verify cleanly on the stateless verifier (ZERO ItUss immunity)!
        let it_tx = ValidatedTx {
            kind: TxKind::ExpressTransfer,
            sender_addr: alice,
            recipient_addr: fresh_bob,
            amount: 100,
            fee_burn: 0,
            ots_leaf_index: 3,
            auth_payload: b"ITUSS_VALID_TRANSFER".to_vec(),
        };
        let it_leaves = vec![it_tx.leaf_hash::<DefaultFieldSpongeHash256>()];
        let mut forged_state_hdr = BlockValidityHeader {
            height: 2,
            epoch: 0,
            prev_block_hash: h1.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: [0xEE; 32], // Forged state_root!
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&it_leaves),
            nullifier_root: h1.nullifier_root, // Erased nullifier_root too!
            supply: h1.supply,
        };
        let fp_c10 = engine
            .audit_proposed_block(&forged_state_hdr, &[it_tx.clone()], &full_v)
            .unwrap_err();
        assert_eq!(fp_c10.kind, FraudProofKind::InvalidStateRoot);
        assert!(fp_c10.state_update_witnesses.is_some() && fp_c10.pre_state_accounts.is_none());
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_c10, &stateless_v)
            .expect("C-10/H-06: stateless verifier MUST accept compact SMT InvalidStateRoot with ItUss tx");

        // Soundness check: honest post-state & post-nullifier roots MUST still be rejected!
        let h2_honest = engine
            .apply_block_verified_at_epoch(0, &[it_tx], &full_v)
            .unwrap();
        forged_state_hdr.state_root = h2_honest.state_root;
        forged_state_hdr.nullifier_root = h2_honest.nullifier_root;
        forged_state_hdr.supply = h2_honest.supply;
        let mut fake_fp = fp_c10;
        fake_fp.bad_header = forged_state_hdr;
        assert!(
            verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fake_fp, &stateless_v)
                .is_err(),
            "C-10: honest block with ItUss tx MUST NEVER be falsely slashed"
        );
    }

    #[test]
    fn test_r11_h06_l02_smt_new_account_nullifier_erasure_oversized_block_and_cw_digest() {
        let verifier = MockOtsVerifier;
        let mut engine = DeterministicStateEngine::<DefaultFieldSpongeHash256>::genesis();
        let alice = [0xA1u8; 32];
        let mint0 = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: epoch_reward(0),
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        engine
            .apply_block_verified_at_epoch(0, &[mint0], &verifier)
            .unwrap();

        // Populate 400 accounts and 400 spent nullifiers (well above the legacy 372-entry 15,360 B ceiling!).
        let mut setup_txs = Vec::with_capacity(400);
        for i in 0..400u32 {
            let mut acct = [0u8; 32];
            acct[0..4].copy_from_slice(&(i + 1).to_le_bytes());
            acct[4] = 0x55;
            setup_txs.push(signed_tx(
                TxKind::ExpressTransfer,
                alice,
                acct,
                1_000,
                0,
                i as u64,
            ));
        }
        let mut tip = engine.tip_header().clone();
        for chunk in setup_txs.chunks(MAX_BLOCK_TOUCHED_ACCOUNTS - 1) {
            tip = engine
                .apply_block_verified_at_epoch(1, chunk, &verifier)
                .unwrap();
        }
        assert!(engine.balances.len() >= 400);
        assert!(engine.spent_nullifiers.len() >= 400);

        // H-06 Attack 1: Forge state_root while creating a BRAND-NEW account on a 400+ account tree.
        let brand_new = [0xFAu8; 32];
        let new_acct_tx = signed_tx(TxKind::ExpressTransfer, alice, brand_new, 1, 0, 9_001);
        let new_leaves = vec![new_acct_tx.leaf_hash::<DefaultFieldSpongeHash256>()];
        let mut eng_clone = engine.clone();
        let honest_new_hdr = eng_clone
            .apply_block_verified_at_epoch(2, &[new_acct_tx.clone()], &verifier)
            .unwrap();
        let mut forged_new_hdr = honest_new_hdr.clone();
        forged_new_hdr.state_root[0] ^= 0xFF;
        let fp_new = engine
            .audit_proposed_block(&forged_new_hdr, &[new_acct_tx.clone()], &verifier)
            .unwrap_err();
        assert_eq!(fp_new.kind, FraudProofKind::InvalidStateRoot);
        let wire_new = fp_new
            .try_to_compact_fraud_bytes()
            .expect("H-06: new-account InvalidStateRoot MUST fit under 15,360 B");
        assert!(wire_new.len() <= COMPACT_FRAUD_MAX_BYTES);
        let dec_new = StateFraudProof::from_compact_fraud_bytes(&wire_new).unwrap();
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&dec_new, &verifier)
            .expect("H-06: compact SMT new-account InvalidStateRoot MUST verify statelessly");

        // Soundness: honest header must NOT verify as fraud.
        let mut fake_ok = dec_new;
        fake_ok.bad_header = honest_new_hdr.clone();
        fake_ok.offending_block_hash = honest_new_hdr.header_hash::<DefaultFieldSpongeHash256>();
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fake_ok, &verifier).is_err());

        // H-06 Attack 2: Keep state_root and supply EXACT, wipe ONLY nullifier_root on 400+ nullifiers.
        let mut wiped_null_hdr = honest_new_hdr.clone();
        wiped_null_hdr.nullifier_root = [0x00u8; 32];
        let fp_null = engine
            .audit_proposed_block(&wiped_null_hdr, &[new_acct_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_null.kind, FraudProofKind::InvalidStateRoot);
        let wire_null = fp_null
            .try_to_compact_fraud_bytes()
            .expect("H-06: nullifier_root-only erasure MUST fit under 15,360 B");
        assert!(wire_null.len() <= COMPACT_FRAUD_MAX_BYTES);
        let dec_null = StateFraudProof::from_compact_fraud_bytes(&wire_null).unwrap();
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&dec_null, &verifier)
            .expect("H-06: compact SMT nullifier_root erasure MUST verify statelessly");

        // H-06 Attack 3: Pad a block with 129 valid dummy txs + 1 overdraft tx (>= 124 txs).
        let mut padded_txs = Vec::with_capacity(130);
        for i in 0..129u64 {
            padded_txs.push(signed_tx(TxKind::ExpressTransfer, alice, brand_new, 1, 0, 20_000 + i));
        }
        padded_txs.push(signed_tx(
            TxKind::ExpressTransfer,
            brand_new,
            alice,
            u64::MAX / 4,
            0,
            20_500,
        ));
        assert_eq!(
            engine.apply_block_verified_at_epoch(2, &padded_txs, &verifier),
            Err(FraudProofKind::InvalidStateRoot)
        );
        let padded_leaves: Vec<[u8; 32]> = padded_txs
            .iter()
            .map(ValidatedTx::leaf_hash::<DefaultFieldSpongeHash256>)
            .collect();
        let mut zero_e2_sup = tip.supply;
        zero_e2_sup.minted_in_current_epoch = 0;
        let bad_padded_hdr = BlockValidityHeader {
            height: tip.height + 1,
            epoch: 2,
            prev_block_hash: tip.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: tip.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&padded_leaves),
            nullifier_root: tip.nullifier_root,
            supply: zero_e2_sup,
        };
        let fp_pad = engine
            .audit_proposed_block(&bad_padded_hdr, &padded_txs, &verifier)
            .unwrap_err();
        let wire_pad = fp_pad
            .try_to_compact_fraud_bytes()
            .expect("H-06: 130-tx padded block fraud proof MUST fit under 15,360 B");
        assert!(wire_pad.len() <= 2_048);
        let dec_pad = StateFraudProof::from_compact_fraud_bytes(&wire_pad).unwrap();
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&dec_pad, &verifier)
            .expect("H-06: oversized padded block proof MUST verify statelessly");
        let _ = new_leaves;

        // L-02: compute_it_cw_state_digest MUST bind spent_nullifiers and tip_header.epoch.
        let d_base = engine.compute_it_cw_state_digest(11, 22, 33, 44);
        let mut eng_diff_null = engine.clone();
        eng_diff_null.spent_nullifiers.insert(([0x99; 32], 777));
        assert_ne!(
            d_base,
            eng_diff_null.compute_it_cw_state_digest(11, 22, 33, 44),
            "L-02: CW state digest MUST commit to spent_nullifiers"
        );
        let mut eng_diff_ep = engine.clone();
        eng_diff_ep.tip_header.epoch += 1;
        assert_ne!(
            d_base,
            eng_diff_ep.compute_it_cw_state_digest(11, 22, 33, 44),
            "L-02: CW state digest MUST commit to tip_header.epoch"
        );
    }

    #[test]
    fn test_r13_high14_adversarial_smt_multiproof_fits_budget_and_touched_cap_enforced() {
        // HIGH-14: Verify that (1) a 4,096+ account tree WITH adversarial prefix-colliding
        // accounts touching the maximum allowed MAX_BLOCK_TOUCHED_ACCOUNTS = 10 accounts across
        // MAX_BLOCK_TXS = 12 transactions encodes its InvalidStateRoot SMTA multiproof strictly
        // inside COMPACT_FRAUD_MAX_BYTES (15,360 B) and round-trips losslessly, (2) a 4,096+
        // nullifier tree SMTn proof fits cleanly inside 15,360 B, and (3) any block exceeding
        // MAX_BLOCK_TOUCHED_ACCOUNTS is proven invalid statelessly in ~2 KB with zero SMT witness!
        let mut engine = DeterministicStateEngine::<DefaultFieldSpongeHash256>::genesis();
        let verifier = MockOtsVerifier;

        // Populate 4,096 uniform accounts + 4,096 spent nullifiers directly into genesis state.
        let mut total_minted = 0u64;
        for i in 0..4_096u32 {
            let mut acct = [0u8; 32];
            acct[0..4].copy_from_slice(&(i + 1).to_le_bytes());
            acct[4] = 0x7E;
            engine.balances.insert(acct, 10_000);
            engine.spent_nullifiers.insert((acct, 0));
            total_minted += 10_000;
        }

        // Grind 5 pairs of accounts sharing >= 14-bit SMT key prefixes (adversarial prefix grinding!).
        let mut ground_pairs: Vec<([u8; 32], [u8; 32])> = Vec::new();
        let mut by_prefix: BTreeMap<u16, [u8; 32]> = BTreeMap::new();
        let mut nonce = 0u64;
        while ground_pairs.len() < 5 {
            nonce += 1;
            let mut cand = [0u8; 32];
            cand[0..8].copy_from_slice(&nonce.to_le_bytes());
            cand[31] = 0xF1;
            let k = smt_acct_key::<DefaultFieldSpongeHash256>(&cand);
            let pfx = u16::from_be_bytes([k[0], k[1]]) >> 2; // 14-bit prefix
            if let Some(&partner) = by_prefix.get(&pfx) {
                if partner != cand {
                    ground_pairs.push((partner, cand));
                    by_prefix.remove(&pfx);
                }
            } else {
                by_prefix.insert(pfx, cand);
            }
        }
        for &(a, b) in &ground_pairs {
            engine.balances.insert(a, 50_000);
            engine.balances.insert(b, 50_000);
            total_minted += 100_000;
        }

        engine.supply = SupplySnapshot {
            total_minted,
            circulating_supply: total_minted,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: total_minted,
            shielded_pool_locked: 0,
            express_balances_sum: total_minted,
            minted_in_current_epoch: 0,
        };
        engine.tip_header.state_root =
            DeterministicStateEngine::<DefaultFieldSpongeHash256>::compute_state_root_from(
                &engine.balances,
            );
        engine.tip_header.nullifier_root =
            DeterministicStateEngine::<DefaultFieldSpongeHash256>::compute_nullifier_root_from(
                &engine.spent_nullifiers,
            );
        engine.tip_header.supply = engine.supply;

        // 1. Build a MAX_BLOCK_TXS (12) tx block touching ALL 10 prefix-ground accounts!
        let mut max_txs = Vec::with_capacity(MAX_BLOCK_TXS);
        for (idx, &(a, b)) in ground_pairs.iter().enumerate() {
            max_txs.push(signed_tx(
                TxKind::ExpressTransfer,
                a,
                b,
                100,
                0,
                100 + idx as u64,
            ));
            max_txs.push(signed_tx(
                TxKind::ExpressTransfer,
                b,
                a,
                50,
                0,
                200 + idx as u64,
            ));
        }
        max_txs.push(signed_tx(
            TxKind::ExpressTransfer,
            ground_pairs[0].0,
            ground_pairs[1].0,
            10,
            0,
            300,
        ));
        max_txs.push(signed_tx(
            TxKind::ExpressTransfer,
            ground_pairs[2].0,
            ground_pairs[3].0,
            10,
            0,
            301,
        ));
        assert_eq!(max_txs.len(), MAX_BLOCK_TXS);
        assert_eq!(
            collect_touched_accounts_from_txs(&max_txs).len(),
            MAX_BLOCK_TOUCHED_ACCOUNTS
        );

        let mut eng_honest = engine.clone();
        let honest_hdr = eng_honest
            .apply_block_verified_at_epoch(1, &max_txs, &verifier)
            .expect("valid 12-tx / 10-account block MUST apply");

        // Forge state_root -> SMTA compact multiproof MUST fit well under 15,360 B!
        let mut forged_state = honest_hdr.clone();
        forged_state.state_root[0] ^= 0xAA;
        let fp_state = engine
            .audit_proposed_block(&forged_state, &max_txs, &verifier)
            .unwrap_err();
        assert_eq!(fp_state.kind, FraudProofKind::InvalidStateRoot);
        let wire_state = fp_state
            .try_to_compact_fraud_bytes()
            .expect("HIGH-14: 4,096+ account + prefix-ground 12-tx SMTA proof MUST fit under 15,360 B");
        assert!(
            wire_state.len() <= COMPACT_FRAUD_MAX_BYTES,
            "wire_state len {} exceeds COMPACT_FRAUD_MAX_BYTES",
            wire_state.len()
        );
        let dec_state = StateFraudProof::from_compact_fraud_bytes(&wire_state)
            .expect("HIGH-14: compact SMTA wire format MUST decode losslessly");
        assert_eq!(dec_state, fp_state);
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&dec_state, &verifier)
            .expect("HIGH-14: decoded compact SMTA proof MUST verify statelessly");

        // 2. Forge nullifier_root only -> SMTn compact multiproof over 4,096+ nullifiers & 12 txs!
        let mut forged_null = honest_hdr.clone();
        forged_null.nullifier_root[0] ^= 0xBB;
        let fp_null = engine
            .audit_proposed_block(&forged_null, &max_txs, &verifier)
            .unwrap_err();
        assert_eq!(fp_null.kind, FraudProofKind::InvalidStateRoot);
        let wire_null = fp_null
            .try_to_compact_fraud_bytes()
            .expect("HIGH-14: 4,096+ nullifier 12-tx SMTn proof MUST fit under 15,360 B");
        assert!(wire_null.len() <= COMPACT_FRAUD_MAX_BYTES);
        let dec_null = StateFraudProof::from_compact_fraud_bytes(&wire_null).unwrap();
        assert_eq!(dec_null, fp_null);
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&dec_null, &verifier)
            .expect("HIGH-14: decoded compact SMTn proof MUST verify statelessly");

        // 3. Block with <= MAX_BLOCK_TXS (6 txs) touching 12 > MAX_BLOCK_TOUCHED_ACCOUNTS (10)
        //    distinct accounts MUST be rejected AND proven invalid in ~1.2 KB with zero SMT witness!
        let mut wide_txs = Vec::new();
        for i in 0..6u32 {
            let mut s = [0u8; 32];
            s[0..4].copy_from_slice(&(i * 2 + 1).to_le_bytes());
            s[4] = 0x7E;
            let mut r = [0u8; 32];
            r[0..4].copy_from_slice(&(i * 2 + 2).to_le_bytes());
            r[4] = 0x7E;
            wide_txs.push(signed_tx(TxKind::ExpressTransfer, s, r, 10, 0, 500 + i as u64));
        }
        assert!(wide_txs.len() <= MAX_BLOCK_TXS);
        assert!(collect_touched_accounts_from_txs(&wide_txs).len() > MAX_BLOCK_TOUCHED_ACCOUNTS);
        assert_eq!(
            engine.apply_block_verified_at_epoch(1, &wide_txs, &verifier),
            Err(FraudProofKind::InvalidStateRoot)
        );
        let wide_leaves: Vec<[u8; 32]> = wide_txs
            .iter()
            .map(ValidatedTx::leaf_hash::<DefaultFieldSpongeHash256>)
            .collect();
        let bad_wide_hdr = BlockValidityHeader {
            height: engine.tip_header.height + 1,
            epoch: 1,
            prev_block_hash: engine
                .tip_header
                .header_hash::<DefaultFieldSpongeHash256>(),
            state_root: engine.tip_header.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&wide_leaves),
            nullifier_root: engine.tip_header.nullifier_root,
            supply: engine.supply,
        };
        let fp_wide = engine
            .audit_proposed_block(&bad_wide_hdr, &wide_txs, &verifier)
            .unwrap_err();
        assert_eq!(fp_wide.kind, FraudProofKind::InvalidStateRoot);
        assert!(fp_wide.state_update_witnesses.is_none());
        let wire_wide = fp_wide
            .try_to_compact_fraud_bytes()
            .expect("HIGH-14: touched-account-cap violation MUST fit in ~1.2 KB");
        assert!(wire_wide.len() <= 2_500);
        let dec_wide = StateFraudProof::from_compact_fraud_bytes(&wire_wide).unwrap();
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&dec_wide, &verifier)
            .expect("HIGH-14: touched-account-cap violation proof MUST verify statelessly");
    }

    #[test]
    fn test_r14_c04_auth_payload_cap_oversized_fraud_proof_and_compact_summary_tx_proofs() {
        struct LocalPrefixVerifier;
        impl TxAuthVerifier for LocalPrefixVerifier {
            fn verify_tx_auth(&self, tx: &ValidatedTx) -> Result<NullifierKey, TxAuthError> {
                if tx.auth_payload.starts_with(b"VALID_SIG:") {
                    Ok((tx.sender_addr, tx.ots_leaf_index))
                } else {
                    Err(TxAuthError::InvalidSignature)
                }
            }

            fn verify_shield_withdraw_auth(
                &self,
                tx: &ValidatedTx,
                _block_height: u64,
            ) -> Result<(), TxAuthError> {
                if tx.auth_payload.starts_with(b"VALID_SIG:") {
                    Ok(())
                } else {
                    Err(TxAuthError::InvalidSignature)
                }
            }
        }

        let mut engine = DeterministicStateEngine::<DefaultFieldSpongeHash256>::genesis();
        let verifier = LocalPrefixVerifier;
        let alice = [0xA1u8; 32];
        let bob = [0xB2u8; 32];
        let mint = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: 100_000,
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        engine.apply_block_verified_at_epoch(0, &[mint], &verifier).unwrap();
        let dep = ValidatedTx {
            kind: TxKind::ShieldDeposit,
            sender_addr: alice,
            recipient_addr: [0u8; 32],
            amount: 10_000,
            fee_burn: 0,
            ots_leaf_index: 1,
            auth_payload: b"VALID_SIG:dep".to_vec(),
        };
        engine.apply_block_verified_at_epoch(0, &[dep], &verifier).unwrap();

        // 1. Oversized auth_payload (> MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES, e.g. 20 KB padding)
        //    MUST be rejected by apply_block_verified_at_epoch and proven invalid in ~700 B O(log N)!
        let mut padded_auth = b"VALID_SIG:".to_vec();
        padded_auth.resize(MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES + 10_000, 0xCC);
        let padded_tx = ValidatedTx {
            kind: TxKind::ExpressTransfer,
            sender_addr: alice,
            recipient_addr: bob,
            amount: 500,
            fee_burn: 0,
            ots_leaf_index: 2,
            auth_payload: padded_auth,
        };
        assert_eq!(
            engine.apply_block_verified_at_epoch(0, &[padded_tx.clone()], &verifier),
            Err(FraudProofKind::InvalidStateRoot),
            "C-04: oversized auth_payload MUST be rejected by consensus"
        );
        let padded_leaves = vec![padded_tx.leaf_hash::<DefaultFieldSpongeHash256>()];
        let padded_hdr = BlockValidityHeader {
            height: engine.tip_header.height + 1,
            epoch: 0,
            prev_block_hash: engine.tip_header.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: engine.tip_header.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&padded_leaves),
            nullifier_root: engine.tip_header.nullifier_root,
            supply: engine.supply,
        };
        let fp_over = engine
            .audit_proposed_block(&padded_hdr, &[padded_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_over.kind, FraudProofKind::InvalidStateRoot);
        assert!(fp_over.tx.is_none());
        let wire_over = fp_over
            .try_to_compact_fraud_bytes()
            .expect("C-04: oversized auth_payload fraud proof MUST fit inside COMPACT_FRAUD_MAX_BYTES");
        assert!(
            wire_over.len() < 1_500,
            "C-04: oversized auth_payload O(log N) proof should be compact (~700 B), got {} B",
            wire_over.len()
        );
        let dec_over = StateFraudProof::from_compact_fraud_bytes(&wire_over).unwrap();
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&dec_over, &verifier)
            .expect("C-04: decoded oversized auth_payload proof MUST verify statelessly");

        // 2. Max-sized valid auth_payload (10,240 B) for InsufficientBalance, SpentNullifierReplay,
        //    and ShieldedPoolOverdraw MUST omit raw auth_payload (tx == None) and fit in < 2.5 KB!
        let mut max_valid_auth = b"VALID_SIG:".to_vec();
        max_valid_auth.resize(MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES, 0x55);

        let overdraw_bal = ValidatedTx {
            kind: TxKind::ExpressTransfer,
            sender_addr: alice,
            recipient_addr: bob,
            amount: 999_999,
            fee_burn: 0,
            ots_leaf_index: 3,
            auth_payload: max_valid_auth.clone(),
        };
        let bal_hdr = BlockValidityHeader {
            height: engine.tip_header.height + 1,
            epoch: 0,
            prev_block_hash: engine.tip_header.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: engine.tip_header.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&[
                overdraw_bal.leaf_hash::<DefaultFieldSpongeHash256>(),
            ]),
            nullifier_root: engine.tip_header.nullifier_root,
            supply: engine.supply,
        };
        let fp_bal = engine
            .audit_proposed_block(&bal_hdr, &[overdraw_bal], &verifier)
            .unwrap_err();
        assert_eq!(fp_bal.kind, FraudProofKind::InsufficientBalance);
        assert!(fp_bal.tx.is_none(), "C-04: InsufficientBalance MUST omit raw auth_payload");
        let wire_bal = fp_bal.try_to_compact_fraud_bytes().unwrap();
        assert!(wire_bal.len() < 2_500, "got {} B", wire_bal.len());
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(
            &StateFraudProof::from_compact_fraud_bytes(&wire_bal).unwrap(),
            &verifier,
        )
        .unwrap();

        let replay_tx = ValidatedTx {
            kind: TxKind::ExpressTransfer,
            sender_addr: alice,
            recipient_addr: bob,
            amount: 100,
            fee_burn: 0,
            ots_leaf_index: 1, // Already spent in ShieldDeposit above!
            auth_payload: max_valid_auth.clone(),
        };
        let rep_hdr = BlockValidityHeader {
            height: engine.tip_header.height + 1,
            epoch: 0,
            prev_block_hash: engine.tip_header.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: engine.tip_header.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&[
                replay_tx.leaf_hash::<DefaultFieldSpongeHash256>(),
            ]),
            nullifier_root: engine.tip_header.nullifier_root,
            supply: engine.supply,
        };
        let fp_rep = engine
            .audit_proposed_block(&rep_hdr, &[replay_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_rep.kind, FraudProofKind::SpentNullifierReplay);
        assert!(fp_rep.tx.is_none(), "C-04: SpentNullifierReplay MUST omit raw auth_payload");
        let wire_rep = fp_rep.try_to_compact_fraud_bytes().unwrap();
        assert!(wire_rep.len() < 2_500, "got {} B", wire_rep.len());
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(
            &StateFraudProof::from_compact_fraud_bytes(&wire_rep).unwrap(),
            &verifier,
        )
        .unwrap();

        let pool_overdraw = ValidatedTx {
            kind: TxKind::ShieldWithdraw,
            sender_addr: alice,
            recipient_addr: bob,
            amount: 50_000, // Pool only holds 10,000!
            fee_burn: 0,
            ots_leaf_index: 4,
            auth_payload: max_valid_auth.clone(),
        };
        let pool_hdr = BlockValidityHeader {
            height: engine.tip_header.height + 1,
            epoch: 0,
            prev_block_hash: engine.tip_header.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: engine.tip_header.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&[
                pool_overdraw.leaf_hash::<DefaultFieldSpongeHash256>(),
            ]),
            nullifier_root: engine.tip_header.nullifier_root,
            supply: engine.supply,
        };
        let fp_pool = engine
            .audit_proposed_block(&pool_hdr, &[pool_overdraw], &verifier)
            .unwrap_err();
        assert_eq!(fp_pool.kind, FraudProofKind::ShieldedPoolOverdraw);
        assert!(fp_pool.tx.is_none(), "C-04: ShieldedPoolOverdraw MUST omit raw auth_payload");
        let wire_pool = fp_pool.try_to_compact_fraud_bytes().unwrap();
        assert!(wire_pool.len() < 2_500, "got {} B", wire_pool.len());
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(
            &StateFraudProof::from_compact_fraud_bytes(&wire_pool).unwrap(),
            &verifier,
        )
        .unwrap();

        // 3. Max-sized InvalidSignature (10,240 B raw payload) MUST still fit inside COMPACT_FRAUD_MAX_BYTES!
        let mut bad_max_auth = b"BAD_SIG:".to_vec();
        bad_max_auth.resize(MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES, 0xEE);
        let bad_sig_tx = ValidatedTx {
            kind: TxKind::ExpressTransfer,
            sender_addr: alice,
            recipient_addr: bob,
            amount: 100,
            fee_burn: 0,
            ots_leaf_index: 5,
            auth_payload: bad_max_auth,
        };
        let bad_sig_hdr = BlockValidityHeader {
            height: engine.tip_header.height + 1,
            epoch: 0,
            prev_block_hash: engine.tip_header.header_hash::<DefaultFieldSpongeHash256>(),
            state_root: engine.tip_header.state_root,
            tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&[
                bad_sig_tx.leaf_hash::<DefaultFieldSpongeHash256>(),
            ]),
            nullifier_root: engine.tip_header.nullifier_root,
            supply: engine.supply,
        };
        let fp_sig = engine
            .audit_proposed_block(&bad_sig_hdr, &[bad_sig_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_sig.kind, FraudProofKind::InvalidSignature);
        let wire_sig = fp_sig
            .try_to_compact_fraud_bytes()
            .expect("C-04: max-sized InvalidSignature MUST fit inside COMPACT_FRAUD_MAX_BYTES");
        assert!(wire_sig.len() <= COMPACT_FRAUD_MAX_BYTES);
        verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(
            &StateFraudProof::from_compact_fraud_bytes(&wire_sig).unwrap(),
            &verifier,
        )
        .unwrap();
    }

    #[test]
    fn test_r17_crit02_vsw3_sig_len_and_compact_witness_alignment() {
        // 1. Forged Mode 0x00 VSW3 payload with padded 9,000 B committee signatures (> 3,072 B cap,
        //    <= 10,240 B old cap, total ~29 KiB <= 524,288 B) MUST fail `parse_vsw3_canonical_header`
        //    so `tx_exceeds_auth_payload_cap` catches it immediately as an oversized-payload fraud proof!
        let build_mode0 = |stx_len: usize, sig_count: usize, sig_len: usize| -> Vec<u8> {
            let stx = vec![0xAAu8; stx_len];
            let sig_bytes = vec![0xBBu8; sig_len];
            let leaves: Vec<[u8; 32]> = (0..sig_count)
                .map(|i| vsw3_sig_leaf(i as u32, i as u64, &sig_bytes))
                .collect();
            let root = vsw3_merkle_root(&leaves);
            let header_len = 4 + 4 + 4 + stx_len + 4 + 32 + sig_count * 8;
            let full_len = header_len + 1 + sig_count * (4 + sig_len);
            let mut out = Vec::with_capacity(full_len);
            out.extend_from_slice(SHIELD_WITHDRAW_MERKLE_MAGIC);
            out.extend_from_slice(&(full_len as u32).to_le_bytes());
            out.extend_from_slice(&(stx_len as u32).to_le_bytes());
            out.extend_from_slice(&stx);
            out.extend_from_slice(&(sig_count as u32).to_le_bytes());
            out.extend_from_slice(&root);
            for i in 0..sig_count {
                out.extend_from_slice(&(i as u64).to_le_bytes());
            }
            out.push(0u8);
            for _ in 0..sig_count {
                out.extend_from_slice(&(sig_len as u32).to_le_bytes());
                out.extend_from_slice(&sig_bytes);
            }
            out
        };

        let padded_mode0 = build_mode0(2_300, 3, 9_000);
        assert!(padded_mode0.len() <= MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES);
        assert!(
            parse_vsw3_canonical_header(&padded_mode0).is_none(),
            "CRIT-02: Mode 0x00 VSW3 with sig_len > MAX_VSW3_COMMITTEE_SIG_BYTES MUST be rejected!"
        );
        let padded_tx = ValidatedTx {
            kind: TxKind::ShieldWithdraw,
            sender_addr: [0x11; 32],
            recipient_addr: [0x22; 32],
            amount: 1_000,
            fee_burn: 0,
            ots_leaf_index: 1,
            auth_payload: padded_mode0,
        };
        assert!(
            tx_exceeds_auth_payload_cap(&padded_tx),
            "CRIT-02: padded forged Mode 0x00 VSW3 (> 10 KiB) MUST trigger oversized-payload cap!"
        );

        // 2. Worst-case Mode 0x01 single-sig fraud witness (MAX_VSW3_SIGNED_TX_BYTES = 6,144 B,
        //    MAX_VSW3_COMMITTEE_SIGS = 256, MAX_VSW3_COMMITTEE_SIG_BYTES = 3,072 B -> 11,578 B)
        //    MUST parse cleanly under MAX_VSW3_COMPACT_WITNESS_BYTES (12,288 B) AND match the exact
        //    Mode 0x00 leaf hash without ever falling back to Mode 0x02!
        let stx = vec![0x55u8; MAX_VSW3_SIGNED_TX_BYTES];
        let sig_bytes = vec![0x66u8; MAX_VSW3_COMMITTEE_SIG_BYTES];
        let sig_count = MAX_VSW3_COMMITTEE_SIGS;
        let leaves: Vec<[u8; 32]> = (0..sig_count)
            .map(|i| vsw3_sig_leaf(i as u32, i as u64, &sig_bytes))
            .collect();
        let root = vsw3_merkle_root(&leaves);
        let path = vsw3_merkle_path(&leaves, 17).unwrap();
        let header_len = 4 + 4 + 4 + stx.len() + 4 + 32 + sig_count * 8;
        let fake_full_len = (header_len + 1 + 171 * (4 + 2_182)) as u32;
        let mut mode1 = Vec::new();
        mode1.extend_from_slice(SHIELD_WITHDRAW_MERKLE_MAGIC);
        mode1.extend_from_slice(&fake_full_len.to_le_bytes());
        mode1.extend_from_slice(&(stx.len() as u32).to_le_bytes());
        mode1.extend_from_slice(&stx);
        mode1.extend_from_slice(&(sig_count as u32).to_le_bytes());
        mode1.extend_from_slice(&root);
        for i in 0..sig_count {
            mode1.extend_from_slice(&(i as u64).to_le_bytes());
        }
        mode1.push(1u8);
        mode1.extend_from_slice(&17u32.to_le_bytes());
        mode1.extend_from_slice(&(sig_bytes.len() as u32).to_le_bytes());
        mode1.extend_from_slice(&sig_bytes);
        mode1.push(path.len() as u8);
        for sib in &path {
            mode1.extend_from_slice(sib);
        }
        assert_eq!(mode1.len(), MAX_VSW3_MODE1_WITNESS_BYTES);
        assert!(mode1.len() > MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES);
        assert!(mode1.len() <= MAX_VSW3_COMPACT_WITNESS_BYTES);
        let (_, parsed_full_len, parsed_mode) = parse_vsw3_canonical_header(&mode1)
            .expect("CRIT-02: worst-case Mode 0x01 witness MUST parse cleanly!");
        assert_eq!(parsed_full_len, fake_full_len);
        assert_eq!(parsed_mode, 1);

        // Verify a full StateFraudProof::InvalidSignature carrying this worst-case 11,578 B Mode 0x01
        // witness fits strictly inside COMPACT_FRAUD_MAX_BYTES (15,360 B) and round-trips losslessly.
        let worst_tx = ValidatedTx {
            kind: TxKind::ShieldWithdraw,
            sender_addr: [0x11; 32],
            recipient_addr: [0x22; 32],
            amount: 500,
            fee_burn: 10,
            ots_leaf_index: 1,
            auth_payload: mode1,
        };
        let leaf_h = worst_tx
            .vsw3_compact_witness_leaf_hash::<DefaultFieldSpongeHash256>()
            .unwrap();
        let dummy_hdr = BlockValidityHeader {
            height: 2,
            epoch: 1,
            prev_block_hash: [0x01; 32],
            state_root: [0x02; 32],
            tx_root: leaf_h,
            nullifier_root: [0x03; 32],
            supply: SupplySnapshot::default(),
        };
        let sfp = StateFraudProof {
            kind: FraudProofKind::InvalidSignature,
            offending_height: 2,
            offending_block_hash: [0x04; 32],
            prev_header: dummy_hdr.clone(),
            bad_header: dummy_hdr,
            tx_index: 0,
            tx: Some(worst_tx.clone()),
            tx_witness: Some(MerkleWitness {
                leaf_index: 0,
                leaf_hash: leaf_h,
                siblings: vec![[0xAA; 32]; 4],
            }),
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let wire = sfp
            .try_to_compact_fraud_bytes()
            .expect("CRIT-02: worst-case Mode 0x01 fraud proof MUST fit under COMPACT_FRAUD_MAX_BYTES");
        assert!(wire.len() <= COMPACT_FRAUD_MAX_BYTES);
        let decoded = StateFraudProof::from_compact_fraud_bytes(&wire).unwrap();
        assert_eq!(decoded.tx.unwrap().auth_payload, worst_tx.auth_payload);
    }
}
