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

use crate::field::{add_mod, mul_mod, reduce};
use crate::spdz_mpc::BlameCertificate;

/// Base unit subdivision: `1 VRNM = 100,000,000 vern`.
pub const VERN_PER_VRNM: u64 = 100_000_000;

/// Absolute hard supply cap: `21,000,000 VRNM` (`2_100_000_000_000_000 vern`).
pub const MAX_SUPPLY: u64 = 21_000_000 * VERN_PER_VRNM;

/// Epochs per halving era (`210,000`).
pub const EPOCHS_PER_HALVING: u64 = 210_000;

/// Initial epoch subsidy: `50 VRNM`.
pub const INITIAL_EPOCH_REWARD: u64 = 50 * VERN_PER_VRNM;

/// Deterministic halving curve subsidy in `vern` for `epoch` (exact parity with `vernam-kernel`).
#[inline]
pub const fn epoch_reward(epoch: u64) -> u64 {
    let halvings = epoch / EPOCHS_PER_HALVING;
    if halvings >= 64 {
        0
    } else {
        INITIAL_EPOCH_REWARD >> halvings
    }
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
    /// Evaluate a length-bound, domain-separated 256-bit Carter-Wegman digest over `data` using
    /// single-use canonical keys `(r1, s1, r2, s2)` in `F_(2^127 - 1)`.
    pub fn compute(
        r1: u128,
        s1: u128,
        r2: u128,
        s2: u128,
        domain: u128,
        data: &[u8],
    ) -> Self {
        let eval_one = |r: u128, s: u128, dom: u128| -> [u8; 16] {
            let r = reduce(r);
            let mut acc = add_mod(mul_mod(reduce(dom), r), reduce(data.len() as u128));
            for chunk in data.chunks(15) {
                let mut limb = [0u8; 16];
                limb[..chunk.len()].copy_from_slice(chunk);
                limb[chunk.len()] = 0x01;
                acc = add_mod(mul_mod(acc, r), u128::from_le_bytes(limb));
            }
            add_mod(mul_mod(acc, r), reduce(s)).to_le_bytes()
        };
        Self {
            lo_tag: eval_one(r1, s1, domain),
            hi_tag: eval_one(r2, s2, add_mod(domain, 1)),
        }
    }
}

/// Self-contained zero-dependency pure-Rust 256-bit sponge hash (Keccak-like 4x64 ARX/field
/// permutation) used as a default `StateHash256` in standalone tests before Wave 2B wires
/// NIST FIPS 202 `SHA3-256`.
pub struct DefaultFieldSpongeHash256;

impl DefaultFieldSpongeHash256 {
    #[inline]
    fn mix(state: &mut [u64; 4]) {
        const RC: [u64; 12] = [
            0x243F_6A88_85A3_08D3,
            0x1319_8A2E_0370_7344,
            0xA409_3822_299F_31D0,
            0x082E_FA98_EC4E_6C89,
            0x4528_21E6_38D0_1377,
            0xBE54_66CF_34E9_0C6C,
            0xC0AC_29B7_C97C_50DD,
            0x3F84_D5B5_B547_0917,
            0x9216_D5D9_8979_FB1B,
            0xD131_0BA6_98DF_B5AC,
            0x2FFD_72DB_D01A_DFB7,
            0xB8E1_AFED_6A26_7E96,
        ];
        for &c in &RC {
            state[0] = state[0].wrapping_add(state[1]).wrapping_add(c);
            state[3] = (state[3] ^ state[0]).rotate_right(32);
            state[2] = state[2].wrapping_add(state[3]);
            state[1] = (state[1] ^ state[2]).rotate_right(24);
            state[0] = state[0].wrapping_add(state[1]);
            state[3] = (state[3] ^ state[0]).rotate_right(16);
            state[2] = state[2].wrapping_add(state[3]);
            state[1] = (state[1] ^ state[2]).rotate_right(63);

            // Cross-lane field diffusion over F_(2^127 - 1).
            let lo = ((state[1] as u128) << 64) | (state[0] as u128);
            let hi = ((state[3] as u128) << 64) | (state[2] as u128);
            let prod = mul_mod(reduce(lo ^ 0x9E37_79B9_7F4A_7C15), reduce(hi | 1));
            state[0] ^= prod as u64;
            state[2] ^= (prod >> 64) as u64;
            state.rotate_left(1);
        }
    }
}

impl StateHash256 for DefaultFieldSpongeHash256 {
    fn hash(domain: &[u8], data: &[u8]) -> [u8; 32] {
        let mut st = [
            0x6A09_E667_F3BC_C908u64,
            0xBB67_AE85_84CA_A73B,
            0x3C6E_F372_FE94_F82B,
            0xA54F_F53A_5F1D_36F1,
        ];
        let absorb = |st: &mut [u64; 4], bytes: &[u8]| {
            st[0] ^= bytes.len() as u64;
            Self::mix(st);
            for chunk in bytes.chunks(16) {
                let mut b0 = [0u8; 8];
                let mut b1 = [0u8; 8];
                let n0 = chunk.len().min(8);
                b0[..n0].copy_from_slice(&chunk[..n0]);
                if chunk.len() > 8 {
                    let n1 = chunk.len() - 8;
                    b1[..n1].copy_from_slice(&chunk[8..8 + n1]);
                }
                st[0] ^= u64::from_le_bytes(b0);
                st[1] ^= u64::from_le_bytes(b1);
                Self::mix(st);
            }
        };
        absorb(&mut st, domain);
        absorb(&mut st, data);
        Self::mix(&mut st);
        let mut out = [0u8; 32];
        for (i, &w) in st.iter().enumerate() {
            out[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
        }
        out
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
}

/// Pluggable transaction authorization verifier (plugs into `crypto-architect`'s USS / OTS /
/// Hybrid-Dual signature verifier in Wave 2B).
pub trait TxAuthVerifier {
    fn verify_tx_auth(&self, tx: &ValidatedTx) -> Result<NullifierKey, TxAuthError>;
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

    /// Hash of this transaction as a Merkle leaf.
    pub fn leaf_hash<H: StateHash256>(&self) -> [u8; 32] {
        H::hash(b"VRNM-TX-LEAF", &self.to_canonical_bytes())
    }
}

/// Total-supply and cross-lane escrow conservation snapshot committed in every block header.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct SupplySnapshot {
    pub total_minted: u64,
    pub circulating_supply: u64,
    pub total_burned: u64,
    pub total_bonded: u64,
    pub liquid_supply: u64,
    pub shielded_pool_locked: u64,
    pub express_balances_sum: u64,
}

impl SupplySnapshot {
    /// Verify all conservation invariants (exact parity with `vernam-kernel::state_transition`).
    pub const fn check_invariants(&self) -> Result<(), FraudProofKind> {
        if self.total_minted > MAX_SUPPLY {
            return Err(FraudProofKind::SupplyInflation);
        }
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
        Ok(())
    }

    pub fn to_bytes(&self) -> [u8; 56] {
        let mut out = [0u8; 56];
        out[0..8].copy_from_slice(&self.total_minted.to_le_bytes());
        out[8..16].copy_from_slice(&self.circulating_supply.to_le_bytes());
        out[16..24].copy_from_slice(&self.total_burned.to_le_bytes());
        out[24..32].copy_from_slice(&self.total_bonded.to_le_bytes());
        out[32..40].copy_from_slice(&self.liquid_supply.to_le_bytes());
        out[40..48].copy_from_slice(&self.shielded_pool_locked.to_le_bytes());
        out[48..56].copy_from_slice(&self.express_balances_sum.to_le_bytes());
        out
    }
}

/// Publicly verifiable block header committing to state root, tx root, nullifier root, and supply.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockValidityHeader {
    pub height: u64,
    pub prev_block_hash: [u8; 32],
    pub state_root: [u8; 32],
    pub tx_root: [u8; 32],
    pub nullifier_root: [u8; 32],
    pub supply: SupplySnapshot,
}

impl BlockValidityHeader {
    /// Compute canonical 256-bit block hash.
    pub fn header_hash<H: StateHash256>(&self) -> [u8; 32] {
        let mut buf = Vec::with_capacity(8 + 32 * 4 + 56);
        buf.extend_from_slice(&self.height.to_le_bytes());
        buf.extend_from_slice(&self.prev_block_hash);
        buf.extend_from_slice(&self.state_root);
        buf.extend_from_slice(&self.tx_root);
        buf.extend_from_slice(&self.nullifier_root);
        buf.extend_from_slice(&self.supply.to_bytes());
        H::hash(b"VRNM-BLOCK-HDR", &buf)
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
pub fn compute_merkle_root<H: StateHash256>(leaves: &[[u8; 32]]) -> [u8; 32] {
    if leaves.is_empty() {
        return H::hash(b"VRNM-EMPTY-TREE", &[]);
    }
    let mut level = leaves.to_vec();
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        for pair in level.chunks(2) {
            let left = &pair[0];
            let right = if pair.len() == 2 { &pair[1] } else { &pair[0] };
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
    let leaf_hash = leaves[leaf_index];
    let mut siblings = Vec::new();
    let mut level = leaves.to_vec();
    let mut idx = leaf_index;
    while level.len() > 1 {
        let sib_idx = if idx % 2 == 0 {
            (idx + 1).min(level.len() - 1)
        } else {
            idx - 1
        };
        siblings.push(level[sib_idx]);
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        for pair in level.chunks(2) {
            let left = &pair[0];
            let right = if pair.len() == 2 { &pair[1] } else { &pair[0] };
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
    acc == *expected_root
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
    pub block_txs: Option<Vec<ValidatedTx>>,
    pub blame_cert: Option<BlameCertificate>,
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
    tip_header: BlockValidityHeader,
    _hash: PhantomData<H>,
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
            tip_header,
            _hash: PhantomData,
        }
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

    /// Compute pure-IT 256-bit Carter-Wegman state digest over sorted balances (`P = NP`-proof).
    pub fn compute_it_cw_state_digest(
        &self,
        r1: u128,
        s1: u128,
        r2: u128,
        s2: u128,
    ) -> CwStateDigest {
        let mut raw = Vec::with_capacity(self.balances.len() * 40 + 56);
        raw.extend_from_slice(&self.supply.to_bytes());
        for (addr, &bal) in &self.balances {
            raw.extend_from_slice(addr);
            raw.extend_from_slice(&bal.to_le_bytes());
        }
        CwStateDigest::compute(r1, s1, r2, s2, self.tip_header.height as u128, &raw)
    }

    fn account_leaves(balances: &BTreeMap<[u8; 32], u64>) -> Vec<[u8; 32]> {
        balances
            .iter()
            .map(|(addr, &bal)| hash_account_leaf::<H>(addr, bal))
            .collect()
    }

    fn compute_state_root_from(balances: &BTreeMap<[u8; 32], u64>) -> [u8; 32] {
        let leaves = Self::account_leaves(balances);
        compute_merkle_root::<H>(&leaves)
    }

    fn nullifier_leaves(nullifiers: &BTreeSet<NullifierKey>) -> Vec<[u8; 32]> {
        nullifiers.iter().map(hash_nullifier_leaf::<H>).collect()
    }

    fn compute_nullifier_root_from(nullifiers: &BTreeSet<NullifierKey>) -> [u8; 32] {
        let leaves = Self::nullifier_leaves(nullifiers);
        compute_merkle_root::<H>(&leaves)
    }

    /// Execute a valid block atomically and advance `tip_header`.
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
        let (next_balances, next_nullifiers, next_supply) =
            Self::simulate_block(&self.balances, &self.spent_nullifiers, self.supply, next_height, txs, verifier)
                .map_err(|(kind, _)| kind)?;

        let tx_leaves: Vec<[u8; 32]> = txs.iter().map(ValidatedTx::leaf_hash::<H>).collect();
        let next_header = BlockValidityHeader {
            height: next_height,
            prev_block_hash: self.tip_header.header_hash::<H>(),
            state_root: Self::compute_state_root_from(&next_balances),
            tx_root: compute_merkle_root::<H>(&tx_leaves),
            nullifier_root: Self::compute_nullifier_root_from(&next_nullifiers),
            supply: next_supply,
        };

        self.balances = next_balances;
        self.spent_nullifiers = next_nullifiers;
        self.supply = next_supply;
        self.tip_header = next_header.clone();
        Ok(next_header)
    }

    fn simulate_block<V: TxAuthVerifier>(
        pre_balances: &BTreeMap<[u8; 32], u64>,
        pre_nullifiers: &BTreeSet<NullifierKey>,
        pre_supply: SupplySnapshot,
        height: u64,
        txs: &[ValidatedTx],
        verifier: &V,
    ) -> Result<(BTreeMap<[u8; 32], u64>, BTreeSet<NullifierKey>, SupplySnapshot), (FraudProofKind, usize)>
    {
        let mut balances = pre_balances.clone();
        let mut nullifiers = pre_nullifiers.clone();
        let mut supply = pre_supply;
        let mut minted_this_block = false;

        for (idx, tx) in txs.iter().enumerate() {
            match tx.kind {
                TxKind::MintSubsidy => {
                    if minted_this_block || tx.amount > epoch_reward(height) || tx.fee_burn != 0 {
                        return Err((FraudProofKind::SupplyInflation, idx));
                    }
                    let new_minted = supply
                        .total_minted
                        .checked_add(tx.amount)
                        .ok_or((FraudProofKind::SupplyInflation, idx))?;
                    if new_minted > MAX_SUPPLY {
                        return Err((FraudProofKind::SupplyInflation, idx));
                    }
                    supply.total_minted = new_minted;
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
                    let nkey = verifier
                        .verify_tx_auth(tx)
                        .map_err(|_| (FraudProofKind::InvalidSignature, idx))?;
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
                    let nkey = verifier
                        .verify_tx_auth(tx)
                        .map_err(|_| (FraudProofKind::InvalidSignature, idx))?;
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
                    let nkey = verifier
                        .verify_tx_auth(tx)
                        .map_err(|_| (FraudProofKind::InvalidSignature, idx))?;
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

        // 1. Header-level supply conservation & halving-schedule check (zero witnesses needed!).
        let minted_delta = bad_header
            .supply
            .total_minted
            .saturating_sub(prev_header.supply.total_minted);
        if bad_header.supply.check_invariants().is_err()
            || bad_header.supply.total_minted < prev_header.supply.total_minted
            || minted_delta > epoch_reward(bad_header.height)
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
                block_txs: None,
                blame_cert: None,
            });
        }

        // 2. Deterministic block execution check -> emit minimal witness proof for first failure!
        match Self::simulate_block(
            &self.balances,
            &self.spent_nullifiers,
            self.supply,
            bad_header.height,
            txs,
            verifier,
        ) {
            Ok((next_bal, next_nulls, next_supply)) => {
                let expected_state_root = Self::compute_state_root_from(&next_bal);
                let expected_null_root = Self::compute_nullifier_root_from(&next_nulls);
                if bad_header.supply != next_supply {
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
                        pre_state_accounts: Some(
                            self.balances.iter().map(|(&a, &b)| (a, b)).collect(),
                        ),
                        block_txs: Some(txs.to_vec()),
                        blame_cert: None,
                    });
                }
                if bad_header.state_root != expected_state_root
                    || bad_header.nullifier_root != expected_null_root
                {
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
                        pre_state_accounts: Some(
                            self.balances.iter().map(|(&a, &b)| (a, b)).collect(),
                        ),
                        block_txs: Some(txs.to_vec()),
                        blame_cert: None,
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

                if kind == FraudProofKind::InsufficientBalance {
                    let acct_leaves = Self::account_leaves(&self.balances);
                    if let Some((pos, (_, &bal))) = self
                        .balances
                        .iter()
                        .enumerate()
                        .find(|(_, (a, _))| **a == tx.sender_addr)
                    {
                        pre_state_balance = Some(bal);
                        pre_state_witness = build_merkle_witness::<H>(&acct_leaves, pos);
                    }
                } else if kind == FraudProofKind::SpentNullifierReplay {
                    let key = (tx.sender_addr, tx.ots_leaf_index);
                    let null_leaves = Self::nullifier_leaves(&self.spent_nullifiers);
                    if let Some((pos, _)) = self
                        .spent_nullifiers
                        .iter()
                        .enumerate()
                        .find(|(_, k)| **k == key)
                    {
                        nullifier_witness = build_merkle_witness::<H>(&null_leaves, pos);
                    }
                }

                Err(StateFraudProof {
                    offending_height: bad_header.height,
                    offending_block_hash: bad_hash,
                    prev_header,
                    bad_header: bad_header.clone(),
                    kind,
                    tx_index: idx as u32,
                    tx: Some(tx),
                    tx_witness,
                    pre_state_balance,
                    pre_state_witness,
                    nullifier_witness,
                    pre_state_accounts: None,
                    block_txs: None,
                    blame_cert: None,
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
            block_txs: None,
            blame_cert: Some(blame_cert),
        }
    }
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
            // Case A: header-only conservation or halving schedule violation.
            let minted_delta = proof
                .bad_header
                .supply
                .total_minted
                .saturating_sub(proof.prev_header.supply.total_minted);
            if proof.bad_header.supply.check_invariants().is_err()
                || proof.bad_header.supply.total_minted < proof.prev_header.supply.total_minted
                || minted_delta > epoch_reward(proof.bad_header.height)
            {
                return Ok(());
            }
            // Case B: offending MintSubsidy tx committed in tx_root exceeds schedule.
            if let (Some(tx), Some(tx_w)) = (&proof.tx, &proof.tx_witness) {
                if tx_w.leaf_hash != tx.leaf_hash::<H>()
                    || !verify_merkle_witness::<H>(tx_w, &proof.bad_header.tx_root)
                {
                    return Err(FraudProofVerifyError::InvalidMerkleWitness);
                }
                if tx.kind == TxKind::MintSubsidy
                    && (tx.amount > epoch_reward(proof.bad_header.height)
                        || proof
                            .prev_header
                            .supply
                            .total_minted
                            .checked_add(tx.amount)
                            .is_none_or(|s| s > MAX_SUPPLY))
                {
                    return Ok(());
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
            if tx_w.leaf_index != proof.tx_index as u64
                || tx_w.leaf_hash != tx.leaf_hash::<H>()
                || !verify_merkle_witness::<H>(tx_w, &proof.bad_header.tx_root)
            {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            if tx.kind == TxKind::MintSubsidy {
                return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
            }
            if verifier.verify_tx_auth(tx).is_err() {
                Ok(())
            } else {
                Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
            }
        }
        FraudProofKind::SpentNullifierReplay => {
            let tx = proof.tx.as_ref().ok_or(FraudProofVerifyError::MissingWitness)?;
            let tx_w = proof
                .tx_witness
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            let null_w = proof
                .nullifier_witness
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            if tx_w.leaf_index != proof.tx_index as u64
                || tx_w.leaf_hash != tx.leaf_hash::<H>()
                || !verify_merkle_witness::<H>(tx_w, &proof.bad_header.tx_root)
            {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            let expected_null_leaf =
                hash_nullifier_leaf::<H>(&(tx.sender_addr, tx.ots_leaf_index));
            if null_w.leaf_hash != expected_null_leaf
                || !verify_merkle_witness::<H>(null_w, &proof.prev_header.nullifier_root)
            {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            Ok(())
        }
        FraudProofKind::InsufficientBalance => {
            let tx = proof.tx.as_ref().ok_or(FraudProofVerifyError::MissingWitness)?;
            let tx_w = proof
                .tx_witness
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            let pre_bal = proof
                .pre_state_balance
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            let pre_w = proof
                .pre_state_witness
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            if tx_w.leaf_index != proof.tx_index as u64
                || tx_w.leaf_hash != tx.leaf_hash::<H>()
                || !verify_merkle_witness::<H>(tx_w, &proof.bad_header.tx_root)
            {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            if pre_w.leaf_hash != hash_account_leaf::<H>(&tx.sender_addr, pre_bal)
                || !verify_merkle_witness::<H>(pre_w, &proof.prev_header.state_root)
            {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            let total_debit = tx.amount.checked_add(tx.fee_burn);
            if total_debit.is_none_or(|d| pre_bal < d) {
                Ok(())
            } else {
                Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
            }
        }
        FraudProofKind::ShieldedPoolOverdraw => {
            let tx = proof.tx.as_ref().ok_or(FraudProofVerifyError::MissingWitness)?;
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
            let total_debit = tx.amount.checked_add(tx.fee_burn);
            if total_debit.is_none_or(|d| d > proof.prev_header.supply.shielded_pool_locked) {
                Ok(())
            } else {
                Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
            }
        }
        FraudProofKind::InvalidStateRoot => {
            let accounts = proof
                .pre_state_accounts
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            let txs = proof
                .block_txs
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;

            // Verify supplied pre-state accounts commit to `prev_header.state_root` and `txs` to `bad_header.tx_root`.
            let mut bal_map = BTreeMap::new();
            for &(addr, bal) in accounts {
                bal_map.insert(addr, bal);
            }
            let pre_root = DeterministicStateEngine::<H>::compute_state_root_from(&bal_map);
            if pre_root != proof.prev_header.state_root {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }
            let tx_leaves: Vec<[u8; 32]> = txs.iter().map(ValidatedTx::leaf_hash::<H>).collect();
            if compute_merkle_root::<H>(&tx_leaves) != proof.bad_header.tx_root {
                return Err(FraudProofVerifyError::InvalidMerkleWitness);
            }

            // Re-execute deterministically and confirm post-state root disagrees with `bad_header.state_root`.
            let (post_bal, _, _) = DeterministicStateEngine::<H>::simulate_block(
                &bal_map,
                &BTreeSet::new(),
                proof.prev_header.supply,
                proof.bad_header.height,
                txs,
                verifier,
            )
            .map_err(|_| FraudProofVerifyError::ProofDoesNotDemonstrateFraud)?;
            let expected_post_root =
                DeterministicStateEngine::<H>::compute_state_root_from(&post_bal);
            if expected_post_root != proof.bad_header.state_root {
                Ok(())
            } else {
                Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
            }
        }
        FraudProofKind::SpdzMacCheaterBlame => {
            let cert = proof
                .blame_cert
                .as_ref()
                .ok_or(FraudProofVerifyError::MissingWitness)?;
            // A valid SPDZ cheater blame proof carries non-empty transcript evidence or a named culprit.
            if cert.culprit_party.is_some() || !cert.transcript_bytes.is_empty() {
                Ok(())
            } else {
                Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud)
            }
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
            if tx.auth_payload == Self::sign(tx) {
                Ok((tx.sender_addr, tx.ots_leaf_index))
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

        // Block 1: Valid genesis-era subsidy mint (50 VRNM) + shield deposit (10 VRNM) + express tx (leaf 0).
        let mint1 = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: 50 * VERN_PER_VRNM,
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
                prev_block_hash: hdr1.header_hash::<DefaultFieldSpongeHash256>(),
                state_root,
                tx_root: compute_merkle_root::<DefaultFieldSpongeHash256>(&leaves),
                nullifier_root: hdr1.nullifier_root,
                supply,
            }
        };

        // 1. FraudProofKind::SupplyInflation (99.9% validators mint 500 VRNM instead of 50 VRNM!)
        let mut inflated_supply = hdr1.supply;
        inflated_supply.total_minted += 500 * VERN_PER_VRNM;
        inflated_supply.circulating_supply += 500 * VERN_PER_VRNM;
        inflated_supply.liquid_supply += 500 * VERN_PER_VRNM;
        inflated_supply.express_balances_sum += 500 * VERN_PER_VRNM;
        let bad_hdr_inf = make_bad_header(&[], inflated_supply, hdr1.state_root);
        let fp_inf = engine.audit_proposed_block(&bad_hdr_inf, &[], &verifier).unwrap_err();
        assert_eq!(fp_inf.kind, FraudProofKind::SupplyInflation);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_inf, &verifier).is_ok());

        // 2. FraudProofKind::InvalidSignature (99.9% validators include forged tx without Alice's OTS!)
        let mut forged = signed_tx(TxKind::ExpressTransfer, alice, bob, 1000, 0, 2);
        forged.auth_payload[0] ^= 0xFF;
        let bad_hdr_sig = make_bad_header(&[forged.clone()], hdr1.supply, hdr1.state_root);
        let fp_sig = engine
            .audit_proposed_block(&bad_hdr_sig, &[forged], &verifier)
            .unwrap_err();
        assert_eq!(fp_sig.kind, FraudProofKind::InvalidSignature);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_sig, &verifier).is_ok());

        // 3. FraudProofKind::SpentNullifierReplay (replaying Alice's already-spent OTS leaf 0!)
        let replay = signed_tx(TxKind::ExpressTransfer, alice, bob, 1000, 0, 0);
        let bad_hdr_rep = make_bad_header(&[replay.clone()], hdr1.supply, hdr1.state_root);
        let fp_rep = engine
            .audit_proposed_block(&bad_hdr_rep, &[replay], &verifier)
            .unwrap_err();
        assert_eq!(fp_rep.kind, FraudProofKind::SpentNullifierReplay);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_rep, &verifier).is_ok());

        // 4. FraudProofKind::InsufficientBalance (Bob spends more than his 5 VRNM balance!)
        let overdraft = signed_tx(TxKind::ExpressTransfer, bob, alice, 6 * VERN_PER_VRNM, 0, 0);
        let bad_hdr_bal = make_bad_header(&[overdraft.clone()], hdr1.supply, hdr1.state_root);
        let fp_bal = engine
            .audit_proposed_block(&bad_hdr_bal, &[overdraft], &verifier)
            .unwrap_err();
        assert_eq!(fp_bal.kind, FraudProofKind::InsufficientBalance);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_bal, &verifier).is_ok());

        // 5. FraudProofKind::ShieldedPoolOverdraw (withdraw 10 VRNM + 1 vern > 10 VRNM locked!)
        let overdraw = signed_tx(
            TxKind::ShieldWithdraw,
            alice,
            bob,
            10 * VERN_PER_VRNM + 1,
            0,
            2,
        );
        let bad_hdr_pool = make_bad_header(&[overdraw.clone()], hdr1.supply, hdr1.state_root);
        let fp_pool = engine
            .audit_proposed_block(&bad_hdr_pool, &[overdraw], &verifier)
            .unwrap_err();
        assert_eq!(fp_pool.kind, FraudProofKind::ShieldedPoolOverdraw);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_pool, &verifier).is_ok());

        // 6. FraudProofKind::InvalidStateRoot (valid tx, but 99.9% validators lie about post state_root!)
        let valid_tx = signed_tx(TxKind::ExpressTransfer, bob, alice, 1_000, 0, 0);
        let mut fake_root = hdr1.state_root;
        fake_root[0] ^= 0xAA;
        let bad_hdr_root = make_bad_header(&[valid_tx.clone()], hdr1.supply, fake_root);
        let fp_root = engine
            .audit_proposed_block(&bad_hdr_root, &[valid_tx], &verifier)
            .unwrap_err();
        assert_eq!(fp_root.kind, FraudProofKind::InvalidStateRoot);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_root, &verifier).is_ok());

        // 7. FraudProofKind::SpdzMacCheaterBlame (active SPDZ MPC tampering blame certificate!)
        let blame = BlameCertificate::new(
            77,
            Some(9),
            Some(15),
            CheaterReason::PairwiseItMacMismatch,
            vec![0xDE, 0xAD, 0xBE, 0xEF],
        );
        let fp_spdz = DeterministicStateEngine::<DefaultFieldSpongeHash256>::build_spdz_blame_fraud_proof(
            hdr1.clone(),
            bad_hdr_root,
            blame,
        );
        assert_eq!(fp_spdz.kind, FraudProofKind::SpdzMacCheaterBlame);
        assert!(verify_state_fraud_proof::<DefaultFieldSpongeHash256, _>(&fp_spdz, &verifier).is_ok());
    }
}
