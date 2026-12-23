//! Runs: many payments from one sender, signed together.
//!
//! A run holds its payments in columns: all recipients, then all amounts. The sender, the chain, the
//! fee, and the first nonce are written once, and the other nonces follow from the position. A
//! payment takes 2 bytes for the recipient plus 1, 2, 4, or 8 bytes for the amount.
//!
//! The sender signs a run by hashing all of it with BLAKE3 and giving every node a 16-byte tag of
//! that digest under a key that only the sender and that node know. Changing, adding, removing, or
//! reordering any payment changes the digest and breaks every tag. One node's key cannot make a tag
//! that another node accepts.

use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

use super::{ACCOUNTS, LaneError};
use crate::blake3::Domain;
use crate::field::zeroize_slice;
use crate::ots_session::MAX_COMPACT_AMOUNT;

/// Fixed fields in front of the payment columns.
pub const RUN_HEADER_LEN: usize = 32;
/// Most payments in one run.
pub const MAX_RUN_PAYMENTS: usize = 65_536;
/// Length of a sender tag.
pub const TAG_LEN: usize = 16;

const RUN: Domain = Domain::new("Vernam lane run V1");
const RUN_TAG: Domain = Domain::new("Vernam lane run sender tag V1");
const NODE_KEY: Domain = Domain::new("Vernam lane session node key V1");
const KEY_COMMITMENT: Domain = Domain::new("Vernam lane session key commitment V1");
const KEY_ROOT: Domain = Domain::new("Vernam lane session key root V1");

/// Decoded fixed fields of a run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunHeader {
    pub chain_id: u64,
    pub session_id: u32,
    pub count: u32,
    pub first_nonce: u64,
    pub fee_vern: u32,
    pub amount_width: u8,
}

impl RunHeader {
    fn to_bytes(self) -> [u8; RUN_HEADER_LEN] {
        let mut out = [0u8; RUN_HEADER_LEN];
        out[0..8].copy_from_slice(&self.chain_id.to_le_bytes());
        out[8..12].copy_from_slice(&self.session_id.to_le_bytes());
        out[12..16].copy_from_slice(&self.count.to_le_bytes());
        out[16..24].copy_from_slice(&self.first_nonce.to_le_bytes());
        out[24..28].copy_from_slice(&self.fee_vern.to_le_bytes());
        out[28] = self.amount_width;
        out
    }

    /// Decode the header at the start of `bytes`, or `None` if there are too few bytes.
    pub fn parse(bytes: &[u8]) -> Result<Option<Self>, LaneError> {
        let Some(b) = bytes.first_chunk::<RUN_HEADER_LEN>() else {
            return Ok(None);
        };
        let word = |at: usize| u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]]);
        let long = |at: usize| u64::from(word(at)) | u64::from(word(at + 4)) << 32;
        let header = Self {
            chain_id: long(0),
            session_id: word(8),
            count: word(12),
            first_nonce: long(16),
            fee_vern: word(24),
            amount_width: b[28],
        };
        if header.count == 0 || header.count as usize > MAX_RUN_PAYMENTS {
            return Err(LaneError::Invalid("run must hold 1 to 65,536 payments"));
        }
        if !matches!(header.amount_width, 1 | 2 | 4 | 8) {
            return Err(LaneError::Invalid(
                "amount width must be 1, 2, 4, or 8 bytes",
            ));
        }
        if b[29..32] != [0; 3] {
            return Err(LaneError::Invalid("reserved run bytes must be zero"));
        }
        Ok(Some(header))
    }

    /// Length of the run without its tags.
    pub fn run_len(&self) -> usize {
        RUN_HEADER_LEN + self.count as usize * (2 + self.amount_width as usize)
    }
}

/// A checked view of the payment columns of a run.
#[derive(Clone, Copy)]
pub struct Payments<'a> {
    recipients: &'a [[u8; 2]],
    amounts: &'a [u8],
    width: u8,
}

impl<'a> Payments<'a> {
    /// The columns of `run`, which must be exactly `header.run_len()` bytes.
    pub fn new(header: &RunHeader, run: &'a [u8]) -> Self {
        let (recipients, amounts) = run[RUN_HEADER_LEN..].split_at(header.count as usize * 2);
        Self {
            recipients: recipients.as_chunks().0,
            amounts,
            width: header.amount_width,
        }
    }

    /// Sum of all amounts, or an error if one of them is zero or above the largest allowed amount.
    pub fn total(&self) -> Result<u128, LaneError> {
        let (sum, valid) = match self.width {
            1 => sum_column(self.amounts.as_chunks::<1>().0, |b| u32::from(b[0])),
            2 => sum_column(self.amounts.as_chunks::<2>().0, |b| {
                u32::from(u16::from_le_bytes(b))
            }),
            4 => {
                // The halves are summed apart, because 32-bit sums are quicker for the compiler to
                // spread over the lanes of a vector.
                let column = self.amounts.as_chunks::<4>().0;
                let (low, _) = sum_column(column, |b| u32::from(u16::from_le_bytes([b[0], b[1]])));
                let (high, _) = sum_column(column, |b| u32::from(u16::from_le_bytes([b[2], b[3]])));
                let zeros = column.iter().fold(false, |any, b| any | (*b == [0; 4]));
                (low + (high << 16), !zeros)
            }
            _ => {
                let (mut sum, mut valid) = (0u128, true);
                for b in self.amounts.as_chunks::<8>().0 {
                    let amount = u64::from_le_bytes(*b);
                    valid &= amount != 0 && amount <= MAX_COMPACT_AMOUNT;
                    sum += u128::from(amount);
                }
                (sum, valid)
            }
        };
        if valid {
            Ok(sum)
        } else {
            Err(LaneError::Invalid("payment amount is zero or too large"))
        }
    }

    /// Add every payment to its recipient's cell in `credits`. The caller must be the only writer.
    pub fn credit(&self, credits: &[AtomicU64; ACCOUNTS]) {
        match self.width {
            1 => credit_column(
                self.recipients,
                self.amounts.as_chunks::<1>().0,
                credits,
                |b| u64::from(b[0]),
            ),
            2 => credit_column(
                self.recipients,
                self.amounts.as_chunks::<2>().0,
                credits,
                |b| u64::from(u16::from_le_bytes(b)),
            ),
            4 => credit_column(
                self.recipients,
                self.amounts.as_chunks::<4>().0,
                credits,
                |b| u64::from(u32::from_le_bytes(b)),
            ),
            _ => credit_column(
                self.recipients,
                self.amounts.as_chunks::<8>().0,
                credits,
                u64::from_le_bytes,
            ),
        }
    }
}

/// Sum of a column of amounts below `2^16`, and whether none of them is zero.
#[inline(always)]
fn sum_column<const W: usize>(column: &[[u8; W]], amount: impl Fn([u8; W]) -> u32) -> (u128, bool) {
    // At most 65,536 amounts below 2^16 are summed here, so a `u32` cannot overflow.
    debug_assert!(column.len() <= MAX_RUN_PAYMENTS);
    let (mut sum, mut zero) = (0u32, false);
    for bytes in column {
        let value = amount(*bytes);
        sum += value;
        zero |= value == 0;
    }
    (u128::from(sum), !zero)
}

#[inline(always)]
fn credit_column<const W: usize>(
    recipients: &[[u8; 2]],
    amounts: &[[u8; W]],
    credits: &[AtomicU64; ACCOUNTS],
    amount: impl Fn([u8; W]) -> u64,
) {
    for (recipient, bytes) in recipients.iter().zip(amounts) {
        let cell = &credits[usize::from(u16::from_le_bytes(*recipient))];
        cell.store(cell.load(Relaxed).wrapping_add(amount(*bytes)), Relaxed);
    }
}

/// Digest a sender signs: all bytes of the run, without the tags.
pub fn run_digest(run: &[u8]) -> [u8; 32] {
    RUN.hash(run)
}

/// Tag of a run digest under one node's session key.
pub fn run_tag(node_key: &[u8; 32], digest: &[u8; 32]) -> [u8; TAG_LEN] {
    let digest = RUN_TAG.hash_secret(&mut tag_message(node_key, digest));
    *digest.first_chunk().expect("32-byte digest")
}

/// [`run_digest`] of many runs at once.
pub fn run_digests(runs: &[&[u8]], out: &mut Vec<[u8; 32]>) {
    RUN.hash_many(runs, out);
}

/// Input of [`run_tag`].
pub fn tag_message(node_key: &[u8; 32], digest: &[u8; 32]) -> [u8; 64] {
    let mut msg = [0u8; 64];
    msg[..32].copy_from_slice(node_key);
    msg[32..].copy_from_slice(digest);
    msg
}

/// [`run_tag`] of many [`tag_message`]s at once. They are wiped, because they hold keys.
pub fn run_tags(messages: &mut [[u8; 64]]) -> impl Iterator<Item = [u8; TAG_LEN]> {
    let mut tags = Vec::new();
    let inputs: Vec<&[u8]> = messages.iter().map(|msg| &msg[..]).collect();
    RUN_TAG.hash_many(&inputs, &mut tags);
    zeroize_slice(messages.as_flattened_mut());
    tags.into_iter()
        .map(|tag| *tag.first_chunk().expect("32-byte digest"))
}

/// Public commitment to one node's session key, so a node can tell the right key from a wrong one.
pub fn key_commitment(node_key: &[u8; 32]) -> [u8; 32] {
    let mut msg = *node_key;
    KEY_COMMITMENT.hash_secret(&mut msg)
}

/// The value the owner's wallet signs into the session certificate. It fixes every node's key.
pub fn session_key_root(session_id: u32, commitments: &[[u8; 32]]) -> [u8; 32] {
    let mut msg = Vec::with_capacity(4 + commitments.len() * 32);
    msg.extend_from_slice(&session_id.to_le_bytes());
    msg.extend_from_slice(commitments.as_flattened());
    KEY_ROOT.hash(&msg)
}

/// The sender's side of a session: one secret key for every node.
pub struct SenderKeys {
    chain_id: u64,
    session_id: u32,
    node_keys: Vec<[u8; 32]>,
}

impl Drop for SenderKeys {
    fn drop(&mut self) {
        zeroize_slice(self.node_keys.as_flattened_mut());
    }
}

impl SenderKeys {
    /// Derive the keys for `nodes` nodes from a secret random `seed`, used for this session only.
    pub fn derive(seed: &[u8; 32], chain_id: u64, session_id: u32, nodes: usize) -> Self {
        let node_keys = (0..nodes as u32).map(|node| {
            let mut msg = [0u8; 48];
            msg[..32].copy_from_slice(seed);
            msg[32..40].copy_from_slice(&chain_id.to_le_bytes());
            msg[40..44].copy_from_slice(&session_id.to_le_bytes());
            msg[44..].copy_from_slice(&node.to_le_bytes());
            NODE_KEY.hash_secret(&mut msg)
        });
        Self {
            chain_id,
            session_id,
            node_keys: node_keys.collect(),
        }
    }

    /// The key to give to `node`, and to nobody else.
    pub fn node_key(&self, node: usize) -> &[u8; 32] {
        &self.node_keys[node]
    }

    /// Public commitments to all node keys.
    pub fn commitments(&self) -> Vec<[u8; 32]> {
        self.node_keys.iter().map(key_commitment).collect()
    }

    /// Sign `payments` (recipient, amount) as one run and append it with its tags to `out`.
    pub fn sign_run(
        &self,
        first_nonce: u64,
        fee_vern: u32,
        payments: &[(u16, u64)],
        out: &mut Vec<u8>,
    ) -> Result<(), LaneError> {
        let largest = payments.iter().map(|p| p.1).max().unwrap_or(0);
        let amount_width = match largest {
            0..=0xFF => 1,
            0x100..=0xFFFF => 2,
            0x1_0000..=0xFFFF_FFFF => 4,
            _ => 8,
        };
        let header = RunHeader {
            chain_id: self.chain_id,
            session_id: self.session_id,
            count: u32::try_from(payments.len()).unwrap_or(u32::MAX),
            first_nonce,
            fee_vern,
            amount_width,
        };
        let bytes = header.to_bytes();
        RunHeader::parse(&bytes)?;
        let start = out.len();
        out.reserve(header.run_len() + self.node_keys.len() * TAG_LEN);
        out.extend_from_slice(&bytes);
        out.extend(payments.iter().flat_map(|p| p.0.to_le_bytes()));
        for (_, amount) in payments {
            out.extend_from_slice(&amount.to_le_bytes()[..usize::from(amount_width)]);
        }
        if let Err(e) = Payments::new(&header, &out[start..]).total() {
            out.truncate(start);
            return Err(e);
        }
        let digest = run_digest(&out[start..]);
        for key in &self.node_keys {
            out.extend_from_slice(&run_tag(key, &digest));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cells() -> Box<[AtomicU64; ACCOUNTS]> {
        let cells: Box<[AtomicU64]> = (0..ACCOUNTS).map(|_| AtomicU64::new(0)).collect();
        cells.try_into().unwrap()
    }

    #[test]
    fn every_amount_width_round_trips() {
        let keys = SenderKeys::derive(&[3; 32], 2, 9, 4);
        for (largest, width) in [
            (200u64, 1u8),
            (60_000, 2),
            (4_000_000_000, 4),
            (MAX_COMPACT_AMOUNT, 8),
        ] {
            let payments: Vec<(u16, u64)> = (0..1000u64)
                .map(|i| ((i * 97) as u16, largest - i % 7))
                .collect();
            let mut run = Vec::new();
            keys.sign_run(5, 3, &payments, &mut run).unwrap();
            let header = RunHeader::parse(&run).unwrap().unwrap();
            assert_eq!(
                (header.amount_width, header.count, header.first_nonce),
                (width, 1000, 5)
            );
            assert_eq!(run.len(), header.run_len() + 4 * TAG_LEN);
            let columns = Payments::new(&header, &run[..header.run_len()]);
            assert_eq!(
                columns.total().unwrap(),
                payments.iter().map(|p| u128::from(p.1)).sum()
            );
            let credits = cells();
            columns.credit(&credits);
            let mut expected = vec![0u64; ACCOUNTS];
            for (to, amount) in payments {
                expected[usize::from(to)] = expected[usize::from(to)].wrapping_add(amount);
            }
            assert!(
                credits
                    .iter()
                    .zip(expected)
                    .all(|(got, want)| got.load(Relaxed) == want)
            );
        }
    }

    #[test]
    fn changing_any_byte_breaks_every_tag_and_keys_do_not_cross_nodes() {
        let keys = SenderKeys::derive(&[3; 32], 2, 9, 4);
        let mut run = Vec::new();
        keys.sign_run(0, 0, &[(1, 10), (2, 20), (3, 30)], &mut run)
            .unwrap();
        let (body, tags) = run.split_at(run.len() - 4 * TAG_LEN);
        let digest = run_digest(body);
        for (node, tag) in tags.as_chunks::<TAG_LEN>().0.iter().enumerate() {
            for other in 0..4 {
                assert_eq!(
                    run_tag(keys.node_key(other), &digest) == *tag,
                    node == other
                );
            }
        }
        for at in 0..body.len() {
            let mut changed = body.to_vec();
            changed[at] ^= 1;
            assert_ne!(run_digest(&changed), digest, "byte {at}");
        }
    }

    #[test]
    fn zero_and_oversized_amounts_and_bad_headers_are_refused() {
        let keys = SenderKeys::derive(&[3; 32], 2, 9, 4);
        for bad in [0, MAX_COMPACT_AMOUNT + 1] {
            let mut out = vec![7];
            assert!(keys.sign_run(0, 0, &[(1, 5), (2, bad)], &mut out).is_err());
            assert_eq!(out, [7], "a refused run leaves nothing behind");
        }
        assert!(keys.sign_run(0, 0, &[], &mut Vec::new()).is_err());
        let mut run = Vec::new();
        keys.sign_run(0, 0, &[(1, 10)], &mut run).unwrap();
        assert_eq!(RunHeader::parse(&run[..31]).unwrap(), None);
        for (at, value) in [(12, 0u8), (15, 1), (28, 3), (28, 0), (29, 1), (31, 1)] {
            let mut changed = run.clone();
            changed[at] = value;
            assert!(RunHeader::parse(&changed).is_err(), "byte {at} = {value}");
        }
    }
}
