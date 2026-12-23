//! Batches: what a lane's node proposes, and what all nodes vote on.
//!
//! A batch holds session openings followed by signed runs. Its digest covers the header, every
//! opening, every run, and every sender tag. The header names the digest of the batch before it, so
//! one digest fixes the whole history of the lane.

use std::ops::Deref;
use std::sync::{Arc, Mutex};

use super::run::{RunHeader, TAG_LEN};
use super::{LaneError, MAX_BATCH_BYTES, quorum::Digest};
use crate::blake3::Domain;

/// Encoded length of a [`BatchHeader`].
pub const BATCH_HEADER_LEN: usize = 80;
/// Most runs in one batch.
pub const MAX_BATCH_RUNS: usize = 16_384;

const OPENINGS: Domain = Domain::new("Vernam lane batch openings V1");
const BATCH: Domain = Domain::new("Vernam lane batch V1");

/// Fixed fields of a batch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BatchHeader {
    pub chain_id: u64,
    pub lane: u32,
    pub runs: u32,
    pub seq: u64,
    pub epoch: u64,
    pub openings_len: u32,
    pub runs_len: u32,
    pub previous: Digest,
}

impl BatchHeader {
    pub fn to_bytes(self) -> [u8; BATCH_HEADER_LEN] {
        let mut out = [0u8; BATCH_HEADER_LEN];
        out[0..8].copy_from_slice(&self.chain_id.to_le_bytes());
        out[8..12].copy_from_slice(&self.lane.to_le_bytes());
        out[12..16].copy_from_slice(&self.runs.to_le_bytes());
        out[16..24].copy_from_slice(&self.seq.to_le_bytes());
        out[24..32].copy_from_slice(&self.epoch.to_le_bytes());
        out[32..36].copy_from_slice(&self.openings_len.to_le_bytes());
        out[36..40].copy_from_slice(&self.runs_len.to_le_bytes());
        out[48..80].copy_from_slice(&self.previous);
        out
    }

    pub fn parse(b: &[u8; BATCH_HEADER_LEN]) -> Result<Self, LaneError> {
        let word = |at: usize| u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]]);
        let long = |at: usize| u64::from(word(at)) | u64::from(word(at + 4)) << 32;
        let header = Self {
            chain_id: long(0),
            lane: word(8),
            runs: word(12),
            seq: long(16),
            epoch: long(24),
            openings_len: word(32),
            runs_len: word(36),
            previous: *b.last_chunk().expect("header holds a digest"),
        };
        if long(40) != 0 {
            return Err(LaneError::Invalid("reserved batch bytes must be zero"));
        }
        let payload = u64::from(header.openings_len) + u64::from(header.runs_len);
        if payload == 0 || payload > MAX_BATCH_BYTES as u64 || header.runs as usize > MAX_BATCH_RUNS
        {
            return Err(LaneError::Invalid("batch size is out of range"));
        }
        Ok(header)
    }

    pub fn payload_len(&self) -> usize {
        self.openings_len as usize + self.runs_len as usize
    }
}

/// Builds the digest of a batch while its runs arrive.
pub struct BatchHasher(Vec<u8>);

impl BatchHasher {
    pub fn new(header: &BatchHeader, openings: &[u8], nodes: usize) -> Self {
        let mut input = Vec::with_capacity(
            BATCH_HEADER_LEN + 32 + header.runs as usize * (32 + nodes * TAG_LEN),
        );
        input.extend_from_slice(&header.to_bytes());
        input.extend_from_slice(&OPENINGS.hash(openings));
        Self(input)
    }

    pub fn run(&mut self, digest: &Digest, tags: &[u8]) {
        self.0.extend_from_slice(digest);
        self.0.extend_from_slice(tags);
    }

    pub fn finish(self) -> Digest {
        BATCH.hash(&self.0)
    }
}

/// Buffers that are reused, so a busy node does not keep asking for new memory.
#[derive(Default)]
pub struct Pool(Mutex<Vec<Box<[u8]>>>);

/// Free buffers a pool keeps.
const MAX_POOLED: usize = 64;

impl Pool {
    pub fn take(self: &Arc<Self>) -> Buffer {
        let reused = self.0.lock().unwrap_or_else(|e| e.into_inner()).pop();
        Buffer {
            bytes: reused.unwrap_or_else(|| vec![0u8; MAX_BATCH_BYTES].into()),
            len: 0,
            pool: Arc::clone(self),
        }
    }
}

/// A buffer of [`MAX_BATCH_BYTES`], of which the first `len` bytes are in use.
pub struct Buffer {
    bytes: Box<[u8]>,
    len: usize,
    pool: Arc<Pool>,
}

impl Buffer {
    /// The whole buffer, for filling. Follow with [`Self::set_len`].
    pub fn space(&mut self) -> &mut [u8] {
        &mut self.bytes
    }

    pub fn set_len(&mut self, len: usize) {
        self.len = len.min(self.bytes.len());
    }
}

impl Deref for Buffer {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl Drop for Buffer {
    fn drop(&mut self) {
        let mut free = self.pool.0.lock().unwrap_or_else(|e| e.into_inner());
        if free.len() < MAX_POOLED {
            free.push(std::mem::take(&mut self.bytes));
        }
    }
}

/// A run inside a [`Part`].
#[derive(Debug, Clone, Copy)]
pub struct RunMeta {
    pub header: RunHeader,
    pub digest: Digest,
    /// Account that pays for the run.
    pub account: u16,
    /// Amounts plus fees.
    pub debit: u64,
    /// Whether this node's own sender tag was right.
    pub vouched: bool,
    /// Where the run starts in its buffer.
    pub at: usize,
}

impl RunMeta {
    pub fn new(at: usize, header: RunHeader) -> Self {
        Self {
            header,
            digest: [0; 32],
            account: 0,
            debit: 0,
            vouched: false,
            at,
        }
    }

    pub fn fees(&self) -> u64 {
        u64::from(self.header.count) * u64::from(self.header.fee_vern)
    }

    /// Sender tags for all nodes, from the buffer the run is in.
    pub fn tags<'a>(&self, bytes: &'a [u8], nodes: usize) -> &'a [u8] {
        &bytes[self.at + self.header.run_len()..][..nodes * TAG_LEN]
    }
}

/// Runs that arrived together and share a buffer.
pub struct Part {
    pub bytes: Buffer,
    pub runs: Vec<RunMeta>,
    /// Told what became of the runs. Only on the node that proposed them.
    pub receipt: Option<super::Receipt>,
}

impl Part {
    /// Bytes of one run, without its tags.
    pub fn run(&self, run: &RunMeta) -> &[u8] {
        &self.bytes[run.at..run.at + run.header.run_len()]
    }
}

/// A checked batch.
pub struct Batch {
    pub header: BatchHeader,
    pub digest: Digest,
    pub openings: Vec<u8>,
    pub parts: Vec<Part>,
    /// Told once the openings are applied. Only on the node that proposed them.
    pub receipts: Vec<super::Receipt>,
}

impl Batch {
    /// All runs in order, with their buffers.
    pub fn runs(&self) -> impl Iterator<Item = (&Part, &RunMeta)> {
        self.parts
            .iter()
            .flat_map(|part| part.runs.iter().map(move |run| (part, run)))
    }

    /// Indices of runs whose tag for this node was wrong.
    pub fn not_vouched(&self) -> Vec<u32> {
        let runs = self.runs().enumerate();
        runs.filter(|(_, (_, run))| !run.vouched)
            .map(|(at, _)| at as u32)
            .collect()
    }
}
