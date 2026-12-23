//! BLAKE3 (`derive_key` mode) for Vernam's symmetric payment checks and batch fingerprints.
//!
//! - **What uses it**: per-sender and per-owner payment tags, pads expanded for wave, session, and
//!   channel payments, channel hashchains, commitments inside private transfers, batch and block
//!   fingerprints, and crash-log checksums.
//! - **What does not**: WOTS+ wallet signatures, wallet addresses, anything a wallet signs, mining,
//!   and the locked kernel crates all stay on SHA3-256 (`crate::keccak`).
//! - **Domains**: every use has its own [`Domain`], whose key is computed at compile time from a
//!   fixed context string. Two domains never produce related outputs, and separation costs nothing
//!   at run time.
//! - **Speed**: input over 1 KiB is hashed up to 16 chunks at once with AVX-512, or 8 with AVX2,
//!   chosen at run time. Other CPUs use the portable code. All three give identical output.
//! - **Hygiene**: no table lookups or branches depend on input bytes, and the working state is
//!   overwritten with volatile writes once an output is taken, as `crate::keccak` does.
//!
//! Zero external crates.

use core::sync::atomic::{Ordering, compiler_fence};

const BLOCK_LEN: usize = 64;
const CHUNK_LEN: usize = 1024;
const OUT_LEN: usize = 32;
/// Chunks hashed together as one subtree (a power of two).
const GROUP_CHUNKS: usize = 64;
/// Widest number of blocks compressed side by side.
const MAX_LANES: usize = 16;
/// Longest message that shares lanes with others in [`Domain::hash_many`].
const MANY_MAX_LEN: usize = 32 * CHUNK_LEN;
/// Most groups that can wait at once for a `2^64 - 1` byte input.
const MAX_DEPTH: usize = 48;

const CHUNK_START: u32 = 1 << 0;
const CHUNK_END: u32 = 1 << 1;
const PARENT: u32 = 1 << 2;
const ROOT: u32 = 1 << 3;
const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

type Cv = [u8; OUT_LEN];
type Block = [u8; BLOCK_LEN];

/// Run `$round!` seven times with the message word order of each BLAKE3 round.
macro_rules! seven_rounds {
    ($round:ident) => {
        $round!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
        $round!(2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8);
        $round!(3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1);
        $round!(10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6);
        $round!(12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4);
        $round!(9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7);
        $round!(11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13);
    };
}

/// Overwrite an array with a volatile write the compiler cannot remove.
#[inline(always)]
fn wipe<T: Copy, const N: usize>(buf: &mut [T; N], zero: T) {
    // SAFETY: `buf` is a valid, aligned, uniquely borrowed array of `Copy` values.
    unsafe { core::ptr::write_volatile(buf, [zero; N]) };
    compiler_fence(Ordering::SeqCst);
}

#[inline(always)]
const fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) {
    s[a] = s[a].wrapping_add(x).wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_right(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(12);
    s[a] = s[a].wrapping_add(y).wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_right(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(7);
}

/// The BLAKE3 compression function (full 64-byte output) in portable code.
#[inline(always)]
const fn compress_portable(
    cv: &[u32; 8],
    m: &[u32; 16],
    counter: u64,
    len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut s = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter as u32,
        (counter >> 32) as u32,
        len,
        flags,
    ];
    macro_rules! round {
        ($a:literal, $b:literal, $c:literal, $d:literal, $e:literal, $f:literal, $g:literal,
         $h:literal, $i:literal, $j:literal, $k:literal, $l:literal, $m:literal, $n:literal,
         $o:literal, $p:literal) => {
            g(&mut s, 0, 4, 8, 12, m[$a], m[$b]);
            g(&mut s, 1, 5, 9, 13, m[$c], m[$d]);
            g(&mut s, 2, 6, 10, 14, m[$e], m[$f]);
            g(&mut s, 3, 7, 11, 15, m[$g], m[$h]);
            g(&mut s, 0, 5, 10, 15, m[$i], m[$j]);
            g(&mut s, 1, 6, 11, 12, m[$k], m[$l]);
            g(&mut s, 2, 7, 8, 13, m[$m], m[$n]);
            g(&mut s, 3, 4, 9, 14, m[$o], m[$p]);
        };
    }
    seven_rounds!(round);
    let mut i = 0;
    while i < 8 {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
        i += 1;
    }
    s
}

#[inline(always)]
const fn first_half(s: [u32; 16]) -> [u32; 8] {
    [s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]
}

/// Read up to one block as little-endian words, zero-padded.
#[inline(always)]
fn block_words(data: &[u8]) -> [u32; 16] {
    if let Ok(block) = data.try_into() {
        return full_block_words(block);
    }
    let mut block = [0u8; BLOCK_LEN];
    block[..data.len()].copy_from_slice(data);
    let words = full_block_words(&block);
    wipe(&mut block, 0);
    words
}

#[inline(always)]
fn full_block_words(block: &Block) -> [u32; 16] {
    let mut words = [0u32; 16];
    for (word, bytes) in words.iter_mut().zip(block.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*bytes);
    }
    words
}

#[inline(always)]
fn cv_bytes(words: &[u32; 8]) -> Cv {
    let mut out = [0u8; OUT_LEN];
    for (bytes, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        *bytes = word.to_le_bytes();
    }
    out
}

/// The final, not yet compressed block of a chunk or parent. Whether it is the root of the whole
/// tree is only decided when an output is taken.
struct Node {
    cv: [u32; 8],
    block: [u32; 16],
    counter: u64,
    len: u32,
    flags: u32,
}

impl Node {
    /// Build the node of one chunk of at most [`CHUNK_LEN`] bytes.
    #[inline(always)]
    fn chunk(backend: Backend, key: &[u32; 8], data: &[u8], counter: u64) -> Self {
        debug_assert!(data.len() <= CHUNK_LEN);
        let mut cv = *key;
        let mut flags = DERIVE_KEY_MATERIAL | CHUNK_START;
        let mut rest = data;
        while rest.len() > BLOCK_LEN {
            let (block, tail) = rest.split_at(BLOCK_LEN);
            let words = block_words(block);
            cv = first_half(backend.compress(&cv, &words, counter, BLOCK_LEN as u32, flags));
            flags = DERIVE_KEY_MATERIAL;
            rest = tail;
        }
        Self {
            cv,
            block: block_words(rest),
            counter,
            len: rest.len() as u32,
            flags: flags | CHUNK_END,
        }
    }

    fn parent(key: &[u32; 8], left: &Cv, right: &Cv) -> Self {
        let mut pair = [0u8; BLOCK_LEN];
        pair[..OUT_LEN].copy_from_slice(left);
        pair[OUT_LEN..].copy_from_slice(right);
        Self {
            cv: *key,
            block: full_block_words(&pair),
            counter: 0,
            len: BLOCK_LEN as u32,
            flags: DERIVE_KEY_MATERIAL | PARENT,
        }
    }

    #[inline(always)]
    fn chaining_value(&self, backend: Backend) -> Cv {
        cv_bytes(&first_half(backend.compress(
            &self.cv,
            &self.block,
            self.counter,
            self.len,
            self.flags,
        )))
    }

    #[inline(always)]
    fn root_digest(&self, backend: Backend) -> [u8; OUT_LEN] {
        cv_bytes(&first_half(backend.compress(
            &self.cv,
            &self.block,
            0,
            self.len,
            self.flags | ROOT,
        )))
    }

    /// Fill `out` with root output bytes.
    fn root_fill(&self, backend: Backend, out: &mut [u8]) {
        for (part_idx, part) in out.chunks_mut(MAX_LANES * BLOCK_LEN).enumerate() {
            let first = (part_idx * MAX_LANES) as u64;
            let blocks = part.len().div_ceil(BLOCK_LEN);
            // One or two blocks are quicker one after the other.
            if blocks <= 2 || backend == Backend::Portable {
                for (i, block) in part.chunks_mut(BLOCK_LEN).enumerate() {
                    self.root_block(backend, first + i as u64, block);
                }
            } else {
                let mut wide = [[0u8; BLOCK_LEN]; MAX_LANES];
                backend.root_blocks(self, first, blocks, &mut wide);
                part.copy_from_slice(&wide.as_flattened()[..part.len()]);
                wipe(&mut wide, [0u8; BLOCK_LEN]);
            }
        }
    }

    /// Fill `out`, which holds at most one block, with root output block `counter`.
    #[inline(always)]
    fn root_block(&self, backend: Backend, counter: u64, out: &mut [u8]) {
        let flags = self.flags | ROOT;
        let words = backend.compress(&self.cv, &self.block, counter, self.len, flags);
        let mut block = [0u8; BLOCK_LEN];
        for (bytes, word) in block.as_chunks_mut::<4>().0.iter_mut().zip(words) {
            *bytes = word.to_le_bytes();
        }
        out.copy_from_slice(&block[..out.len()]);
        wipe(&mut block, 0);
    }
}

impl Drop for Node {
    #[inline(always)]
    fn drop(&mut self) {
        wipe(&mut self.cv, 0);
        wipe(&mut self.block, 0);
    }
}

/// Which code compresses several blocks side by side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Backend {
    Portable,
    #[cfg(target_arch = "x86_64")]
    Avx2,
    #[cfg(target_arch = "x86_64")]
    Avx512,
}

impl Backend {
    #[inline]
    fn detect() -> Self {
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512vl")
            {
                return Self::Avx512;
            }
            if std::arch::is_x86_feature_detected!("avx2") {
                return Self::Avx2;
            }
        }
        Self::Portable
    }

    /// Compress one block.
    #[inline(always)]
    fn compress(
        self,
        cv: &[u32; 8],
        block: &[u32; 16],
        counter: u64,
        len: u32,
        flags: u32,
    ) -> [u32; 16] {
        match self {
            Self::Portable => compress_portable(cv, block, counter, len, flags),
            // SAFETY: `Avx2` is only constructed after `avx2` was detected.
            #[cfg(target_arch = "x86_64")]
            Self::Avx2 => unsafe { x86::compress_avx2(cv, block, counter, len, flags) },
            // SAFETY: `Avx512` is only constructed after `avx512f` and `avx512vl` were detected.
            #[cfg(target_arch = "x86_64")]
            Self::Avx512 => unsafe { x86::compress_avx512(cv, block, counter, len, flags) },
        }
    }

    /// Chaining values of `chunks`, which start at chunk number `counter`.
    fn chunk_cvs(self, key: &[u32; 8], chunks: &[[u8; CHUNK_LEN]], counter: u64, out: &mut [Cv]) {
        debug_assert_eq!(chunks.len(), out.len());
        let groups = chunks.chunks(MAX_LANES).zip(out.chunks_mut(MAX_LANES));
        for (i, (group, group_out)) in groups.enumerate() {
            let first = counter + (i * MAX_LANES) as u64;
            if group.len() == 1 || self == Self::Portable {
                for (j, (chunk, cv)) in group.iter().zip(group_out).enumerate() {
                    *cv = Node::chunk(self, key, chunk, first + j as u64).chaining_value(self);
                }
                continue;
            }
            // Unused lanes repeat the first chunk and their output is dropped.
            let mut lanes: [&[Block]; MAX_LANES] = [group[0].as_chunks().0; MAX_LANES];
            for (lane, chunk) in lanes.iter_mut().zip(group) {
                *lane = chunk.as_chunks().0;
            }
            self.hash_lanes(key, &lanes, Some(first), DERIVE_KEY_MATERIAL, group_out);
        }
    }

    /// Chaining values of the parents of each 64-byte pair in `pairs`.
    fn parent_cvs(self, key: &[u32; 8], pairs: &[Block], out: &mut [Cv]) {
        debug_assert_eq!(pairs.len(), out.len());
        for (group, group_out) in pairs.chunks(MAX_LANES).zip(out.chunks_mut(MAX_LANES)) {
            if group.len() == 1 || self == Self::Portable {
                for (pair, cv) in group.iter().zip(group_out) {
                    let flags = DERIVE_KEY_MATERIAL | PARENT;
                    let words = full_block_words(pair);
                    let out_words = self.compress(key, &words, 0, BLOCK_LEN as u32, flags);
                    *cv = cv_bytes(&first_half(out_words));
                }
                continue;
            }
            let mut lanes: [&[Block]; MAX_LANES] = [&group[..1]; MAX_LANES];
            for (lane, pair) in lanes.iter_mut().zip(group.chunks(1)) {
                *lane = pair;
            }
            self.hash_lanes(key, &lanes, None, DERIVE_KEY_MATERIAL | PARENT, group_out);
        }
    }

    /// Hash 16 equally long lanes. `first_chunk` is the chunk number of lane 0, or `None` for
    /// parent blocks. Only the first `out.len()` results are kept.
    fn hash_lanes(
        self,
        key: &[u32; 8],
        lanes: &[&[Block]; MAX_LANES],
        first_chunk: Option<u64>,
        flags: u32,
        out: &mut [Cv],
    ) {
        #[cfg(target_arch = "x86_64")]
        {
            let mut cvs = [[0u8; OUT_LEN]; MAX_LANES];
            match self {
                // SAFETY: `Avx512` is only constructed after `avx512f` was detected.
                Self::Avx512 => unsafe {
                    x86::hash16(key, lanes, first_chunk, flags, &mut cvs);
                },
                Self::Avx2 => {
                    let halves = lanes.as_chunks().0.iter().zip(cvs.as_chunks_mut().0);
                    for (i, (lanes, cvs)) in halves.enumerate() {
                        if 8 * i < out.len() {
                            let first = first_chunk.map(|c| c + 8 * i as u64);
                            // SAFETY: `Avx2` is only constructed after `avx2` was detected.
                            unsafe { x86::hash8(key, lanes, first, flags, cvs) };
                        }
                    }
                }
                Self::Portable => unreachable!("portable code hashes one lane at a time"),
            }
            out.copy_from_slice(&cvs[..out.len()]);
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            let _ = (key, lanes, first_chunk, flags, out);
            unreachable!("portable code hashes one lane at a time");
        }
    }

    /// Write root output blocks `first ..` into `out`. At least the first `blocks` are filled.
    fn root_blocks(self, node: &Node, first: u64, blocks: usize, out: &mut [Block; MAX_LANES]) {
        #[cfg(target_arch = "x86_64")]
        match self {
            // SAFETY: `Avx512` is only constructed after `avx512f` was detected.
            Self::Avx512 => unsafe { x86::root16(node, first, out) },
            Self::Avx2 => {
                for (i, half) in out.as_chunks_mut().0.iter_mut().enumerate() {
                    if 8 * i < blocks {
                        // SAFETY: `Avx2` is only constructed after `avx2` was detected.
                        unsafe { x86::root8(node, first + 8 * i as u64, half) };
                    }
                }
            }
            Self::Portable => unreachable!("portable code writes one block at a time"),
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            let _ = (node, first, blocks, out);
            unreachable!("portable code writes one block at a time");
        }
    }
}

/// One chunk or parent block for [`Backend::run_jobs`].
struct Job<'a> {
    data: &'a [u8],
    counter: u64,
    /// [`ROOT`] if this is the last step of its message.
    flags: u32,
    parent: bool,
    /// Where the result goes.
    out: u32,
}

/// Up to `N` unrelated chunks or parents that are hashed side by side.
struct Lanes<'a, const N: usize> {
    /// Chaining values, one row for each word.
    cv: [[u32; N]; 8],
    /// The same chaining values, one after the other.
    done: [Cv; N],
    /// All ones for a lane that starts something new, so its chaining value is the key.
    fresh: [u32; N],
    /// Equally many blocks for every lane.
    blocks: [&'a [Block]; N],
    /// Counter (low and high half), block length, and flags of each lane.
    tail: [[u32; N]; 4],
}

impl Backend {
    /// Run all `jobs` and write their results to `out`. Lanes are refilled one by one, so jobs of
    /// different lengths keep all of them busy.
    fn run_jobs(self, key: &[u32; 8], jobs: &[Job<'_>], out: &mut [Cv]) {
        match self {
            #[cfg(target_arch = "x86_64")]
            Self::Avx512 => run_lanes::<16>(jobs, out, |lanes| {
                // SAFETY: `Avx512` is only constructed after `avx512f` was detected.
                unsafe { x86::step16(key, lanes) }
            }),
            #[cfg(target_arch = "x86_64")]
            Self::Avx2 => run_lanes::<8>(jobs, out, |lanes| {
                // SAFETY: `Avx2` is only constructed after `avx2` was detected.
                unsafe { x86::step8(key, lanes) }
            }),
            Self::Portable => {
                let _ = (key, jobs, out);
                unreachable!("portable code hashes one message at a time")
            }
        }
    }
}

/// Blocks for lanes without work.
static IDLE: [Block; CHUNK_LEN / BLOCK_LEN] = [[0u8; BLOCK_LEN]; CHUNK_LEN / BLOCK_LEN];

#[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
#[inline(always)]
fn run_lanes<const N: usize>(jobs: &[Job<'_>], out: &mut [Cv], step: impl Fn(&mut Lanes<'_, N>)) {
    const NONE: usize = usize::MAX;
    // Last blocks that are not full are copied here, zero-padded.
    let mut padded = [[0u8; BLOCK_LEN]; N];
    let (mut cv, mut done) = ([[0u32; N]; 8], [[0u8; OUT_LEN]; N]);
    let mut tail = [[0u32; N]; 4];
    let mut fresh = [0u32; N];
    let mut rest: [&[u8]; N] = [&[]; N];
    let mut job_of = [NONE; N];
    let mut next = 0;
    loop {
        // Give idle lanes new work, and find out how many blocks all lanes can do without a stop.
        let mut steps = CHUNK_LEN / BLOCK_LEN;
        let mut busy = false;
        for lane in 0..N {
            if job_of[lane] == NONE {
                let Some(job) = jobs.get(next) else { continue };
                job_of[lane] = next;
                next += 1;
                rest[lane] = job.data;
                fresh[lane] = u32::MAX;
                tail[0][lane] = job.counter as u32;
                tail[1][lane] = (job.counter >> 32) as u32;
                tail[3][lane] = DERIVE_KEY_MATERIAL | if job.parent { PARENT } else { CHUNK_START };
            }
            busy = true;
            steps = steps.min((rest[lane].len().max(1) - 1) / BLOCK_LEN);
        }
        if !busy {
            break;
        }
        // With `steps == 0`, at least one lane is at its last block. Do one block in every lane.
        let ending = steps == 0;
        let steps = steps.max(1);
        let mut last = [false; N];
        for lane in 0..N {
            if job_of[lane] == NONE {
                continue;
            }
            let left = rest[lane].len();
            last[lane] = ending && left <= BLOCK_LEN;
            tail[2][lane] = BLOCK_LEN as u32;
            if last[lane] {
                let job = &jobs[job_of[lane]];
                tail[2][lane] = left as u32;
                tail[3][lane] |= job.flags | if job.parent { 0 } else { CHUNK_END };
                if left < BLOCK_LEN {
                    padded[lane][..left].copy_from_slice(rest[lane]);
                    padded[lane][left..].fill(0);
                }
            }
        }
        let blocks = core::array::from_fn(|lane| {
            if job_of[lane] == NONE {
                &IDLE[..steps]
            } else if last[lane] && rest[lane].len() < BLOCK_LEN {
                core::slice::from_ref(&padded[lane])
            } else {
                &rest[lane].as_chunks().0[..steps]
            }
        });
        let mut lanes = Lanes {
            cv,
            done,
            fresh,
            blocks,
            tail,
        };
        step(&mut lanes);
        (cv, done) = (lanes.cv, lanes.done);
        fresh = [0; N];
        for lane in 0..N {
            if last[lane] {
                out[jobs[job_of[lane]].out as usize] = done[lane];
                job_of[lane] = NONE;
            } else if job_of[lane] != NONE {
                rest[lane] = &rest[lane][steps * BLOCK_LEN..];
                tail[3][lane] &= !CHUNK_START;
            }
        }
    }
    wipe(&mut padded, [0u8; BLOCK_LEN]);
    wipe(&mut cv, [0u32; N]);
    wipe(&mut done, [0u8; OUT_LEN]);
}

/// Hash all of `data` (1 byte up to [`GROUP_CHUNKS`] chunks) and combine neighbours until at most
/// `stop` chaining values are left at the front of the returned array.
fn reduce_group(
    backend: Backend,
    key: &[u32; 8],
    data: &[u8],
    counter: u64,
    stop: usize,
) -> [Cv; GROUP_CHUNKS] {
    let mut cvs = [[0u8; OUT_LEN]; GROUP_CHUNKS];
    let (whole, partial) = data.as_chunks::<CHUNK_LEN>();
    let mut n = whole.len();
    backend.chunk_cvs(key, whole, counter, &mut cvs[..n]);
    if !partial.is_empty() {
        cvs[n] = Node::chunk(backend, key, partial, counter + n as u64).chaining_value(backend);
        n += 1;
    }
    while n > stop {
        let mut parents = [[0u8; OUT_LEN]; GROUP_CHUNKS / 2];
        let pairs = n / 2;
        backend.parent_cvs(
            key,
            &cvs.as_flattened().as_chunks::<BLOCK_LEN>().0[..pairs],
            &mut parents[..pairs],
        );
        // An odd chaining value at the end moves up a level unchanged.
        if n % 2 == 1 {
            cvs[pairs] = cvs[n - 1];
        }
        cvs[..pairs].copy_from_slice(&parents[..pairs]);
        n = n.div_ceil(2);
    }
    cvs
}

/// Chaining values of finished groups that still wait for their right-hand neighbour.
struct Pending {
    cvs: [Cv; MAX_DEPTH],
    len: usize,
}

impl Pending {
    const fn new() -> Self {
        Self {
            cvs: [[0u8; OUT_LEN]; MAX_DEPTH],
            len: 0,
        }
    }

    /// Add finished group number `index`. More input must follow, so no parent made here can be the
    /// root.
    fn push(&mut self, backend: Backend, key: &[u32; 8], mut cv: Cv, index: u64) {
        let mut groups = index + 1;
        while groups.is_multiple_of(2) {
            self.len -= 1;
            cv = Node::parent(key, &self.cvs[self.len], &cv).chaining_value(backend);
            groups /= 2;
        }
        self.cvs[self.len] = cv;
        self.len += 1;
    }

    /// Join the last node with everything that is waiting and return the root.
    fn finish(&self, backend: Backend, key: &[u32; 8], mut node: Node) -> Node {
        for left in self.cvs[..self.len].iter().rev() {
            node = Node::parent(key, left, &node.chaining_value(backend));
        }
        node
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        wipe(&mut self.cvs, [0u8; OUT_LEN]);
    }
}

/// One use of BLAKE3, kept separate from every other use by its context string.
///
/// Declare it as a `const` so its key is computed at compile time:
/// `const TAG: Domain = Domain::new("Vernam <what it is for> V1");`
#[derive(Clone, Copy)]
pub struct Domain {
    key: [u32; 8],
}

impl Domain {
    /// Derive the key of a context string of 1 to 64 bytes. Context strings must be unique and
    /// fixed in the source code, never built from input.
    pub const fn new(context: &str) -> Self {
        let bytes = context.as_bytes();
        assert!(
            !bytes.is_empty() && bytes.len() <= BLOCK_LEN,
            "BLAKE3 context must be 1 to 64 bytes"
        );
        let mut block = [0u32; 16];
        let mut i = 0;
        while i < bytes.len() {
            block[i / 4] |= (bytes[i] as u32) << (8 * (i % 4));
            i += 1;
        }
        let flags = DERIVE_KEY_CONTEXT | CHUNK_START | CHUNK_END | ROOT;
        Self {
            key: first_half(compress_portable(&IV, &block, 0, bytes.len() as u32, flags)),
        }
    }

    /// 32-byte digest of `data`.
    #[inline]
    pub fn hash(&self, data: &[u8]) -> [u8; OUT_LEN] {
        let backend = Backend::detect();
        self.node(backend, data).root_digest(backend)
    }

    /// Digests of many separate messages, equal to calling [`Self::hash`] on each. Up to 16 messages,
    /// or chunks of longer ones, are hashed side by side, which makes short messages much faster.
    pub fn hash_many(&self, messages: &[&[u8]], out: &mut Vec<[u8; OUT_LEN]>) {
        self.hash_many_with(Backend::detect(), messages, out);
    }

    fn hash_many_with(&self, backend: Backend, messages: &[&[u8]], out: &mut Vec<[u8; OUT_LEN]>) {
        out.clear();
        out.resize(messages.len(), [0u8; OUT_LEN]);
        if backend == Backend::Portable {
            for (message, digest) in messages.iter().zip(out) {
                *digest = self.node(backend, message).root_digest(backend);
            }
            return;
        }
        // Messages of one chunk are finished at once. Longer ones leave a row of chaining values.
        let mut jobs = Vec::with_capacity(messages.len() * 2);
        let mut long = Vec::new();
        for (at, message) in messages.iter().enumerate() {
            if message.len() <= CHUNK_LEN {
                jobs.push(Job {
                    data: message,
                    counter: 0,
                    flags: ROOT,
                    parent: false,
                    out: at as u32,
                });
            } else if message.len() <= MANY_MAX_LEN {
                long.push(at);
            } else {
                // Long enough to fill all lanes by itself.
                out[at] = self.tree(backend, message).root_digest(backend);
            }
        }
        backend.run_jobs(&self.key, &jobs, out);
        if long.is_empty() {
            return;
        }

        jobs.clear();
        // (index of the message, its first chaining value, number of them)
        let mut rows = Vec::with_capacity(long.len());
        for &at in &long {
            rows.push((at, jobs.len(), messages[at].len().div_ceil(CHUNK_LEN)));
            for (counter, chunk) in messages[at].chunks(CHUNK_LEN).enumerate() {
                jobs.push(Job {
                    data: chunk,
                    counter: counter as u64,
                    flags: 0,
                    parent: false,
                    out: jobs.len() as u32,
                });
            }
        }
        let mut cvs = vec![[0u8; OUT_LEN]; jobs.len()];
        backend.run_jobs(&self.key, &jobs, &mut cvs);
        // Join neighbours in all rows at once until every row has one value left, its root.
        while !rows.is_empty() {
            let mut next = Vec::new();
            let mut parents = Vec::with_capacity(cvs.len() / 2);
            let mut odd = Vec::new();
            let mut made = 0;
            for &(at, first, len) in &rows {
                for pair in cvs[first..first + len - len % 2].as_chunks::<2>().0 {
                    parents.push(Job {
                        data: pair.as_flattened(),
                        counter: 0,
                        flags: if len == 2 { ROOT } else { 0 },
                        parent: true,
                        out: (made + parents.len()) as u32,
                    });
                }
                next.push((at, made + parents.len() - len / 2, len.div_ceil(2)));
                if len % 2 == 1 {
                    // An odd value at the end moves up unchanged.
                    odd.push((made + parents.len(), cvs[first + len - 1]));
                    made += 1;
                }
            }
            let mut joined = vec![[0u8; OUT_LEN]; made + parents.len()];
            backend.run_jobs(&self.key, &parents, &mut joined);
            for (at, cv) in odd {
                joined[at] = cv;
            }
            rows = next;
            rows.retain(|&(at, first, len)| {
                if len == 1 {
                    out[at] = joined[first];
                }
                len > 1
            });
            cvs = joined;
        }
    }

    /// 32-byte digest of a message that holds a secret key. The message is wiped afterwards.
    #[inline]
    pub fn hash_secret<const N: usize>(&self, msg: &mut [u8; N]) -> [u8; OUT_LEN] {
        let digest = self.hash(msg);
        wipe(msg, 0);
        digest
    }

    /// Fill `out` with as many output bytes as it holds. The first 32 equal [`Self::hash`].
    pub fn fill(&self, data: &[u8], out: &mut [u8]) {
        self.fill_with(Backend::detect(), data, out);
    }

    fn fill_with(&self, backend: Backend, data: &[u8], out: &mut [u8]) {
        self.node(backend, data).root_fill(backend, out);
    }

    #[inline(always)]
    fn node(&self, backend: Backend, data: &[u8]) -> Node {
        if data.len() <= CHUNK_LEN {
            Node::chunk(backend, &self.key, data, 0)
        } else {
            self.tree(backend, data)
        }
    }

    /// Root node of an input longer than one chunk.
    fn tree(&self, backend: Backend, data: &[u8]) -> Node {
        let mut pending = Pending::new();
        let mut groups = 0u64;
        let mut rest = data;
        while rest.len() > GROUP_CHUNKS * CHUNK_LEN {
            let (group, tail) = rest.split_at(GROUP_CHUNKS * CHUNK_LEN);
            let first = groups * GROUP_CHUNKS as u64;
            let mut cvs = reduce_group(backend, &self.key, group, first, 1);
            pending.push(backend, &self.key, cvs[0], groups);
            wipe(&mut cvs, [0u8; OUT_LEN]);
            groups += 1;
            rest = tail;
        }
        let counter = groups * GROUP_CHUNKS as u64;
        let last = if rest.len() <= CHUNK_LEN {
            Node::chunk(backend, &self.key, rest, counter)
        } else {
            let mut cvs = reduce_group(backend, &self.key, rest, counter, 2);
            let node = Node::parent(&self.key, &cvs[0], &cvs[1]);
            wipe(&mut cvs, [0u8; OUT_LEN]);
            node
        };
        pending.finish(backend, &self.key, last)
    }
}

/// AVX-512F and AVX2 versions of the compression function, one input per 32-bit lane.
#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::{BLOCK_LEN, Block, CHUNK_END, CHUNK_START, Cv, IV, Lanes, MAX_LANES, Node, ROOT};
    use core::arch::x86_64::*;

    /// Seven rounds over the state `$v` and message `$m`, using the given lane operations.
    macro_rules! permute_lanes {
        ($v:ident, $m:ident, $add:expr, $xor:expr, $r16:expr, $r12:expr, $r8:expr, $r7:expr) => {
            macro_rules! g {
                ($a:literal, $b:literal, $c:literal, $d:literal, $x:expr, $y:expr) => {
                    $v[$a] = $add($add($v[$a], $x), $v[$b]);
                    $v[$d] = $r16($xor($v[$d], $v[$a]));
                    $v[$c] = $add($v[$c], $v[$d]);
                    $v[$b] = $r12($xor($v[$b], $v[$c]));
                    $v[$a] = $add($add($v[$a], $y), $v[$b]);
                    $v[$d] = $r8($xor($v[$d], $v[$a]));
                    $v[$c] = $add($v[$c], $v[$d]);
                    $v[$b] = $r7($xor($v[$b], $v[$c]));
                };
            }
            macro_rules! round {
                ($a:literal, $b:literal, $c:literal, $d:literal, $e:literal, $f:literal,
                             $g:literal, $h:literal, $i:literal, $j:literal, $k:literal, $l:literal,
                             $n:literal, $o:literal, $p:literal, $q:literal) => {
                    g!(0, 4, 8, 12, $m[$a], $m[$b]);
                    g!(1, 5, 9, 13, $m[$c], $m[$d]);
                    g!(2, 6, 10, 14, $m[$e], $m[$f]);
                    g!(3, 7, 11, 15, $m[$g], $m[$h]);
                    g!(0, 5, 10, 15, $m[$i], $m[$j]);
                    g!(1, 6, 11, 12, $m[$k], $m[$l]);
                    g!(2, 7, 8, 13, $m[$n], $m[$o]);
                    g!(3, 4, 9, 14, $m[$p], $m[$q]);
                };
            }
            seven_rounds!(round);
        };
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn load512(bytes: &Block) -> __m512i {
        // SAFETY: `bytes` is 64 readable bytes and the load has no alignment requirement.
        unsafe { _mm512_loadu_si512(bytes.as_ptr().cast()) }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn load256(bytes: &Cv) -> __m256i {
        // SAFETY: `bytes` is 32 readable bytes and the load has no alignment requirement.
        unsafe { _mm256_loadu_si256(bytes.as_ptr().cast()) }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn store256(bytes: &mut Cv, v: __m256i) {
        // SAFETY: `bytes` is 32 writable bytes and the store has no alignment requirement.
        unsafe { _mm256_storeu_si256(bytes.as_mut_ptr().cast(), v) }
    }

    /// Low and high 32-bit halves of the counters `first .. first + 16` as little-endian bytes.
    fn counters(first: Option<u64>) -> (Block, Block) {
        let (mut lo, mut hi) = ([0u8; BLOCK_LEN], [0u8; BLOCK_LEN]);
        if let Some(first) = first {
            let halves = lo.as_chunks_mut::<4>().0.iter_mut();
            for (i, (lo, hi)) in halves.zip(hi.as_chunks_mut::<4>().0).enumerate() {
                let counter = first + i as u64;
                *lo = (counter as u32).to_le_bytes();
                *hi = ((counter >> 32) as u32).to_le_bytes();
            }
        }
        (lo, hi)
    }

    fn flags_of(block: usize, blocks: usize, first_chunk: Option<u64>, flags: u32) -> u32 {
        if first_chunk.is_none() {
            return flags;
        }
        let start = if block == 0 { CHUNK_START } else { 0 };
        let end = if block + 1 == blocks { CHUNK_END } else { 0 };
        flags | start | end
    }

    /// Turn 16 rows of 16 words into 16 columns.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn transpose16(r: [__m512i; MAX_LANES]) -> [__m512i; MAX_LANES] {
        let mut u = r;
        for i in [0, 4, 8, 12] {
            let a = _mm512_unpacklo_epi32(r[i], r[i + 1]);
            let b = _mm512_unpackhi_epi32(r[i], r[i + 1]);
            let c = _mm512_unpacklo_epi32(r[i + 2], r[i + 3]);
            let d = _mm512_unpackhi_epi32(r[i + 2], r[i + 3]);
            u[i] = _mm512_unpacklo_epi64(a, c);
            u[i + 1] = _mm512_unpackhi_epi64(a, c);
            u[i + 2] = _mm512_unpacklo_epi64(b, d);
            u[i + 3] = _mm512_unpackhi_epi64(b, d);
        }
        let mut out = r;
        for w in 0..4 {
            let p = _mm512_shuffle_i32x4::<0x88>(u[w], u[4 + w]);
            let q = _mm512_shuffle_i32x4::<0x88>(u[8 + w], u[12 + w]);
            let s = _mm512_shuffle_i32x4::<0xDD>(u[w], u[4 + w]);
            let t = _mm512_shuffle_i32x4::<0xDD>(u[8 + w], u[12 + w]);
            out[w] = _mm512_shuffle_i32x4::<0x88>(p, q);
            out[4 + w] = _mm512_shuffle_i32x4::<0x88>(s, t);
            out[8 + w] = _mm512_shuffle_i32x4::<0xDD>(p, q);
            out[12 + w] = _mm512_shuffle_i32x4::<0xDD>(s, t);
        }
        out
    }

    /// Turn 8 rows of 8 words into 8 columns.
    #[inline]
    #[target_feature(enable = "avx2")]
    fn transpose8(r: [__m256i; 8]) -> [__m256i; 8] {
        let mut u = r;
        for i in [0, 4] {
            let a = _mm256_unpacklo_epi32(r[i], r[i + 1]);
            let b = _mm256_unpackhi_epi32(r[i], r[i + 1]);
            let c = _mm256_unpacklo_epi32(r[i + 2], r[i + 3]);
            let d = _mm256_unpackhi_epi32(r[i + 2], r[i + 3]);
            u[i] = _mm256_unpacklo_epi64(a, c);
            u[i + 1] = _mm256_unpackhi_epi64(a, c);
            u[i + 2] = _mm256_unpacklo_epi64(b, d);
            u[i + 3] = _mm256_unpackhi_epi64(b, d);
        }
        let mut out = r;
        for w in 0..4 {
            out[w] = _mm256_permute2x128_si256::<0x20>(u[w], u[4 + w]);
            out[4 + w] = _mm256_permute2x128_si256::<0x31>(u[w], u[4 + w]);
        }
        out
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn set512(word: u32) -> __m512i {
        _mm512_set1_epi32(word as i32)
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn set256(word: u32) -> __m256i {
        _mm256_set1_epi32(word as i32)
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn ror256<const RIGHT: i32, const LEFT: i32>(x: __m256i) -> __m256i {
        _mm256_or_si256(_mm256_srli_epi32::<RIGHT>(x), _mm256_slli_epi32::<LEFT>(x))
    }

    /// Rotate every word right by 16 bits.
    #[inline]
    #[target_feature(enable = "avx2")]
    fn ror256_16(x: __m256i) -> __m256i {
        let order = _mm_set_epi8(13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2);
        _mm256_shuffle_epi8(x, _mm256_broadcastsi128_si256(order))
    }

    /// Rotate every word right by 8 bits.
    #[inline]
    #[target_feature(enable = "avx2")]
    fn ror256_8(x: __m256i) -> __m256i {
        let order = _mm_set_epi8(12, 15, 14, 13, 8, 11, 10, 9, 4, 7, 6, 5, 0, 3, 2, 1);
        _mm256_shuffle_epi8(x, _mm256_broadcastsi128_si256(order))
    }

    /// Compress one block in each lane and give the state before the final XOR. A macro, because
    /// the compiler would not inline a function this large.
    macro_rules! compress_lanes {
        ($set:ident, $h:ident, $m:expr, $counter:ident, $len:expr, $flags:expr,
         $add:expr, $xor:expr, $r16:expr, $r12:expr, $r8:expr, $r7:expr) => {{
            let m = $m;
            let iv = |i: usize| $set(IV[i]);
            let mut v = [
                $h[0],
                $h[1],
                $h[2],
                $h[3],
                $h[4],
                $h[5],
                $h[6],
                $h[7],
                iv(0),
                iv(1),
                iv(2),
                iv(3),
                $counter.0,
                $counter.1,
                $len,
                $flags,
            ];
            permute_lanes!(v, m, $add, $xor, $r16, $r12, $r8, $r7);
            v
        }};
    }

    macro_rules! compress16 {
        ($h:ident, $m:expr, $counter:ident, $len:expr, $flags:expr) => {
            compress_lanes!(
                set512,
                $h,
                $m,
                $counter,
                $len,
                $flags,
                _mm512_add_epi32,
                _mm512_xor_si512,
                _mm512_ror_epi32::<16>,
                _mm512_ror_epi32::<12>,
                _mm512_ror_epi32::<8>,
                _mm512_ror_epi32::<7>
            )
        };
    }

    macro_rules! compress8 {
        ($h:ident, $m:expr, $counter:ident, $len:expr, $flags:expr) => {
            compress_lanes!(
                set256,
                $h,
                $m,
                $counter,
                $len,
                $flags,
                _mm256_add_epi32,
                _mm256_xor_si256,
                ror256_16,
                ror256::<12, 20>,
                ror256_8,
                ror256::<7, 25>
            )
        };
    }

    /// Compress one block held as four rows of four words.
    ///
    /// Only 128-bit registers are used on purpose. On many Intel CPUs a single 512-bit instruction
    /// takes a vector port away from everything around it, which made this a third slower.
    macro_rules! compress_rows {
        ($cv:ident, $block:ident, $counter:ident, $len:ident, $flags:ident,
         $r16:expr, $r12:expr, $r8:expr, $r7:expr) => {{
            let (cv_low, cv_high) = $cv.split_at(4);
            let (cv_a, cv_b) = (load128(cv_low), load128(cv_high));
            let (mut a, mut b) = (cv_a, cv_b);
            let mut c = load128(&IV[..4]);
            let mut d = _mm_set_epi32(
                $flags as i32,
                $len as i32,
                ($counter >> 32) as i32,
                $counter as i32,
            );
            macro_rules! half {
                ($m:expr, $rd:expr, $rb:expr) => {
                    a = _mm_add_epi32(_mm_add_epi32(a, $m), b);
                    d = $rd(_mm_xor_si128(d, a));
                    c = _mm_add_epi32(c, d);
                    b = $rb(_mm_xor_si128(b, c));
                };
            }
            macro_rules! round {
                ($m:expr) => {
                    half!($m[0], $r16, $r12);
                    half!($m[1], $r8, $r7);
                    // Line the diagonals up under `b`, which is the last value to be ready.
                    a = _mm_shuffle_epi32::<0x93>(a);
                    d = _mm_shuffle_epi32::<0x4E>(d);
                    c = _mm_shuffle_epi32::<0x39>(c);
                    half!($m[2], $r16, $r12);
                    half!($m[3], $r8, $r7);
                    a = _mm_shuffle_epi32::<0x39>(a);
                    d = _mm_shuffle_epi32::<0x4E>(d);
                    c = _mm_shuffle_epi32::<0x93>(c);
                };
            }
            let mut m = first_words($block);
            round!(m);
            for _ in 1..7 {
                m = next_words(m);
                round!(m);
            }
            let mut out = [0u32; 16];
            let rows = [
                _mm_xor_si128(a, c),
                _mm_xor_si128(b, d),
                _mm_xor_si128(c, cv_a),
                _mm_xor_si128(d, cv_b),
            ];
            for (words, row) in out.as_chunks_mut::<4>().0.iter_mut().zip(rows) {
                // SAFETY: `words` is 16 writable bytes and the store has no alignment requirement.
                unsafe { _mm_storeu_si128(words.as_mut_ptr().cast(), row) };
            }
            out
        }};
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn load128(words: &[u32]) -> __m128i {
        assert!(words.len() == 4);
        // SAFETY: `words` is 16 readable bytes and the load has no alignment requirement.
        unsafe { _mm_loadu_si128(words.as_ptr().cast()) }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn pick<const ORDER: i32>(a: __m128i, b: __m128i) -> __m128i {
        _mm_castps_si128(_mm_shuffle_ps::<ORDER>(
            _mm_castsi128_ps(a),
            _mm_castsi128_ps(b),
        ))
    }

    /// Message rows of the first round: first and second words of the four column mixes, then of
    /// the four diagonal mixes, which run one lane further along.
    #[inline]
    #[target_feature(enable = "avx2")]
    fn first_words(block: &[u32; 16]) -> [__m128i; 4] {
        let (left, right) = block.split_at(8);
        let (w0, w1) = (load128(&left[..4]), load128(&left[4..]));
        let (w2, w3) = (load128(&right[..4]), load128(&right[4..]));
        [
            pick::<0x88>(w0, w1),
            pick::<0xDD>(w0, w1),
            _mm_shuffle_epi32::<0x93>(pick::<0x88>(w2, w3)),
            _mm_shuffle_epi32::<0x93>(pick::<0xDD>(w2, w3)),
        ]
    }

    /// Message rows of the next round, taken from the rows of the round before.
    #[inline]
    #[target_feature(enable = "avx2")]
    fn next_words([x, y, z, w]: [__m128i; 4]) -> [__m128i; 4] {
        let low = _mm_unpacklo_epi64(w, y);
        let high = _mm_unpackhi_epi32(y, w);
        [
            _mm_shuffle_epi32::<0x39>(pick::<0xD6>(x, y)),
            _mm_blend_epi32::<0b1010>(_mm_shuffle_epi32::<0x0F>(x), pick::<0xFA>(z, w)),
            _mm_shuffle_epi32::<0x78>(_mm_blend_epi32::<0b1000>(low, z)),
            _mm_shuffle_epi32::<0x1E>(_mm_unpacklo_epi32(z, high)),
        ]
    }

    /// Compress one block on a CPU with AVX-512VL, which can rotate words directly.
    #[target_feature(enable = "avx512f,avx512vl")]
    pub(super) fn compress_avx512(
        cv: &[u32; 8],
        block: &[u32; 16],
        counter: u64,
        len: u32,
        flags: u32,
    ) -> [u32; 16] {
        compress_rows!(
            cv,
            block,
            counter,
            len,
            flags,
            _mm_ror_epi32::<16>,
            _mm_ror_epi32::<12>,
            _mm_ror_epi32::<8>,
            _mm_ror_epi32::<7>
        )
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn ror128<const RIGHT: i32, const LEFT: i32>(x: __m128i) -> __m128i {
        _mm_or_si128(_mm_srli_epi32::<RIGHT>(x), _mm_slli_epi32::<LEFT>(x))
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn ror128_16(x: __m128i) -> __m128i {
        let order = _mm_set_epi8(13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2);
        _mm_shuffle_epi8(x, order)
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn ror128_8(x: __m128i) -> __m128i {
        let order = _mm_set_epi8(12, 15, 14, 13, 8, 11, 10, 9, 4, 7, 6, 5, 0, 3, 2, 1);
        _mm_shuffle_epi8(x, order)
    }

    /// Compress one block on a CPU with AVX2.
    #[target_feature(enable = "avx2")]
    pub(super) fn compress_avx2(
        cv: &[u32; 8],
        block: &[u32; 16],
        counter: u64,
        len: u32,
        flags: u32,
    ) -> [u32; 16] {
        compress_rows!(
            cv,
            block,
            counter,
            len,
            flags,
            ror128_16,
            ror128::<12, 20>,
            ror128_8,
            ror128::<7, 25>
        )
    }

    /// Hash 16 equally long inputs.
    #[target_feature(enable = "avx512f")]
    pub(super) fn hash16(
        key: &[u32; 8],
        lanes: &[&[Block]; 16],
        first_chunk: Option<u64>,
        flags: u32,
        out: &mut [Cv; 16],
    ) {
        let (lo, hi) = counters(first_chunk);
        let counter = (load512(&lo), load512(&hi));
        let mut h = [set512(0); 8];
        for (h, word) in h.iter_mut().zip(key) {
            *h = set512(*word);
        }
        let blocks = lanes[0].len();
        for block in 0..blocks {
            let mut rows = [set512(0); 16];
            for (row, lane) in rows.iter_mut().zip(lanes) {
                *row = load512(&lane[block]);
            }
            let flags = flags_of(block, blocks, first_chunk, flags);
            let len = set512(BLOCK_LEN as u32);
            let v = compress16!(h, transpose16(rows), counter, len, set512(flags));
            for i in 0..8 {
                h[i] = _mm512_xor_si512(v[i], v[i + 8]);
            }
        }
        store_cvs16(h, out);
    }

    /// Hash 8 equally long inputs.
    #[target_feature(enable = "avx2")]
    pub(super) fn hash8(
        key: &[u32; 8],
        lanes: &[&[Block]; 8],
        first_chunk: Option<u64>,
        flags: u32,
        out: &mut [Cv; 8],
    ) {
        let (lo, hi) = counters(first_chunk);
        let counter = (low_half(&lo), low_half(&hi));
        let mut h = [set256(0); 8];
        for (h, word) in h.iter_mut().zip(key) {
            *h = set256(*word);
        }
        let blocks = lanes[0].len();
        for block in 0..blocks {
            let mut left = [set256(0); 8];
            let mut right = left;
            for i in 0..8 {
                (left[i], right[i]) = load_halves(&lanes[i][block]);
            }
            let m = join(transpose8(left), transpose8(right));
            let flags = flags_of(block, blocks, first_chunk, flags);
            let v = compress8!(h, m, counter, set256(BLOCK_LEN as u32), set256(flags));
            for i in 0..8 {
                h[i] = _mm256_xor_si256(v[i], v[i + 8]);
            }
        }
        for (cv, row) in out.iter_mut().zip(transpose8(h)) {
            store256(cv, row);
        }
    }

    /// Compress the blocks of 16 unrelated lanes.
    #[target_feature(enable = "avx512f")]
    pub(super) fn step16(key: &[u32; 8], lanes: &mut Lanes<'_, 16>) {
        // SAFETY: the row is 64 readable bytes and the load has no alignment requirement.
        let load = |row: &[u32; 16]| unsafe { _mm512_loadu_si512(row.as_ptr().cast()) };
        let fresh = load(&lanes.fresh);
        let fresh = _mm512_test_epi32_mask(fresh, fresh);
        let mut h = [set512(0); 8];
        for ((h, row), word) in h.iter_mut().zip(&lanes.cv).zip(key) {
            *h = _mm512_mask_set1_epi32(load(row), fresh, *word as i32);
        }
        let counter = (load(&lanes.tail[0]), load(&lanes.tail[1]));
        let (len, mut flags) = (load(&lanes.tail[2]), load(&lanes.tail[3]));
        for block in 0..lanes.blocks[0].len() {
            let mut rows = [set512(0); 16];
            for (row, blocks) in rows.iter_mut().zip(&lanes.blocks) {
                *row = load512(&blocks[block]);
            }
            let v = compress16!(h, transpose16(rows), counter, len, flags);
            for i in 0..8 {
                h[i] = _mm512_xor_si512(v[i], v[i + 8]);
            }
            flags = _mm512_andnot_si512(set512(CHUNK_START), flags);
        }
        for (row, h) in lanes.cv.iter_mut().zip(h) {
            // SAFETY: the row is 64 writable bytes and the store has no alignment requirement.
            unsafe { _mm512_storeu_si512(row.as_mut_ptr().cast(), h) };
        }
        store_cvs16(h, &mut lanes.done);
    }

    /// Write the chaining values of 16 lanes one after the other.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn store_cvs16(h: [__m512i; 8], out: &mut [Cv; 16]) {
        let mut low = [set256(0); 8];
        let mut high = low;
        for i in 0..8 {
            low[i] = _mm512_castsi512_si256(h[i]);
            high[i] = _mm512_extracti64x4_epi64::<1>(h[i]);
        }
        let (out_low, out_high) = out.split_at_mut(8);
        for (cv, row) in out_low.iter_mut().zip(transpose8(low)) {
            store256(cv, row);
        }
        for (cv, row) in out_high.iter_mut().zip(transpose8(high)) {
            store256(cv, row);
        }
    }

    /// Compress the blocks of 8 unrelated lanes.
    #[target_feature(enable = "avx2")]
    pub(super) fn step8(key: &[u32; 8], lanes: &mut Lanes<'_, 8>) {
        // SAFETY: the row is 32 readable bytes and the load has no alignment requirement.
        let load = |row: &[u32; 8]| unsafe { _mm256_loadu_si256(row.as_ptr().cast()) };
        let fresh = load(&lanes.fresh);
        let mut h = [set256(0); 8];
        for ((h, row), word) in h.iter_mut().zip(&lanes.cv).zip(key) {
            *h = _mm256_blendv_epi8(load(row), set256(*word), fresh);
        }
        let counter = (load(&lanes.tail[0]), load(&lanes.tail[1]));
        let (len, mut flags) = (load(&lanes.tail[2]), load(&lanes.tail[3]));
        for block in 0..lanes.blocks[0].len() {
            let mut left = [set256(0); 8];
            let mut right = left;
            for i in 0..8 {
                (left[i], right[i]) = load_halves(&lanes.blocks[i][block]);
            }
            let m = join(transpose8(left), transpose8(right));
            let v = compress8!(h, m, counter, len, flags);
            for i in 0..8 {
                h[i] = _mm256_xor_si256(v[i], v[i + 8]);
            }
            flags = _mm256_andnot_si256(set256(CHUNK_START), flags);
        }
        for (row, h) in lanes.cv.iter_mut().zip(h) {
            // SAFETY: the row is 32 writable bytes and the store has no alignment requirement.
            unsafe { _mm256_storeu_si256(row.as_mut_ptr().cast(), h) };
        }
        for (cv, row) in lanes.done.iter_mut().zip(transpose8(h)) {
            store256(cv, row);
        }
    }

    /// Root output blocks `first .. first + 16` of `node`.
    #[target_feature(enable = "avx512f")]
    pub(super) fn root16(node: &Node, first: u64, out: &mut [Block; 16]) {
        let (lo, hi) = counters(Some(first));
        let counter = (load512(&lo), load512(&hi));
        let mut h = [set512(0); 8];
        for (h, word) in h.iter_mut().zip(&node.cv) {
            *h = set512(*word);
        }
        let mut m = [set512(0); 16];
        for (m, word) in m.iter_mut().zip(&node.block) {
            *m = set512(*word);
        }
        let mut v = compress16!(h, m, counter, set512(node.len), set512(node.flags | ROOT));
        for i in 0..8 {
            v[i] = _mm512_xor_si512(v[i], v[i + 8]);
            v[i + 8] = _mm512_xor_si512(v[i + 8], h[i]);
        }
        for (block, row) in out.iter_mut().zip(transpose16(v)) {
            // SAFETY: `block` is 64 writable bytes and the store has no alignment requirement.
            unsafe { _mm512_storeu_si512(block.as_mut_ptr().cast(), row) };
        }
    }

    /// Root output blocks `first .. first + 8` of `node`.
    #[target_feature(enable = "avx2")]
    pub(super) fn root8(node: &Node, first: u64, out: &mut [Block; 8]) {
        let (lo, hi) = counters(Some(first));
        let counter = (low_half(&lo), low_half(&hi));
        let mut h = [set256(0); 8];
        for (h, word) in h.iter_mut().zip(&node.cv) {
            *h = set256(*word);
        }
        let mut m = [set256(0); 16];
        for (m, word) in m.iter_mut().zip(&node.block) {
            *m = set256(*word);
        }
        let v = compress8!(h, m, counter, set256(node.len), set256(node.flags | ROOT));
        let mut left = [set256(0); 8];
        let mut right = left;
        for i in 0..8 {
            left[i] = _mm256_xor_si256(v[i], v[i + 8]);
            right[i] = _mm256_xor_si256(v[i + 8], h[i]);
        }
        let rows = transpose8(left).into_iter().zip(transpose8(right));
        for (block, (left, right)) in out.iter_mut().zip(rows) {
            if let [a, b] = block.as_chunks_mut::<32>().0 {
                store256(a, left);
                store256(b, right);
            }
        }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn load_halves(block: &Block) -> (__m256i, __m256i) {
        match block.as_chunks::<32>().0 {
            [a, b] => (load256(a), load256(b)),
            _ => unreachable!("a block is two 32-byte halves"),
        }
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn low_half(block: &Block) -> __m256i {
        load_halves(block).0
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn join(a: [__m256i; 8], b: [__m256i; 8]) -> [__m256i; 16] {
        let mut out = [a[0]; 16];
        out[..8].copy_from_slice(&a);
        out[8..].copy_from_slice(&b);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const OFFICIAL: Domain = Domain::new("BLAKE3 2019-12-27 16:29:52 test vectors context");

    /// Context and input bytes of the official BLAKE3 test vectors, with the `derive_key` output of
    /// the official `blake3` crate 1.8.5.
    const VECTORS: &[(usize, &str)] = &[
        (
            0,
            "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d",
        ),
        (
            1,
            "b3e2e340a117a499c6cf2398a19ee0d29cca2bb7404c73063382693bf66cb06c",
        ),
        (
            63,
            "b6451e30b953c206e34644c6803724e9d2725e0893039cfc49584f991f451af3",
        ),
        (
            64,
            "a5c4a7053fa86b64746d4bb688d06ad1f02a18fce9afd3e818fefaa7126bf73e",
        ),
        (
            65,
            "51fd05c3c1cfbc8ed67d139ad76f5cf8236cd2acd26627a30c104dfd9d3ff8a8",
        ),
        (
            127,
            "c91c090ceee3a3ac81902da31838012625bbcd73fcb92e7d7e56f78deba4f0c3",
        ),
        (
            128,
            "81720f34452f58a0120a58b6b4608384b5c51d11f39ce97161a0c0e442ca0225",
        ),
        (
            129,
            "938d2d4435be30eafdbb2b7031f7857c98b04881227391dc40db3c7b21f41fc1",
        ),
        (
            1023,
            "74a16c1c3d44368a86e1ca6df64be6a2f64cce8f09220787450722d85725dea5",
        ),
        (
            1024,
            "7356cd7720d5b66b6d0697eb3177d9f8d73a4a5c5e968896eb6a689684302706",
        ),
        (
            1025,
            "effaa245f065fbf82ac186839a249707c3bddf6d3fdda22d1b95a3c970379bcb",
        ),
        (
            2048,
            "7b2945cb4fef70885cc5d78a87bf6f6207dd901ff239201351ffac04e1088a23",
        ),
        (
            2049,
            "2ea477c5515cc3dd606512ee72bb3e0e758cfae7232826f35fb98ca1bcbdf273",
        ),
        (
            3072,
            "050df97f8c2ead654d9bb3ab8c9178edcd902a32f8495949feadcc1e0480c46b",
        ),
        (
            4097,
            "aca51029626b55fda7117b42a7c211f8c6e9ba4fe5b7a8ca922f34299500ead8",
        ),
        (
            8193,
            "af1e0346e389b17c23200270a64aa4e1ead98c61695d917de7d5b00491c9b0f1",
        ),
        (
            16384,
            "160e18b5878cd0df1c3af85eb25a0db5344d43a6fbd7a8ef4ed98d0714c3f7e1",
        ),
        (
            31744,
            "39772aef80e0ebe60596361e45b061e8f417429d529171b6764468c22928e28e",
        ),
        (
            65536,
            "18a76cadb7e87ef4ed8faa11a9f79a0561dfc2b49e00d2c654405f479bcf34c8",
        ),
        (
            65537,
            "a3c91edd6f41668e7e0b1a54326b3f03b7a3172aeef7eb7492f6d771d3536934",
        ),
        (
            102400,
            "4652cff7a3f385a6103b5c260fc1593e13c778dbe608efb092fe7ee69df6e9c6",
        ),
    ];

    fn official_input(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i % 251) as u8).collect()
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn backends() -> Vec<Backend> {
        let mut found = vec![Backend::Portable];
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx2") {
                found.push(Backend::Avx2);
            }
            if Backend::detect() == Backend::Avx512 {
                found.push(Backend::Avx512);
            }
        }
        found
    }

    #[test]
    fn official_vectors_on_every_backend() {
        for &(len, want) in VECTORS {
            let data = official_input(len);
            assert_eq!(hex(&OFFICIAL.hash(&data)), want, "{len} bytes");
            for backend in backends() {
                let mut out = [0u8; OUT_LEN];
                OFFICIAL.fill_with(backend, &data, &mut out);
                assert_eq!(hex(&out), want, "{len} bytes with {backend:?}");
            }
        }
        let want = "b3e2e340a117a499c6cf2398a19ee0d29cca2bb7404c73063382693bf66cb06c5827b91bf889b6\
             b97c5477f535361caefca0b5d8c4746441c57617111933158950670f9aa8a05d791daae10ac683\
             cbef8faf897c84e6114a59d2173c3f417023a35d6983f2c7dfa57e7fc559ad751dbfb9ffab39c2\
             ef8c4aafebc9ae973a64f0c76551";
        let mut out = [0u8; 131];
        OFFICIAL.fill(&official_input(1), &mut out);
        assert_eq!(hex(&out), want);
    }

    #[test]
    fn backends_agree_around_every_size_boundary() {
        let data = official_input(200 * CHUNK_LEN);
        let mut lens: Vec<usize> = (0..=2 * BLOCK_LEN + 1).collect();
        for chunks in [
            1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 33, 63, 64, 65, 127, 128, 129, 192, 199,
        ] {
            lens.extend([
                chunks * CHUNK_LEN - 1,
                chunks * CHUNK_LEN,
                chunks * CHUNK_LEN + 1,
            ]);
        }
        for len in lens {
            // Output lengths cover one block, a few blocks, and more than sixteen.
            for out_len in [1, 32, 64, 65, 128, 129, 1024, 1100, 2176] {
                let mut want = vec![0u8; out_len];
                OFFICIAL.fill_with(Backend::Portable, &data[..len], &mut want);
                for backend in backends() {
                    let mut out = vec![0u8; out_len];
                    OFFICIAL.fill_with(backend, &data[..len], &mut out);
                    assert_eq!(out, want, "{len} bytes in, {out_len} out, {backend:?}");
                }
            }
        }
    }

    #[test]
    fn many_messages_at_once_match_one_at_a_time() {
        let data = official_input(80 * CHUNK_LEN);
        let edges = (0..=130).chain([1023, 1024, 1025, 2048, 2049, 3072, 5000, 6176, 32_767]);
        let mut lens: Vec<usize> = edges.chain([32_768, 32_769, 70_000]).collect();
        let mut state = 7u64;
        for _ in 0..300 {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            lens.push((state >> 33) as usize % [90, 1100, 9000, 40_000][state as usize >> 5 & 3]);
        }
        for backend in backends() {
            let mut out = Vec::new();
            // Fewer messages than lanes, exactly as many, and a long mix in both orders.
            for count in [0, 1, 7, 8, 15, 16, 17, lens.len()] {
                let forward = lens[lens.len() - count..]
                    .iter()
                    .map(|&len| &data[len % 97..][..len]);
                let messages: Vec<&[u8]> = forward.collect();
                for messages in [messages.clone(), messages.into_iter().rev().collect()] {
                    OFFICIAL.hash_many_with(backend, &messages, &mut out);
                    assert_eq!(out.len(), messages.len());
                    for (message, digest) in messages.iter().zip(&out) {
                        assert_eq!(*digest, OFFICIAL.hash(message), "{} bytes", message.len());
                    }
                }
            }
        }
        for &(len, want) in VECTORS {
            let message = official_input(len);
            let mut out = Vec::new();
            OFFICIAL.hash_many(&[&message, b"other", &message], &mut out);
            assert_eq!((hex(&out[0]).as_str(), hex(&out[2]).as_str()), (want, want));
        }
    }

    #[test]
    fn long_output_starts_with_the_digest() {
        for len in [0, 40, 64, 1024, 5000] {
            let data = official_input(len);
            let mut long = [0u8; 2176];
            OFFICIAL.fill(&data, &mut long);
            assert_eq!(long[..OUT_LEN], OFFICIAL.hash(&data));
        }
    }

    #[test]
    fn domains_lengths_and_single_bits_change_the_digest() {
        const A: Domain = Domain::new("VRNM test domain A");
        const B: Domain = Domain::new("VRNM test domain B");
        assert_ne!(A.hash(b"same"), B.hash(b"same"));
        assert_ne!(A.hash(b"same"), crate::keccak::sha3_256(b"same"));
        assert_ne!(A.hash(b""), A.hash(&[0]));
        assert_ne!(A.hash(&[0; 64]), A.hash(&[0; 65]));
        let base = official_input(3000);
        let digest = A.hash(&base);
        for at in [0, 63, 64, 1023, 1024, 2047, 2048, 2999] {
            let mut flipped = base.clone();
            flipped[at] ^= 1;
            assert_ne!(A.hash(&flipped), digest, "byte {at}");
        }
    }
}
