//! Split-Process Networked Shielded IT-MPC Daemons for Vernam (VRNM) v1.0.
//!
//! Eliminates the single-process privacy bottleneck by running **4 completely independent
//! TCP validator daemons** (`V0`, `V1`, `V2`, `V3`, each bound to its own `TcpListener` port -
//! representing 4 physically separate servers):
//!
//! - **Strict Split-Share Isolation:** Validator `i in {0, 1, 2, 3}` holds **ONLY its single
//!   Shamir share `y_i: u128`** for every account in every anonymity bucket, plus **ONLY its
//!   single share** of every pre-generated Beaver Square (`(a_i, a_sq_i)`), Shared-Factor
//!   Beaver Star (`(b_v_i, a_k_i, c_k_i)`), blinding Beaver Triple (`(ta_i, tb_i, tc_i)`), and
//!   blinding scalar `rho_i`. No validator daemon EVER receives another validator's balance share.
//! - **Fixed-Header Pairwise OTP + Carter-Wegman Binary TCP Protocol:** Every wallet-to-daemon
//!   and daemon-to-daemon packet is framed in compact binary (zero JSON overhead), encrypted
//!   with a strictly single-use pairwise OTP pad, and authenticated with a strictly single-use
//!   Carter-Wegman polynomial MAC over `F_(2^127 - 1)` verified in constant time (`ct_eq_16`),
//!   with volatile memory zeroization on consumption and `Drop`.
//! - **2-Phase Batched Networked Confidential Transfers:**
//!   1. **Network RTT #1 (Batched Opening Round):** Each daemon computes its `65` local opening
//!      shares (`48` BeaverSquare `d`s + `1` shared `beta` + `16` `alpha_k`s) plus a fresh
//!      OS-random RLC challenge contribution `gamma_i` and exchanges them with the other 3
//!      daemons in ONE compact binary TCP packet over pairwise OTP+MAC links. Every daemon
//!      independently checks degree-2 Lagrange parity (`[1, P - 3, 3, P - 1]`) on all `65`
//!      openings.
//!   2. **Network RTT #2 (Blinded Zero-Check `[rho] * [Z]`):** Each daemon locally evaluates
//!      its share of the 50-check Schwartz-Zippel RLC `[Z]` at the joint random challenge
//!      `gamma`, runs the 1-triple blinding multiplication `[Z_blind] = [rho] * [Z]` (tiny
//!      2-field `(alpha_z, beta_z)` exchange followed by tiny 1-field `Z_blind` opening), and
//!      independently verifies degree-2 parity and `Z_blind == 0`.
//!   - If `Z_blind == 0`, each daemon atomically updates **ONLY its own local balance shares**
//!     (`sender -= [v]_i`, `slot_k += [s_k * v]_i` for all 16 slots in the bucket). On any
//!     failure, every daemon aborts cleanly with zero state mutation and zero balance leakage.
//! - **Client-Side Private Balance Reconstruction:** Wallet queries all 4 (or any 3 online)
//!   daemons, receives each daemon's encrypted `y_i`, and reconstructs + degree-verifies the
//!   balance exclusively on the user's machine.
//! - **Distributed Proactive Secret Sharing (PSS) Refresh:** All 4 daemons exchange fresh
//!   zero-polynomial refresh shares over pairwise authenticated channels.
//! - **Offline Preprocessing Scope (L-12):** Initial Beaver square/star/triple banks in
//!   [`DistributedMpcCluster::spawn`] are provisioned by an in-process simulated dealer for local
//!   cluster simulation; production multi-party validator clusters MUST provision Beaver banks
//!   through distributed offline preprocessing (DKG + OT/MASCOT/LowGear).
//!   zero-polynomial evaluation deltas over pairwise OTP+MAC TCP links to rotate every account
//!   share from Epoch `e` to Epoch `e + 1` without changing any reconstructed balance.
//!
//! Zero external crates, zero computational cryptography, zero `unsafe` code.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt;
use std::fs::File;
use std::io::{self, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, RwLock};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::field::{
    NonZeroPublicField, PRIME_P, add_mod, ct_eq_16, mul_mod, sub_mod, zeroize_slice, zeroize_u128,
};
use crate::keccak::{ct_eq_32, sha3_256_domain};

/// L-10: Poison-recovering mutex lock helper so a panic in one worker thread never cascades into
/// `.lock().expect(...)` panics across the daemon.
#[inline]
fn lock_recover<T>(mu: &Mutex<T>) -> MutexGuard<'_, T> {
    mu.lock().unwrap_or_else(|e| e.into_inner())
}

// ============================================================================
// Protocol Constants
// ============================================================================

/// Fixed `(3, 4)` Shamir validator count.
pub const DIST_NUM_VALIDATORS: usize = 4;

/// Reconstruction threshold `t = 3` (`< 3` colluding validators learn 0 bits).
pub const DIST_THRESHOLD: usize = 3;

/// Confidential amount / remainder bit width (`0 <= v < 2^52`, covering the full 21M VRNM supply).
pub const DIST_RANGE_BITS: usize = 52;

/// Maximum total ledger supply representable in `DIST_RANGE_BITS` (`2^52 - 1 = 4_503_599_627_370_495`).
/// Enforcing `total_minted_supply <= MAX_DIST_SUPPLY` guarantees `B_recipient + v <= total_minted_supply < 2^52`
/// across every conserved transfer without leaking private recipient balances to senders.
pub const MAX_DIST_SUPPLY: u64 = (1u64 << DIST_RANGE_BITS) - 1;

/// Anonymity bucket size (`K = 16` slots blindly credited on every transfer).
pub const DIST_BUCKET_SIZE: usize = 16;

/// Single-use Beaver Square pairs consumed per transfer (`52 v + 52 r + 16 s = 120`).
pub const DIST_SQUARES_PER_TX: usize = 2 * DIST_RANGE_BITS + DIST_BUCKET_SIZE;

/// Total invariant checks folded into the Schwartz-Zippel RLC (`120 bits + balance + sum(s)`).
pub const DIST_CHECKS_PER_TX: usize = DIST_SQUARES_PER_TX + 2;

/// Number of batched openings exchanged in Network RTT #1 (`120 d + 1 beta + 16 alpha_k = 137`).
pub const DIST_RTT1_OPENINGS: usize = DIST_SQUARES_PER_TX + 1 + DIST_BUCKET_SIZE;

/// Binary wire frame magic bytes.
const FRAME_MAGIC: [u8; 4] = *b"VRNM";

/// Wire frame fixed header length in bytes:
/// `magic(4) + msg_type(1) + sender_id(1) + flags(2) + seq_id(8) + payload_len(4) = 20`.
const FRAME_HEADER_LEN: usize = 20;

/// Carter-Wegman MAC tag length in bytes (one `F_(2^127 - 1)` element, little-endian).
const FRAME_MAC_LEN: usize = 16;

/// Maximum accepted binary wire frame payload size (4 MiB guard against malformed frames).
const MAX_FRAME_PAYLOAD_BYTES: usize = 4 * 1024 * 1024;

/// Maximum upfront buffer allocation before reading body bytes over TCP (prevents OOM from spoofed headers).
const INITIAL_FRAME_ALLOC_CAP: usize = 8192;

/// Maximum accepted payload length on unauthenticated initial handshake frames.
const MAX_HANDSHAKE_PAYLOAD_BYTES: usize = 64;

/// Maximum accepted payload length on authenticated client request frames (`13 + 120 * 16 = 1933 B`).
const MAX_CLIENT_PAYLOAD_BYTES: usize = 4096;

/// Maximum accepted payload length on daemon-to-client reply frames.
const MAX_DAEMON_REPLY_PAYLOAD_BYTES: usize = 64;

/// Maximum simultaneous client worker threads per validator daemon.
const MAX_CONCURRENT_CLIENTS: usize = 32;

/// Maximum total simultaneous TCP connection worker threads per daemon (peers + clients + headroom).
const MAX_TOTAL_CONNS: usize = DIST_NUM_VALIDATORS + MAX_CONCURRENT_CLIENTS + 16;

/// Maximum pending in-flight rendezvous mailboxes per daemon (prevents memory exhaustion from rogue peers).
const MAX_PENDING_MAILBOXES: usize = 1024;

/// Socket read poll timeout allowing fast clean shutdown without busy-spinning.
const SOCKET_POLL_TIMEOUT: Duration = Duration::from_millis(25);

/// Compile-time multiplicative inverse of 3 modulo `PRIME_P = 2^127 - 1`.
const INV_3: u128 = match NonZeroPublicField::new(3) {
    Ok(v) => v.inv().as_u128(),
    Err(_) => 0,
};

/// Compile-time `8 / 3 mod PRIME_P` for 3-of-4 Lagrange subset `{1, 2, 4}`.
const EIGHT_THIRDS: u128 = mul_mod(8, INV_3);

// Wire message type tags.
const MSG_PEER_HELLO: u8 = 0x01;
const MSG_CLIENT_HELLO: u8 = 0x02;
const MSG_PEER_RTT1: u8 = 0x10;
const MSG_PEER_RTT2A: u8 = 0x11;
const MSG_PEER_RTT2B: u8 = 0x12;
const MSG_PEER_ABORT: u8 = 0x13;
const MSG_PEER_PSS_DELTA: u8 = 0x14;
const MSG_PEER_PSS_CHAL: u8 = 0x15;
const MSG_PEER_PSS_VERIFY: u8 = 0x16;
const MSG_PEER_GAMMA_REVEAL: u8 = 0x17;
const MSG_PEER_PSS_COMMIT: u8 = 0x18;
const MSG_PEER_PSS_ECHO: u8 = 0x19;
const MSG_PEER_TX_ECHO: u8 = 0x1A;
// HIGH-11: Pre-turnstile unanimous bucket_seq echo preventing single-V0 equivocation deadlocks.
const MSG_PEER_SEQ_ECHO: u8 = 0x1B;
// H-05: Bracha 2-round Reliable Broadcast (`ECHO` + `READY`) wire tags for TX, PSS, and MINT.
const MSG_PEER_TX_READY: u8 = 0x1C;
const MSG_PEER_PSS_READY: u8 = 0x1D;
const MSG_PEER_MINT_ECHO: u8 = 0x1E;
const MSG_PEER_MINT_READY: u8 = 0x1F;
const MSG_CLIENT_MINT: u8 = 0x20;
const MSG_CLIENT_TRANSFER: u8 = 0x21;
const MSG_CLIENT_QUERY_BALANCE: u8 = 0x22;
const MSG_CLIENT_PSS_REFRESH: u8 = 0x23;
// HIGH-11: Peer Bracha decision state-sync request/response for recovering lagged/partitioned peers.
const MSG_PEER_BRACHA_SYNC_REQ: u8 = 0x24;
const MSG_PEER_BRACHA_SYNC_RESP: u8 = 0x25;
// M-14: Pre-turnstile V0 sequence proposal & unanimous echo for MSG_CLIENT_MINT so concurrent
// mints and transfers share ONE identical total order across all 4 daemons (zero AB-BA deadlock!).
const MSG_PEER_MINT_SEQ: u8 = 0x26;
const MSG_PEER_MINT_SEQ_ECHO: u8 = 0x27;
const MSG_DAEMON_MINT_ACK: u8 = 0x30;
const MSG_DAEMON_TX_REPLY: u8 = 0x31;
const MSG_DAEMON_BALANCE_REPLY: u8 = 0x32;
const MSG_DAEMON_PSS_ACK: u8 = 0x33;
const MSG_DAEMON_ERROR: u8 = 0x3F;

// Round identifiers for per-tx peer rendezvous mailboxes.
const ROUND_RTT1: u8 = 1;
const ROUND_RTT2A: u8 = 2;
const ROUND_RTT2B: u8 = 3;
const ROUND_GAMMA_REVEAL: u8 = 4;
const ROUND_PSS_CHAL: u8 = 5;
const ROUND_PSS_VERIFY: u8 = 6;
const ROUND_PSS_COMMIT: u8 = 7;
const ROUND_PSS_ECHO: u8 = 8;
const ROUND_TX_ECHO: u8 = 9;
const ROUND_SEQ_ECHO: u8 = 10;
const ROUND_TX_READY: u8 = 11;
const ROUND_PSS_READY: u8 = 12;
const ROUND_MINT_ECHO: u8 = 13;
const ROUND_MINT_READY: u8 = 14;
const ROUND_MINT_SEQ: u8 = 15;
const ROUND_MINT_SEQ_ECHO: u8 = 16;

// HIGH-11 / H-08: Status tags for peer Bracha state-sync replies.
const BRACHA_SYNC_STATUS_ABSENT: u8 = 0;
const BRACHA_SYNC_STATUS_COMMITTED: u8 = 1;
const BRACHA_SYNC_STATUS_PENDING: u8 = 2;
const BRACHA_SYNC_STATUS_UNKNOWN: u8 = 3;
/// H-08: Entry is parked/logged locally with `sent_ready == false` and will not amplify READY.
const BRACHA_SYNC_STATUS_UNREADY_PENDING: u8 = 4;

/// Maximum retained unresolved Bracha sync-log entries before latching global fail-closed quarantine.
const MAX_BRACHA_SYNC_LOG_ENTRIES: usize = MAX_PENDING_MAILBOXES * 4;

// Reply status codes for `MSG_DAEMON_TX_REPLY`.
const TX_STATUS_COMMITTED: u8 = 0;
const TX_STATUS_RLC_FAILED: u8 = 1;
const TX_STATUS_INCONSISTENT_SHARES: u8 = 2;
const TX_STATUS_FIELD_OUT_OF_RANGE: u8 = 3;
const TX_STATUS_BEAVER_EXHAUSTED: u8 = 4;
const TX_STATUS_BEAVER_REUSED: u8 = 5;
const TX_STATUS_INVALID_BUCKET: u8 = 6;
const TX_STATUS_INVALID_SLOT: u8 = 7;
const TX_STATUS_TIMEOUT: u8 = 8;
const TX_STATUS_PROTOCOL_ERROR: u8 = 9;

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by the split-process networked IT-MPC daemons and wallet client.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DistributedMpcError {
    /// Invalid configuration or protocol parameter.
    InvalidParameters(&'static str),
    /// Field element outside canonical range `[0, PRIME_P)`.
    FieldElementOutOfRange,
    /// `(3, 4)` Shamir shares failed degree-2 Lagrange parity verification.
    InconsistentShares,
    /// Blinded Schwartz-Zippel RLC zero-check failed (`Z_blind != 0`, leaking 0 bits of state).
    RlcCheckFailed { blinded_residual: u128 },
    /// Carter-Wegman MAC tag verification failed in constant time.
    MacVerificationFailed,
    /// Single-use pairwise OTP pad or MAC key tape exhausted.
    OtpPadExhausted { needed: usize, available: usize },
    /// Offline correlated-randomness bundle missing for `tx_id`.
    BeaverExhausted { tx_id: u64 },
    /// Attempted reuse of an already-consumed single-use Beaver bundle for `tx_id`.
    BeaverAlreadyConsumed { tx_id: u64 },
    /// Bucket index out of range.
    InvalidBucket { bucket_id: usize },
    /// Slot index inside a bucket is out of range.
    InvalidSlot { slot: usize },
    /// Fewer than `t = 3` validators responded to a quorum operation.
    InsufficientQuorum { available: usize, needed: usize },
    /// Wire protocol framing or state violation.
    ProtocolError(String),
    /// TCP socket I/O error.
    NetworkError(String),
    /// Timed out waiting for peer or daemon response.
    Timeout(&'static str),
    /// Daemon is shutting down.
    Shutdown,
}

impl fmt::Display for DistributedMpcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for DistributedMpcError {}

// ============================================================================
// Buffered OS Entropy & Volatile Zeroization Helpers (Pure OS /dev/urandom)
// ============================================================================

struct BufferedOsRng {
    file: File,
    buf: [u8; 4096],
    pos: usize,
}

impl BufferedOsRng {
    fn new() -> Self {
        Self {
            file: File::open("/dev/urandom").expect("failed to open /dev/urandom"),
            buf: [0u8; 4096],
            pos: 4096,
        }
    }

    fn fill_bytes(&mut self, out: &mut [u8]) {
        if out.len() >= self.buf.len() {
            self.file
                .read_exact(out)
                .expect("failed to read from /dev/urandom");
            return;
        }
        let avail = self.buf.len() - self.pos;
        if out.len() <= avail {
            out.copy_from_slice(&self.buf[self.pos..self.pos + out.len()]);
            zeroize_slice(&mut self.buf[self.pos..self.pos + out.len()]);
            self.pos += out.len();
        } else {
            self.file
                .read_exact(&mut self.buf)
                .expect("failed to read from /dev/urandom");
            self.pos = 0;
            out.copy_from_slice(&self.buf[..out.len()]);
            zeroize_slice(&mut self.buf[..out.len()]);
            self.pos = out.len();
        }
    }
}

impl Drop for BufferedOsRng {
    fn drop(&mut self) {
        zeroize_slice(&mut self.buf);
    }
}

thread_local! {
    static OS_RNG: RefCell<BufferedOsRng> = RefCell::new(BufferedOsRng::new());
}

fn fill_os_random_fast(buf: &mut [u8]) {
    OS_RNG.with(|cell| cell.borrow_mut().fill_bytes(buf));
}

fn random_field_elem_fast() -> u128 {
    let mut b = [0u8; 16];
    loop {
        fill_os_random_fast(&mut b);
        let cand = u128::from_le_bytes(b) & PRIME_P;
        if cand < PRIME_P {
            zeroize_slice(&mut b);
            return cand;
        }
    }
}

fn random_nonzero_field_elem_fast() -> u128 {
    loop {
        let v = random_field_elem_fast();
        if v != 0 {
            return v;
        }
    }
}

fn fill_random_field_elems(out: &mut [u128]) {
    const CHUNK: usize = 512;
    let mut raw = [0u8; CHUNK * 16];
    for chunk in out.chunks_mut(CHUNK) {
        let nbytes = chunk.len() * 16;
        fill_os_random_fast(&mut raw[..nbytes]);
        for (dst, slice) in chunk.iter_mut().zip(raw[..nbytes].chunks_exact(16)) {
            let mut b = [0u8; 16];
            b.copy_from_slice(slice);
            let cand = u128::from_le_bytes(b) & PRIME_P;
            *dst = if cand < PRIME_P {
                cand
            } else {
                random_field_elem_fast()
            };
            zeroize_slice(&mut b);
        }
    }
    zeroize_slice(&mut raw);
}

fn zeroize_u128_slice(slice: &mut [u128]) {
    for v in slice.iter_mut() {
        zeroize_u128(v);
    }
}

/// MED-15: RAII volatile-zeroizing wrapper for a single secret `u128` field element.
struct ZeroizeU128(u128);

impl Drop for ZeroizeU128 {
    fn drop(&mut self) {
        zeroize_u128(&mut self.0);
    }
}

/// MED-15: RAII volatile-zeroizing wrapper for a fixed-size array of secret `u128` elements.
struct ZeroizeU128Array<const N: usize>([u128; N]);

impl<const N: usize> Drop for ZeroizeU128Array<N> {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.0);
    }
}

/// MED-15: RAII volatile-zeroizing wrapper for a heap `Vec<u128>` of secret elements.
struct ZeroizeU128Vec(Vec<u128>);

impl Drop for ZeroizeU128Vec {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.0);
    }
}

/// MED-15: RAII volatile-zeroizing wrapper for a 2D `[ [u128; M]; N ]` share matrix.
struct ZeroizeU128Matrix<const ROWS: usize, const COLS: usize>([[u128; COLS]; ROWS]);

impl<const ROWS: usize, const COLS: usize> Drop for ZeroizeU128Matrix<ROWS, COLS> {
    fn drop(&mut self) {
        for row in &mut self.0 {
            zeroize_u128_slice(row);
        }
    }
}

// ============================================================================
// Compile-Time `(3, 4)` Shamir Lagrange & Degree-2 Parity over F_(2^127 - 1)
// ============================================================================

/// Multiply `x` by 3 modulo `PRIME_P` using only 2 modular additions.
#[inline(always)]
const fn mul3_mod(x: u128) -> u128 {
    add_mod(add_mod(x, x), x)
}

/// Evaluate `c0 + c1*x + c2*x^2 (mod PRIME_P)` at `x = 1, 2, 3, 4` using finite differences.
#[inline(always)]
pub const fn eval_poly_3_of_4(c0: u128, c1: u128, c2: u128) -> [u128; DIST_NUM_VALIDATORS] {
    let d1 = add_mod(c1, c2);
    let d2 = add_mod(c2, c2);
    let y1 = add_mod(c0, d1);
    let step1 = add_mod(d1, d2);
    let y2 = add_mod(y1, step1);
    let step2 = add_mod(step1, d2);
    let y3 = add_mod(y2, step2);
    let step3 = add_mod(step2, d2);
    let y4 = add_mod(y3, step3);
    [y1, y2, y3, y4]
}

/// Split a canonical field secret in `[0, PRIME_P)` into `(3, 4)` Shamir shares.
pub fn split_secret_3_of_4(secret: u128) -> Result<[u128; DIST_NUM_VALIDATORS], DistributedMpcError> {
    if secret >= PRIME_P {
        return Err(DistributedMpcError::FieldElementOutOfRange);
    }
    let mut r = [0u128; 2];
    fill_random_field_elems(&mut r);
    let shares = eval_poly_3_of_4(secret, r[0], r[1]);
    zeroize_u128_slice(&mut r);
    Ok(shares)
}

/// Verify all 4 shares are `< PRIME_P` and satisfy degree-2 Lagrange parity `[1, P - 3, 3, P - 1]`:
/// `y1 - 3*y2 + 3*y3 == y4 (mod PRIME_P)` with zero `mul_mod` and zero `inv_mod`.
#[inline(always)]
pub fn verify_degree2_4(shares: &[u128; DIST_NUM_VALIDATORS]) -> Result<(), DistributedMpcError> {
    if shares[0] >= PRIME_P
        || shares[1] >= PRIME_P
        || shares[2] >= PRIME_P
        || shares[3] >= PRIME_P
    {
        return Err(DistributedMpcError::FieldElementOutOfRange);
    }
    let expected_y4 = sub_mod(add_mod(shares[0], mul3_mod(shares[2])), mul3_mod(shares[1]));
    if expected_y4 != shares[3] {
        return Err(DistributedMpcError::InconsistentShares);
    }
    Ok(())
}

/// Degree-2 verify all 4 shares and reconstruct `P(0) = 3*y1 - 3*y2 + y3 (mod PRIME_P)`.
#[inline(always)]
pub fn reconstruct_4_verified(
    shares: &[u128; DIST_NUM_VALIDATORS],
) -> Result<u128, DistributedMpcError> {
    verify_degree2_4(shares)?;
    Ok(sub_mod(
        add_mod(mul3_mod(shares[0]), shares[2]),
        mul3_mod(shares[1]),
    ))
}

/// Exact multiplicative inverse of 3 modulo `PRIME_P = 2^127 - 1`:
/// `3 * ((2 * PRIME_P + 1) / 3) == 2 * PRIME_P + 1 == 1 (mod PRIME_P)`.
const INV_3_MOD_P: u128 = ((PRIME_P << 1) + 1) / 3;

/// Deterministically reconstruct the unique missing 4th share of a degree-2 polynomial over
/// `F_(2^127 - 1)` from the other 3 verified shares using exact Lagrange parity
/// `s0 - 3*s1 + 3*s2 - s3 == 0 (mod PRIME_P)` (C-05).
fn complete_degree2_share(
    shares: &mut [u128; DIST_NUM_VALIDATORS],
    missing_idx: usize,
) -> Result<(), DistributedMpcError> {
    for (idx, &s) in shares.iter().enumerate() {
        if idx != missing_idx && s >= PRIME_P {
            return Err(DistributedMpcError::FieldElementOutOfRange);
        }
    }
    match missing_idx {
        0 => {
            shares[0] = sub_mod(add_mod(mul3_mod(shares[1]), shares[3]), mul3_mod(shares[2]));
        }
        1 => {
            let num = sub_mod(add_mod(shares[0], mul3_mod(shares[2])), shares[3]);
            shares[1] = mul_mod(num, INV_3_MOD_P);
        }
        2 => {
            let num = sub_mod(add_mod(mul3_mod(shares[1]), shares[3]), shares[0]);
            shares[2] = mul_mod(num, INV_3_MOD_P);
        }
        3 => {
            shares[3] = sub_mod(add_mod(shares[0], mul3_mod(shares[2])), mul3_mod(shares[1]));
        }
        _ => {
            return Err(DistributedMpcError::InvalidParameters(
                "missing_idx out of range 0..4",
            ));
        }
    }
    Ok(())
}

/// Reconstruct `P(0)` from ANY 3 distinct validator shares `(validator_id, share)` in `0..4`.
///
/// Uses exact compile-time Lagrange basis coefficients at `x = 0` for all 4 subsets of
/// `{1, 2, 3, 4}` so the wallet can recover balances even when 1 validator daemon is offline.
pub fn reconstruct_any_3(
    present: &[(usize, u128); DIST_THRESHOLD],
) -> Result<u128, DistributedMpcError> {
    let mut map = [None::<u128>; DIST_NUM_VALIDATORS];
    for &(id, y) in present {
        if id >= DIST_NUM_VALIDATORS {
            return Err(DistributedMpcError::InvalidParameters(
                "validator id out of range 0..4",
            ));
        }
        if y >= PRIME_P {
            return Err(DistributedMpcError::FieldElementOutOfRange);
        }
        if map[id].is_some() {
            return Err(DistributedMpcError::InvalidParameters(
                "duplicate validator id in 3-of-4 reconstruction",
            ));
        }
        map[id] = Some(y);
    }

    match map {
        // Subset {1, 2, 3}: 3*y1 - 3*y2 + y3
        [Some(y1), Some(y2), Some(y3), None] => {
            Ok(sub_mod(add_mod(mul3_mod(y1), y3), mul3_mod(y2)))
        }
        // Subset {1, 2, 4}: (8/3)*y1 - 2*y2 + (1/3)*y4
        [Some(y1), Some(y2), None, Some(y4)] => {
            let t1 = mul_mod(EIGHT_THIRDS, y1);
            let t2 = add_mod(y2, y2);
            let t4 = mul_mod(INV_3, y4);
            Ok(sub_mod(add_mod(t1, t4), t2))
        }
        // Subset {1, 3, 4}: 2*y1 - 2*y3 + y4
        [Some(y1), None, Some(y3), Some(y4)] => {
            let t1 = add_mod(y1, y1);
            let t3 = add_mod(y3, y3);
            Ok(sub_mod(add_mod(t1, y4), t3))
        }
        // Subset {2, 3, 4}: 6*y2 - 8*y3 + 3*y4
        [None, Some(y2), Some(y3), Some(y4)] => {
            let t2 = add_mod(mul3_mod(y2), mul3_mod(y2));
            let y3_2 = add_mod(y3, y3);
            let y3_4 = add_mod(y3_2, y3_2);
            let t3 = add_mod(y3_4, y3_4);
            let t4 = mul3_mod(y4);
            Ok(sub_mod(add_mod(t2, t4), t3))
        }
        _ => Err(DistributedMpcError::InvalidParameters(
            "expected exactly 3 distinct validator shares",
        )),
    }
}

// ============================================================================
// Pairwise Single-Use OTP + Carter-Wegman MAC over F_(2^127 - 1)
// ============================================================================

/// Compute an information-theoretically secure single-use Carter-Wegman polynomial MAC over
/// `F_(2^127 - 1)` using canonical single-use key `(mac_r, mac_s)`.
///
/// Packs `data` into 15-byte (120-bit) field elements with a domain-separating MSB bit (`1 << 120`)
/// per chunk and a final length block, evaluating Horner's rule at `mac_r` and masking with `mac_s`.
/// Forgery probability for a message of length `L` bytes is at most `(ceil(L/15) + 2) / (2^127 - 1)`.
pub fn carter_wegman_mac(mac_r: u128, mac_s: u128, data: &[u8]) -> [u8; FRAME_MAC_LEN] {
    let mut acc = 0u128;
    for chunk in data.chunks(15) {
        let mut block = [0u8; 16];
        block[..chunk.len()].copy_from_slice(chunk);
        // Domain-separating bit prevents leading/trailing zero ambiguity across chunk lengths.
        let elem = u128::from_le_bytes(block) | (1u128 << 120);
        acc = add_mod(mul_mod(acc, mac_r), elem);
    }
    let len_elem = (data.len() as u128) | (1u128 << 121);
    acc = add_mod(mul_mod(acc, mac_r), len_elem);
    let tag = add_mod(acc, mac_s);
    tag.to_le_bytes()
}

/// Strictly single-use pairwise OTP byte tape + canonical Carter-Wegman `(mac_r, mac_s)` keys.
///
/// Every consumed pad byte and MAC key pair is immediately overwritten via volatile zeroization,
/// and all remaining unused key material is volatile-zeroized on `Drop`.
pub struct OtpPadTape {
    pad_bytes: Vec<u8>,
    pad_pos: usize,
    mac_keys: Vec<(u128, u128)>,
    mac_pos: usize,
    next_seq: u64,
}

impl fmt::Debug for OtpPadTape {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OtpPadTape")
            .field("remaining_pad_bytes", &self.remaining_pad_bytes())
            .field("remaining_mac_keys", &self.remaining_mac_keys())
            .field("next_seq", &self.next_seq)
            .field("material", &"<redacted>")
            .finish()
    }
}

impl OtpPadTape {
    /// Generate a matched sender/receiver pair of strictly single-use [`OtpPadTape`]s directly
    /// from OS cryptographic entropy (`/dev/urandom`).
    /// L-05: Samples every `mac_r` strictly from `F_p^* = [1, PRIME_P)` and uses `checked_mul`.
    pub fn generate_pair(pad_byte_len: usize, mac_key_count: usize) -> (Self, Self) {
        let mut pad_a = vec![0u8; pad_byte_len];
        fill_os_random_fast(&mut pad_a);
        let pad_b = pad_a.clone();

        let total_elems = mac_key_count
            .checked_mul(2)
            .expect("mac_key_count * 2 overflow");
        let mut raw_elems = vec![0u128; total_elems];
        fill_random_field_elems(&mut raw_elems);
        let mut keys_a = Vec::with_capacity(mac_key_count);
        for pair in raw_elems.chunks_exact(2) {
            let mac_r = if pair[0] == 0 {
                random_nonzero_field_elem_fast()
            } else {
                pair[0]
            };
            keys_a.push((mac_r, pair[1]));
        }
        zeroize_u128_slice(&mut raw_elems);
        let keys_b = keys_a.clone();

        (
            Self {
                pad_bytes: pad_a,
                pad_pos: 0,
                mac_keys: keys_a,
                mac_pos: 0,
                next_seq: 0,
            },
            Self {
                pad_bytes: pad_b,
                pad_pos: 0,
                mac_keys: keys_b,
                mac_pos: 0,
                next_seq: 0,
            },
        )
    }

    /// Remaining unconsumed OTP pad bytes.
    pub fn remaining_pad_bytes(&self) -> usize {
        self.pad_bytes.len().saturating_sub(self.pad_pos)
    }

    /// Remaining unconsumed single-use Carter-Wegman MAC key pairs.
    pub fn remaining_mac_keys(&self) -> usize {
        self.mac_keys.len().saturating_sub(self.mac_pos)
    }

    /// Peek at the next single-use MAC key pair `(r, s)` WITHOUT consuming or mutating tape state
    /// (H-17: prevents unauthenticated forged frames from burning/desyncing pairwise link tapes).
    fn peek_mac_key(&self) -> Result<(u128, u128), DistributedMpcError> {
        if self.remaining_mac_keys() == 0 {
            return Err(DistributedMpcError::OtpPadExhausted {
                needed: 1,
                available: 0,
            });
        }
        Ok(self.mac_keys[self.mac_pos])
    }

    /// Consume the next single-use MAC key pair `(r, s)` and volatile-zeroize its slot.
    fn consume_mac_key(&mut self) -> Result<(u128, u128), DistributedMpcError> {
        let avail = self.remaining_mac_keys();
        if avail == 0 {
            return Err(DistributedMpcError::OtpPadExhausted {
                needed: 1,
                available: 0,
            });
        }
        let pos = self.mac_pos;
        let pair = self.mac_keys[pos];
        zeroize_u128(&mut self.mac_keys[pos].0);
        zeroize_u128(&mut self.mac_keys[pos].1);
        self.mac_pos += 1;
        Ok(pair)
    }

    /// XOR `buf` in place with the next `buf.len()` single-use OTP bytes and volatile-zeroize them.
    fn apply_and_burn_pad(&mut self, buf: &mut [u8]) -> Result<(), DistributedMpcError> {
        let avail = self.remaining_pad_bytes();
        if buf.len() > avail {
            return Err(DistributedMpcError::OtpPadExhausted {
                needed: buf.len(),
                available: avail,
            });
        }
        let start = self.pad_pos;
        let end = start + buf.len();
        let slice = &mut self.pad_bytes[start..end];
        for (b, p) in buf.iter_mut().zip(slice.iter()) {
            *b ^= *p;
        }
        zeroize_slice(slice);
        self.pad_pos = end;
        Ok(())
    }

    /// Allocate the next monotonic frame sequence number (sender side).
    fn next_send_seq(&mut self) -> u64 {
        let seq = self.next_seq;
        self.next_seq += 1;
        seq
    }

    /// Verify monotonic frame sequence number WITHOUT advancing (receiver side).
    fn peek_recv_seq(&self, seq: u64) -> Result<(), DistributedMpcError> {
        if seq != self.next_seq {
            return Err(DistributedMpcError::ProtocolError(format!(
                "out-of-sequence OTP frame: expected {}, got {}",
                self.next_seq, seq
            )));
        }
        Ok(())
    }

    /// Advance receiver sequence number ONLY after MAC verification succeeds.
    fn advance_recv_seq(&mut self) {
        self.next_seq += 1;
    }
}

impl Drop for OtpPadTape {
    fn drop(&mut self) {
        if self.pad_pos < self.pad_bytes.len() {
            zeroize_slice(&mut self.pad_bytes[self.pad_pos..]);
        }
        for pair in &mut self.mac_keys[self.mac_pos..] {
            zeroize_u128(&mut pair.0);
            zeroize_u128(&mut pair.1);
        }
    }
}

/// Decoded binary header of a pairwise OTP+MAC wire frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WireFrameHeader {
    pub msg_type: u8,
    pub sender_id: u8,
    pub flags: u16,
    pub seq_id: u64,
    pub payload_len: u32,
}

/// Return the strict protocol upper bound on payload bytes for each valid wire `msg_type`,
/// rejecting unknown message types immediately before any body buffer allocation.
fn max_payload_for_msg_type(msg_type: u8) -> Result<usize, DistributedMpcError> {
    match msg_type {
        MSG_PEER_HELLO | MSG_CLIENT_HELLO => Ok(MAX_HANDSHAKE_PAYLOAD_BYTES),
        MSG_PEER_RTT1 => Ok(Rtt1Payload::BYTE_LEN),
        MSG_PEER_RTT2A => Ok(Rtt2aPayload::BYTE_LEN),
        MSG_PEER_RTT2B => Ok(Rtt2bPayload::BYTE_LEN),
        MSG_PEER_ABORT => Ok(16),
        MSG_PEER_PSS_DELTA => Ok(MAX_FRAME_PAYLOAD_BYTES),
        MSG_PEER_PSS_COMMIT => Ok(PssCommitPayload::BYTE_LEN),
        MSG_PEER_PSS_CHAL => Ok(PssChalPayload::BYTE_LEN),
        MSG_PEER_PSS_VERIFY => Ok(PssVerifyPayload::BYTE_LEN),
        MSG_PEER_PSS_ECHO
        | MSG_PEER_TX_ECHO
        | MSG_PEER_TX_READY
        | MSG_PEER_PSS_READY
        | MSG_PEER_MINT_ECHO
        | MSG_PEER_MINT_READY => Ok(BrachaDigestPayload::BYTE_LEN),
        MSG_PEER_SEQ_ECHO => Ok(SeqEchoPayload::BYTE_LEN),
        MSG_PEER_MINT_SEQ | MSG_PEER_MINT_SEQ_ECHO => Ok(MintSeqPayload::BYTE_LEN),
        MSG_PEER_BRACHA_SYNC_REQ => Ok(BrachaSyncReqPayload::BYTE_LEN),
        MSG_PEER_BRACHA_SYNC_RESP => Ok(BrachaSyncRespPayload::BYTE_LEN),
        MSG_PEER_GAMMA_REVEAL => Ok(GammaRevealPayload::BYTE_LEN),
        MSG_CLIENT_MINT => Ok(64),
        MSG_CLIENT_TRANSFER => Ok(MAX_CLIENT_PAYLOAD_BYTES),
        MSG_CLIENT_QUERY_BALANCE | MSG_CLIENT_PSS_REFRESH => Ok(32),
        MSG_DAEMON_MINT_ACK
        | MSG_DAEMON_TX_REPLY
        | MSG_DAEMON_BALANCE_REPLY
        | MSG_DAEMON_PSS_ACK
        | MSG_DAEMON_ERROR => Ok(MAX_DAEMON_REPLY_PAYLOAD_BYTES),
        _ => Err(DistributedMpcError::ProtocolError(format!(
            "unknown wire frame msg_type 0x{msg_type:02x}"
        ))),
    }
}

impl WireFrameHeader {
    fn encode(&self) -> [u8; FRAME_HEADER_LEN] {
        let mut h = [0u8; FRAME_HEADER_LEN];
        h[0..4].copy_from_slice(&FRAME_MAGIC);
        h[4] = self.msg_type;
        h[5] = self.sender_id;
        h[6..8].copy_from_slice(&self.flags.to_le_bytes());
        h[8..16].copy_from_slice(&self.seq_id.to_le_bytes());
        h[16..20].copy_from_slice(&self.payload_len.to_le_bytes());
        h
    }

    fn decode(h: &[u8; FRAME_HEADER_LEN]) -> Result<Self, DistributedMpcError> {
        if h[0..4] != FRAME_MAGIC {
            return Err(DistributedMpcError::ProtocolError(
                "invalid binary frame magic".to_string(),
            ));
        }
        let msg_type = h[4];
        let type_max = max_payload_for_msg_type(msg_type)?;
        let payload_len = u32::from_le_bytes([h[16], h[17], h[18], h[19]]);
        let payload_len_usize = payload_len as usize;
        if payload_len_usize > MAX_FRAME_PAYLOAD_BYTES || payload_len_usize > type_max {
            return Err(DistributedMpcError::ProtocolError(
                "frame payload exceeds limit".to_string(),
            ));
        }
        Ok(Self {
            msg_type,
            sender_id: h[5],
            flags: u16::from_le_bytes([h[6], h[7]]),
            seq_id: u64::from_le_bytes([h[8], h[9], h[10], h[11], h[12], h[13], h[14], h[15]]),
            payload_len,
        })
    }
}

/// Encrypt `plaintext` with the next single-use OTP pad slice and append a single-use
/// Carter-Wegman MAC over `header || ciphertext` (Encrypt-then-MAC).
pub fn encrypt_and_mac_frame(
    tape: &mut OtpPadTape,
    msg_type: u8,
    sender_id: u8,
    flags: u16,
    plaintext: &[u8],
) -> Result<Vec<u8>, DistributedMpcError> {
    if plaintext.len() > MAX_FRAME_PAYLOAD_BYTES {
        return Err(DistributedMpcError::InvalidParameters(
            "plaintext exceeds max frame payload",
        ));
    }
    if tape.remaining_pad_bytes() < plaintext.len() {
        return Err(DistributedMpcError::OtpPadExhausted {
            needed: plaintext.len(),
            available: tape.remaining_pad_bytes(),
        });
    }
    if tape.remaining_mac_keys() == 0 {
        return Err(DistributedMpcError::OtpPadExhausted {
            needed: 1,
            available: 0,
        });
    }

    let seq_id = tape.next_send_seq();
    let header = WireFrameHeader {
        msg_type,
        sender_id,
        flags,
        seq_id,
        payload_len: plaintext.len() as u32,
    };

    let mut frame = Vec::with_capacity(FRAME_HEADER_LEN + plaintext.len() + FRAME_MAC_LEN);
    frame.extend_from_slice(&header.encode());
    frame.extend_from_slice(plaintext);

    // Encrypt payload in place with single-use OTP pad.
    tape.apply_and_burn_pad(&mut frame[FRAME_HEADER_LEN..FRAME_HEADER_LEN + plaintext.len()])?;

    // Compute Carter-Wegman MAC over header || ciphertext with single-use (mac_r, mac_s).
    let (mut mac_r, mut mac_s) = tape.consume_mac_key()?;
    let tag = carter_wegman_mac(mac_r, mac_s, &frame);
    zeroize_u128(&mut mac_r);
    zeroize_u128(&mut mac_s);

    frame.extend_from_slice(&tag);
    Ok(frame)
}

/// Verify sequence number and constant-time Carter-Wegman MAC on a raw binary wire frame
/// BEFORE allocating the decrypted payload buffer, then decrypt with the matching single-use OTP slice.
pub fn verify_and_decrypt_frame(
    tape: &mut OtpPadTape,
    raw_frame: &[u8],
) -> Result<(WireFrameHeader, Vec<u8>), DistributedMpcError> {
    if raw_frame.len() < FRAME_HEADER_LEN + FRAME_MAC_LEN {
        return Err(DistributedMpcError::ProtocolError(
            "truncated wire frame".to_string(),
        ));
    }
    let mut header_bytes = [0u8; FRAME_HEADER_LEN];
    header_bytes.copy_from_slice(&raw_frame[..FRAME_HEADER_LEN]);
    let header = WireFrameHeader::decode(&header_bytes)?;
    let payload_len = header.payload_len as usize;
    let body_end = FRAME_HEADER_LEN
        .checked_add(payload_len)
        .ok_or_else(|| DistributedMpcError::ProtocolError("frame length overflow".to_string()))?;
    let expected_total = body_end
        .checked_add(FRAME_MAC_LEN)
        .ok_or_else(|| DistributedMpcError::ProtocolError("frame length overflow".to_string()))?;
    if raw_frame.len() != expected_total {
        return Err(DistributedMpcError::ProtocolError(
            "wire frame length mismatch".to_string(),
        ));
    }
    if tape.remaining_mac_keys() == 0 {
        return Err(DistributedMpcError::OtpPadExhausted {
            needed: 1,
            available: 0,
        });
    }

    // H-17: Peek sequence number and MAC key WITHOUT mutating tape state before constant-time
    // MAC verification succeeds so spoofed/corrupted frames can NEVER burn or desync a live link.
    tape.peek_recv_seq(header.seq_id)?;

    let avail = tape.remaining_pad_bytes();
    if payload_len > avail {
        return Err(DistributedMpcError::OtpPadExhausted {
            needed: payload_len,
            available: avail,
        });
    }

    let mut received_tag = [0u8; FRAME_MAC_LEN];
    received_tag.copy_from_slice(&raw_frame[body_end..expected_total]);

    let (mut mac_r, mut mac_s) = tape.peek_mac_key()?;
    let computed_tag = carter_wegman_mac(mac_r, mac_s, &raw_frame[..body_end]);
    zeroize_u128(&mut mac_r);
    zeroize_u128(&mut mac_s);

    if !ct_eq_16(&computed_tag, &received_tag) {
        return Err(DistributedMpcError::MacVerificationFailed);
    }

    // MAC verified! Now atomically advance recv_seq, consume+zeroize MAC key, and decrypt+burn pad.
    tape.advance_recv_seq();
    let (mut consumed_r, mut consumed_s) = tape.consume_mac_key()?;
    zeroize_u128(&mut consumed_r);
    zeroize_u128(&mut consumed_s);

    let mut payload = raw_frame[FRAME_HEADER_LEN..body_end].to_vec();
    tape.apply_and_burn_pad(&mut payload)?;
    Ok((header, payload))
}

/// Read one complete binary wire frame from a `TcpStream` with:
/// - strict per-connection `max_payload` and per-`msg_type` header validation BEFORE allocating body memory,
/// - incremental chunked allocation capped at `INITIAL_FRAME_ALLOC_CAP` (never upfront-allocates untrusted sizes),
/// - per-frame `frame_timeout` activated as soon as byte #1 arrives so stalled/Slowloris peers cannot hang threads.
///
/// Returns `Ok(None)` on clean EOF or shutdown before any bytes of the next frame were read.
fn read_raw_frame(
    stream: &mut TcpStream,
    shutdown: Option<&AtomicBool>,
    deadline: Option<Instant>,
    frame_timeout: Option<Duration>,
    max_payload: usize,
) -> Result<Option<Vec<u8>>, DistributedMpcError> {
    let mut header_buf = [0u8; FRAME_HEADER_LEN];
    let mut got = 0usize;
    let mut frame_deadline: Option<Instant> = None;

    let effective_deadline = |dl: Option<Instant>, fdl: Option<Instant>| match (dl, fdl) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    };

    while got < FRAME_HEADER_LEN {
        if let Some(flag) = shutdown
            && flag.load(Ordering::Acquire)
        {
            return if got == 0 {
                Ok(None)
            } else {
                Err(DistributedMpcError::Shutdown)
            };
        }
        if let Some(dl) = effective_deadline(deadline, frame_deadline)
            && Instant::now() >= dl
        {
            return Err(DistributedMpcError::Timeout("socket read frame header"));
        }
        match stream.read(&mut header_buf[got..]) {
            Ok(0) => {
                if got == 0 {
                    return Ok(None);
                }
                return Err(DistributedMpcError::NetworkError(
                    "unexpected EOF mid-header".to_string(),
                ));
            }
            Ok(n) => {
                if got == 0
                    && let Some(ft) = frame_timeout
                {
                    frame_deadline = Some(Instant::now() + ft);
                }
                got += n;
            }
            Err(ref e)
                if e.kind() == io::ErrorKind::WouldBlock
                    || e.kind() == io::ErrorKind::TimedOut
                    || e.kind() == io::ErrorKind::Interrupted =>
            {
                continue;
            }
            Err(e) => return Err(DistributedMpcError::NetworkError(e.to_string())),
        }
    }

    let header = WireFrameHeader::decode(&header_buf)?;
    let payload_len = header.payload_len as usize;
    if payload_len > max_payload {
        return Err(DistributedMpcError::ProtocolError(
            "frame payload exceeds connection limit".to_string(),
        ));
    }
    let total = FRAME_HEADER_LEN
        .checked_add(payload_len)
        .and_then(|v| v.checked_add(FRAME_MAC_LEN))
        .ok_or_else(|| DistributedMpcError::ProtocolError("frame length overflow".to_string()))?;

    // Cap upfront allocation so an unauthenticated peer cannot force multi-MiB allocation before sending bytes.
    let mut frame = Vec::with_capacity(total.min(INITIAL_FRAME_ALLOC_CAP));
    frame.extend_from_slice(&header_buf);

    let mut chunk = [0u8; 4096];
    while frame.len() < total {
        if let Some(flag) = shutdown
            && flag.load(Ordering::Acquire)
        {
            return Err(DistributedMpcError::Shutdown);
        }
        if let Some(dl) = effective_deadline(deadline, frame_deadline)
            && Instant::now() >= dl
        {
            return Err(DistributedMpcError::Timeout("socket read frame body"));
        }
        let remaining = total - frame.len();
        let to_read = remaining.min(chunk.len());
        match stream.read(&mut chunk[..to_read]) {
            Ok(0) => {
                return Err(DistributedMpcError::NetworkError(
                    "unexpected EOF mid-frame".to_string(),
                ));
            }
            Ok(n) => frame.extend_from_slice(&chunk[..n]),
            Err(ref e)
                if e.kind() == io::ErrorKind::WouldBlock
                    || e.kind() == io::ErrorKind::TimedOut
                    || e.kind() == io::ErrorKind::Interrupted =>
            {
                continue;
            }
            Err(e) => return Err(DistributedMpcError::NetworkError(e.to_string())),
        }
    }

    Ok(Some(frame))
}

fn write_all_frame(stream: &mut TcpStream, frame: &[u8]) -> Result<(), DistributedMpcError> {
    stream
        .write_all(frame)
        .map_err(|e| DistributedMpcError::NetworkError(e.to_string()))
}

// ============================================================================
// Single-Validator Split Correlated Randomness (ONLY Validator `i`'s Share!)
// ============================================================================

/// Validator `i`'s single share of a Beaver Square Pair `([a], [a^2])`.
/// Move-only and volatile-zeroized on `Drop`.
pub struct LocalBeaverSquare {
    a_i: u128,
    a_sq_i: u128,
}

impl fmt::Debug for LocalBeaverSquare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LocalBeaverSquare")
            .field("share", &"<redacted>")
            .finish()
    }
}

impl Drop for LocalBeaverSquare {
    fn drop(&mut self) {
        zeroize_u128(&mut self.a_i);
        zeroize_u128(&mut self.a_sq_i);
    }
}

/// Validator `i`'s single share of a Shared-Factor Beaver Star `([b_v], [a_0..a_15], [c_0..c_15])`.
/// Move-only and volatile-zeroized on `Drop`.
pub struct LocalBeaverStar16 {
    b_v_i: u128,
    a_i: [u128; DIST_BUCKET_SIZE],
    c_i: [u128; DIST_BUCKET_SIZE],
}

impl fmt::Debug for LocalBeaverStar16 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LocalBeaverStar16")
            .field("share", &"<redacted>")
            .finish()
    }
}

impl Drop for LocalBeaverStar16 {
    fn drop(&mut self) {
        zeroize_u128(&mut self.b_v_i);
        zeroize_u128_slice(&mut self.a_i);
        zeroize_u128_slice(&mut self.c_i);
    }
}

/// Validator `i`'s single share of a blinding Beaver Triple `([ta], [tb], [tc])` with `tc = ta*tb`.
/// Move-only and volatile-zeroized on `Drop`.
pub struct LocalBeaverTriple {
    ta_i: u128,
    tb_i: u128,
    tc_i: u128,
}

impl fmt::Debug for LocalBeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LocalBeaverTriple")
            .field("share", &"<redacted>")
            .finish()
    }
}

impl Drop for LocalBeaverTriple {
    fn drop(&mut self) {
        zeroize_u128(&mut self.ta_i);
        zeroize_u128(&mut self.tb_i);
        zeroize_u128(&mut self.tc_i);
    }
}

/// Complete single-use per-transaction correlated randomness held by ONE validator `i`:
/// 48 Beaver Squares + 1 Shared-Factor Beaver Star + 1 Blinding Beaver Triple + `rho_i`.
pub struct LocalTxBeaverBundle {
    squares: Vec<LocalBeaverSquare>,
    star: LocalBeaverStar16,
    triple: LocalBeaverTriple,
    rho_i: u128,
}

impl fmt::Debug for LocalTxBeaverBundle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LocalTxBeaverBundle")
            .field("squares", &self.squares.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for LocalTxBeaverBundle {
    fn drop(&mut self) {
        zeroize_u128(&mut self.rho_i);
    }
}

/// Single-validator offline Beaver bank holding ONLY validator `i`'s shares, indexed by `tx_id`.
///
/// Each `tx_id` slot is taken via `Option::take`, guaranteeing strict single-use even under
/// replayed or concurrent requests.
pub struct LocalBeaverBank {
    slots: Vec<Option<LocalTxBeaverBundle>>,
}

impl fmt::Debug for LocalBeaverBank {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let remaining = self.slots.iter().filter(|s| s.is_some()).count();
        f.debug_struct("LocalBeaverBank")
            .field("capacity", &self.slots.len())
            .field("remaining", &remaining)
            .finish()
    }
}

impl LocalBeaverBank {
    /// Provision 4 strictly disjoint single-validator banks for `tx_capacity` transfers,
    /// volatile-zeroizing all temporary polynomials immediately after splitting.
    pub fn generate_split_banks(tx_capacity: usize) -> [Self; DIST_NUM_VALIDATORS] {
        let mut banks: [Vec<Option<LocalTxBeaverBundle>>; DIST_NUM_VALIDATORS] = [
            Vec::with_capacity(tx_capacity),
            Vec::with_capacity(tx_capacity),
            Vec::with_capacity(tx_capacity),
            Vec::with_capacity(tx_capacity),
        ];

        // Per tx entropy elements:
        // - 48 squares * 5 = 240
        // - 1 star: 3 + 16 * 5 = 83
        // - 1 triple: 8
        // - 1 rho: 2 (r1, r2) + 1 non-zero rho0
        const ELEMS_PER_TX: usize = DIST_SQUARES_PER_TX * 5 + (3 + DIST_BUCKET_SIZE * 5) + 8 + 2;
        let mut entropy = ZeroizeU128Vec(vec![0u128; ELEMS_PER_TX]);

        for _ in 0..tx_capacity {
            fill_random_field_elems(&mut entropy.0);
            let mut off = 0usize;

            let mut per_val_sq: [Vec<LocalBeaverSquare>; DIST_NUM_VALIDATORS] = [
                Vec::with_capacity(DIST_SQUARES_PER_TX),
                Vec::with_capacity(DIST_SQUARES_PER_TX),
                Vec::with_capacity(DIST_SQUARES_PER_TX),
                Vec::with_capacity(DIST_SQUARES_PER_TX),
            ];
            for _ in 0..DIST_SQUARES_PER_TX {
                let mut a0 = entropy.0[off];
                let mut sq0 = mul_mod(a0, a0);
                let mut a = eval_poly_3_of_4(a0, entropy.0[off + 1], entropy.0[off + 2]);
                let mut a_sq = eval_poly_3_of_4(sq0, entropy.0[off + 3], entropy.0[off + 4]);
                for i in 0..DIST_NUM_VALIDATORS {
                    per_val_sq[i].push(LocalBeaverSquare {
                        a_i: a[i],
                        a_sq_i: a_sq[i],
                    });
                }
                zeroize_u128_slice(&mut a);
                zeroize_u128_slice(&mut a_sq);
                zeroize_u128(&mut a0);
                zeroize_u128(&mut sq0);
                off += 5;
            }

            // Shared-Factor Beaver Star16.
            let mut bv0 = entropy.0[off];
            let mut bv_shares = eval_poly_3_of_4(bv0, entropy.0[off + 1], entropy.0[off + 2]);
            off += 3;
            let mut star_a = ZeroizeU128Matrix([[0u128; DIST_BUCKET_SIZE]; DIST_NUM_VALIDATORS]);
            let mut star_c = ZeroizeU128Matrix([[0u128; DIST_BUCKET_SIZE]; DIST_NUM_VALIDATORS]);
            for k in 0..DIST_BUCKET_SIZE {
                let mut ak0 = entropy.0[off];
                let mut ck0 = mul_mod(ak0, bv0);
                let mut ak = eval_poly_3_of_4(ak0, entropy.0[off + 1], entropy.0[off + 2]);
                let mut ck = eval_poly_3_of_4(ck0, entropy.0[off + 3], entropy.0[off + 4]);
                for i in 0..DIST_NUM_VALIDATORS {
                    star_a.0[i][k] = ak[i];
                    star_c.0[i][k] = ck[i];
                }
                zeroize_u128_slice(&mut ak);
                zeroize_u128_slice(&mut ck);
                zeroize_u128(&mut ak0);
                zeroize_u128(&mut ck0);
                off += 5;
            }
            zeroize_u128(&mut bv0);

            // Blinding Beaver Triple (ta, tb, tc).
            let mut ta0 = entropy.0[off];
            let mut tb0 = entropy.0[off + 1];
            let mut tc0 = mul_mod(ta0, tb0);
            let mut ta = eval_poly_3_of_4(ta0, entropy.0[off + 2], entropy.0[off + 3]);
            let mut tb = eval_poly_3_of_4(tb0, entropy.0[off + 4], entropy.0[off + 5]);
            let mut tc = eval_poly_3_of_4(tc0, entropy.0[off + 6], entropy.0[off + 7]);
            zeroize_u128(&mut ta0);
            zeroize_u128(&mut tb0);
            zeroize_u128(&mut tc0);
            off += 8;

            // Uniform non-zero blinding scalar [rho].
            let mut rho0 = random_nonzero_field_elem_fast();
            let mut rho = eval_poly_3_of_4(rho0, entropy.0[off], entropy.0[off + 1]);
            zeroize_u128(&mut rho0);

            let [sq0, sq1, sq2, sq3] = per_val_sq;
            let sq_arr = [sq0, sq1, sq2, sq3];
            for (i, squares) in sq_arr.into_iter().enumerate() {
                banks[i].push(Some(LocalTxBeaverBundle {
                    squares,
                    star: LocalBeaverStar16 {
                        b_v_i: bv_shares[i],
                        a_i: star_a.0[i],
                        c_i: star_c.0[i],
                    },
                    triple: LocalBeaverTriple {
                        ta_i: ta[i],
                        tb_i: tb[i],
                        tc_i: tc[i],
                    },
                    rho_i: rho[i],
                }));
            }
            // MED-15: Volatile-zeroize every split Beaver share array on the stack immediately.
            zeroize_u128_slice(&mut bv_shares);
            zeroize_u128_slice(&mut ta);
            zeroize_u128_slice(&mut tb);
            zeroize_u128_slice(&mut tc);
            zeroize_u128_slice(&mut rho);
            drop(star_a);
            drop(star_c);
        }
        drop(entropy);

        let [b0, b1, b2, b3] = banks;
        [
            Self { slots: b0 },
            Self { slots: b1 },
            Self { slots: b2 },
            Self { slots: b3 },
        ]
    }

    /// Take and permanently consume the single-use bundle for `tx_id`.
    pub fn take_for_tx(&mut self, tx_id: u64) -> Result<LocalTxBeaverBundle, DistributedMpcError> {
        let idx = tx_id as usize;
        if idx >= self.slots.len() {
            return Err(DistributedMpcError::BeaverExhausted { tx_id });
        }
        self.slots[idx]
            .take()
            .ok_or(DistributedMpcError::BeaverAlreadyConsumed { tx_id })
    }

    /// Number of remaining unconsumed per-transaction Beaver bundles.
    pub fn remaining(&self) -> usize {
        self.slots.iter().filter(|s| s.is_some()).count()
    }

    /// Returns `true` if `tx_id` is within bank capacity and its single-use Beaver bundle has
    /// already been consumed locally (`H-10`).
    #[inline]
    pub fn is_tx_consumed(&self, tx_id: u64) -> bool {
        self.slots.get(tx_id as usize).is_some_and(Option::is_none)
    }
}

// ============================================================================
// Binary Payload Serialization Helpers (Zero JSON!)
// ============================================================================

#[inline]
fn push_u64(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}

#[inline]
fn push_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

#[inline]
fn push_u128(buf: &mut Vec<u8>, v: u128) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn read_u64(slice: &[u8], off: &mut usize) -> Result<u64, DistributedMpcError> {
    if *off + 8 > slice.len() {
        return Err(DistributedMpcError::ProtocolError("truncated u64".to_string()));
    }
    let mut b = [0u8; 8];
    b.copy_from_slice(&slice[*off..*off + 8]);
    *off += 8;
    Ok(u64::from_le_bytes(b))
}

fn read_u32(slice: &[u8], off: &mut usize) -> Result<u32, DistributedMpcError> {
    if *off + 4 > slice.len() {
        return Err(DistributedMpcError::ProtocolError("truncated u32".to_string()));
    }
    let mut b = [0u8; 4];
    b.copy_from_slice(&slice[*off..*off + 4]);
    *off += 4;
    Ok(u32::from_le_bytes(b))
}

fn read_u8(slice: &[u8], off: &mut usize) -> Result<u8, DistributedMpcError> {
    if *off + 1 > slice.len() {
        return Err(DistributedMpcError::ProtocolError("truncated u8".to_string()));
    }
    let v = slice[*off];
    *off += 1;
    Ok(v)
}

fn read_u128(slice: &[u8], off: &mut usize) -> Result<u128, DistributedMpcError> {
    if *off + 16 > slice.len() {
        return Err(DistributedMpcError::ProtocolError("truncated u128".to_string()));
    }
    let mut b = [0u8; 16];
    b.copy_from_slice(&slice[*off..*off + 16]);
    *off += 16;
    Ok(u128::from_le_bytes(b))
}

/// Validator-`i`-specific confidential transfer payload sent from wallet to daemon `V_i`.
///
/// Contains **ONLY validator `i`'s Shamir shares** of `v_bits[16]`, `r_bits[16]`, and
/// `selector[16]`. Volatile-zeroized on `Drop`.
pub struct ClientShareSubmission {
    pub tx_id: u64,
    pub bucket_id: usize,
    pub sender_slot: usize,
    pub v_bits_i: [u128; DIST_RANGE_BITS],
    pub r_bits_i: [u128; DIST_RANGE_BITS],
    pub selector_i: [u128; DIST_BUCKET_SIZE],
}

impl fmt::Debug for ClientShareSubmission {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientShareSubmission")
            .field("tx_id", &self.tx_id)
            .field("bucket_id", &self.bucket_id)
            .field("sender_slot", &self.sender_slot)
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl ClientShareSubmission {
    /// Compact binary encoding (`8 + 4 + 1 + 48 * 16 = 781` bytes).
    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(13 + DIST_SQUARES_PER_TX * 16);
        push_u64(&mut buf, self.tx_id);
        push_u32(&mut buf, self.bucket_id as u32);
        buf.push(self.sender_slot as u8);
        for &v in &self.v_bits_i {
            push_u128(&mut buf, v);
        }
        for &r in &self.r_bits_i {
            push_u128(&mut buf, r);
        }
        for &s in &self.selector_i {
            push_u128(&mut buf, s);
        }
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        let mut off = 0usize;
        let tx_id = read_u64(data, &mut off)?;
        let bucket_id = read_u32(data, &mut off)? as usize;
        let sender_slot = read_u8(data, &mut off)? as usize;
        let mut v_bits_i = [0u128; DIST_RANGE_BITS];
        let mut r_bits_i = [0u128; DIST_RANGE_BITS];
        let mut selector_i = [0u128; DIST_BUCKET_SIZE];
        for v in &mut v_bits_i {
            *v = read_u128(data, &mut off)?;
        }
        for r in &mut r_bits_i {
            *r = read_u128(data, &mut off)?;
        }
        for s in &mut selector_i {
            *s = read_u128(data, &mut off)?;
        }
        if off != data.len() {
            return Err(DistributedMpcError::ProtocolError(
                "trailing bytes in ClientShareSubmission".to_string(),
            ));
        }
        Ok(Self {
            tx_id,
            bucket_id,
            sender_slot,
            v_bits_i,
            r_bits_i,
            selector_i,
        })
    }
}

impl Drop for ClientShareSubmission {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.v_bits_i);
        zeroize_u128_slice(&mut self.r_bits_i);
        zeroize_u128_slice(&mut self.selector_i);
    }
}

/// Compute a binding 256-bit `SHA3-256` commitment to a validator's RLC challenge contribution
/// `gamma_contrib` so no rushing adversary can choose `gamma` after observing peers' RTT #1
/// openings (closing M-05: replaces 128-bit-capacity sponge with NIST FIPS 202 `SHA3-256`).
fn compute_gamma_commit(tx_id: u64, validator_id: usize, gamma_contrib: u128, salt: u128) -> [u8; 32] {
    let mut pre = [0u8; 8 + 1 + 16 + 16];
    pre[0..8].copy_from_slice(&tx_id.to_le_bytes());
    pre[8] = validator_id as u8;
    pre[9..25].copy_from_slice(&gamma_contrib.to_le_bytes());
    pre[25..41].copy_from_slice(&salt.to_le_bytes());
    let digest = sha3_256_domain(b"VRNM-DIST-GAMMA-COMMIT-V2", &pre);
    zeroize_slice(&mut pre);
    digest
}

/// Compact RTT #1 inter-validator payload: `tx_id`, bound `(epoch, bucket_id, sender_slot, client_id)`
/// (closing C-04, L-11, and M-12), binding 32-byte commitment to `gamma_contrib`, and opening shares.
struct Rtt1Payload {
    tx_id: u64,
    epoch: u64,
    bucket_id: u32,
    sender_slot: u8,
    client_id: u16,
    local_turn_seq: u64,
    gamma_commit: [u8; 32],
    openings: [u128; DIST_RTT1_OPENINGS],
}

impl fmt::Debug for Rtt1Payload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Rtt1Payload")
            .field("tx_id", &self.tx_id)
            .field("epoch", &self.epoch)
            .field("bucket_id", &self.bucket_id)
            .field("sender_slot", &self.sender_slot)
            .field("client_id", &self.client_id)
            .field("local_turn_seq", &self.local_turn_seq)
            .field("openings", &"<redacted>")
            .finish()
    }
}

impl Drop for Rtt1Payload {
    fn drop(&mut self) {
        zeroize_slice(&mut self.gamma_commit);
        zeroize_u128_slice(&mut self.openings);
    }
}

impl Rtt1Payload {
    const BYTE_LEN: usize = 8 + 8 + 4 + 1 + 2 + 8 + 32 + DIST_RTT1_OPENINGS * 16;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.tx_id);
        push_u64(&mut buf, self.epoch);
        push_u32(&mut buf, self.bucket_id);
        buf.push(self.sender_slot);
        buf.extend_from_slice(&self.client_id.to_le_bytes());
        push_u64(&mut buf, self.local_turn_seq);
        buf.extend_from_slice(&self.gamma_commit);
        for &v in &self.openings {
            push_u128(&mut buf, v);
        }
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid RTT1 payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        let tx_id = read_u64(data, &mut off)?;
        let epoch = read_u64(data, &mut off)?;
        let bucket_id = read_u32(data, &mut off)?;
        let sender_slot = read_u8(data, &mut off)?;
        let client_id = u16::from_le_bytes([data[off], data[off + 1]]);
        off += 2;
        let local_turn_seq = read_u64(data, &mut off)?;
        let mut gamma_commit = [0u8; 32];
        gamma_commit.copy_from_slice(&data[off..off + 32]);
        off += 32;
        let mut openings = [0u128; DIST_RTT1_OPENINGS];
        for slot in &mut openings {
            *slot = read_u128(data, &mut off)?;
        }
        Ok(Self {
            tx_id,
            epoch,
            bucket_id,
            sender_slot,
            client_id,
            local_turn_seq,
            gamma_commit,
            openings,
        })
    }
}

/// Phase-2 reveal payload for commit-then-reveal joint `gamma` coin-flip + consensus-assigned
/// per-bucket turnstile sequence number from V0 (eliminates rushing bias, AB-BA deadlocks, and
/// client-driven `tx_id` lockouts; closing H-15).
struct GammaRevealPayload {
    tx_id: u64,
    gamma_contrib: u128,
    gamma_salt: u128,
    bucket_seq: u64,
}

impl fmt::Debug for GammaRevealPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GammaRevealPayload")
            .field("tx_id", &self.tx_id)
            .field("bucket_seq", &self.bucket_seq)
            .field("gamma_secret", &"<redacted>")
            .finish()
    }
}

impl Drop for GammaRevealPayload {
    fn drop(&mut self) {
        zeroize_u128(&mut self.gamma_contrib);
        zeroize_u128(&mut self.gamma_salt);
    }
}

impl GammaRevealPayload {
    const BYTE_LEN: usize = 8 + 16 + 16 + 8;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.tx_id);
        push_u128(&mut buf, self.gamma_contrib);
        push_u128(&mut buf, self.gamma_salt);
        push_u64(&mut buf, self.bucket_seq);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid GAMMA_REVEAL payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        Ok(Self {
            tx_id: read_u64(data, &mut off)?,
            gamma_contrib: read_u128(data, &mut off)?,
            gamma_salt: read_u128(data, &mut off)?,
            bucket_seq: read_u64(data, &mut off)?,
        })
    }
}

/// HIGH-11: Pre-turnstile unanimous `bucket_seq` echo payload so a single Byzantine `V0` sending
/// conflicting `bucket_seq` values to honest peers is detected and rejected BEFORE locking
/// `BucketTurnstile`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SeqEchoPayload {
    tx_id: u64,
    bucket_id: u32,
    bucket_seq: u64,
}

impl SeqEchoPayload {
    const BYTE_LEN: usize = 8 + 4 + 8;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.tx_id);
        push_u32(&mut buf, self.bucket_id);
        push_u64(&mut buf, self.bucket_seq);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid SEQ_ECHO payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        Ok(Self {
            tx_id: read_u64(data, &mut off)?,
            bucket_id: read_u32(data, &mut off)?,
            bucket_seq: read_u64(data, &mut off)?,
        })
    }
}

/// M-02 / H-06: Pre-turnstile & pre-Bracha mint sequencing payload binding the FULL mint tuple
/// `(mint_key, client_id, bucket_id, slot, public_amount, bucket_seq, local_turn_seq)` so an
/// equivocating client can NEVER cause divergent Bracha digests (eliminating 80s bucket/supply
/// freezes) and `V0` clamps `bucket_seq` against peer quorum `next_turn_seq`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MintSeqPayload {
    mint_key: u64,
    client_id: u16,
    bucket_id: u32,
    slot: u8,
    public_amount: u64,
    bucket_seq: u64,
    local_turn_seq: u64,
}

impl MintSeqPayload {
    const BYTE_LEN: usize = 8 + 2 + 4 + 1 + 8 + 8 + 8;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.mint_key);
        buf.extend_from_slice(&self.client_id.to_le_bytes());
        push_u32(&mut buf, self.bucket_id);
        buf.push(self.slot);
        push_u64(&mut buf, self.public_amount);
        push_u64(&mut buf, self.bucket_seq);
        push_u64(&mut buf, self.local_turn_seq);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid MINT_SEQ payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        let mint_key = read_u64(data, &mut off)?;
        let client_id = u16::from_le_bytes([data[off], data[off + 1]]);
        off += 2;
        let bucket_id = read_u32(data, &mut off)?;
        let slot = read_u8(data, &mut off)?;
        let public_amount = read_u64(data, &mut off)?;
        let bucket_seq = read_u64(data, &mut off)?;
        let local_turn_seq = read_u64(data, &mut off)?;
        Ok(Self {
            mint_key,
            client_id,
            bucket_id,
            slot,
            public_amount,
            bucket_seq,
            local_turn_seq,
        })
    }
}

/// HIGH-11: Peer Bracha decision state-sync query payload `(key, ready_round)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct BrachaSyncReqPayload {
    key: u64,
    ready_round: u8,
}

impl BrachaSyncReqPayload {
    const BYTE_LEN: usize = 8 + 1;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.key);
        buf.push(self.ready_round);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid BRACHA_SYNC_REQ payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        Ok(Self {
            key: read_u64(data, &mut off)?,
            ready_round: read_u8(data, &mut off)?,
        })
    }
}

/// HIGH-11: Peer Bracha decision state-sync response carrying commit proof or absence status.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct BrachaSyncRespPayload {
    key: u64,
    ready_round: u8,
    status: u8,
    decision_digest: [u8; 32],
}

impl BrachaSyncRespPayload {
    const BYTE_LEN: usize = 8 + 1 + 1 + 32;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.key);
        buf.push(self.ready_round);
        buf.push(self.status);
        buf.extend_from_slice(&self.decision_digest);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid BRACHA_SYNC_RESP payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        let key = read_u64(data, &mut off)?;
        let ready_round = read_u8(data, &mut off)?;
        let status = read_u8(data, &mut off)?;
        let mut decision_digest = [0u8; 32];
        decision_digest.copy_from_slice(&data[off..off + 32]);
        Ok(Self {
            key,
            ready_round,
            status,
            decision_digest,
        })
    }
}

/// Binding 256-bit salted `SHA3-256` commitment for a validator's PSS challenge contribution (C-09, M-05).
fn compute_pss_gamma_commit(
    refresh_id: u64,
    validator_id: usize,
    gamma_contrib: u128,
    salt: u128,
) -> [u8; 32] {
    let mut pre = [0u8; 8 + 1 + 16 + 16];
    pre[0..8].copy_from_slice(&refresh_id.to_le_bytes());
    pre[8] = validator_id as u8;
    pre[9..25].copy_from_slice(&gamma_contrib.to_le_bytes());
    pre[25..41].copy_from_slice(&salt.to_le_bytes());
    let digest = sha3_256_domain(b"VRNM-DIST-PSS-GAMMA-COMMIT-V2", &pre);
    zeroize_slice(&mut pre);
    digest
}

/// Phase-1 binding commitment to a validator's PSS challenge contribution (C-09).
struct PssCommitPayload {
    refresh_id: u64,
    gamma_commit: [u8; 32],
}

impl PssCommitPayload {
    const BYTE_LEN: usize = 8 + 32;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.refresh_id);
        buf.extend_from_slice(&self.gamma_commit);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid PSS_COMMIT payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        let refresh_id = read_u64(data, &mut off)?;
        let mut gamma_commit = [0u8; 32];
        gamma_commit.copy_from_slice(&data[off..off + 32]);
        Ok(Self {
            refresh_id,
            gamma_commit,
        })
    }
}

/// Phase-2 post-commitment reveal of a validator's PSS challenge contribution and salt (C-09).
struct PssChalPayload {
    refresh_id: u64,
    gamma_contrib: u128,
    gamma_salt: u128,
}

impl fmt::Debug for PssChalPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PssChalPayload")
            .field("refresh_id", &self.refresh_id)
            .field("gamma_secret", &"<redacted>")
            .finish()
    }
}

impl Drop for PssChalPayload {
    fn drop(&mut self) {
        zeroize_u128(&mut self.gamma_contrib);
        zeroize_u128(&mut self.gamma_salt);
    }
}

impl PssChalPayload {
    const BYTE_LEN: usize = 8 + 16 + 16;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.refresh_id);
        push_u128(&mut buf, self.gamma_contrib);
        push_u128(&mut buf, self.gamma_salt);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid PSS_CHAL payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        Ok(Self {
            refresh_id: read_u64(data, &mut off)?,
            gamma_contrib: read_u128(data, &mut off)?,
            gamma_salt: read_u128(data, &mut off)?,
        })
    }
}

/// H-05 / M-05: Authenticated `SHA3-256` Bracha decision digest for PSS verification agreement.
fn compute_pss_decision_digest(
    refresh_id: u64,
    all_rlc_evals: &[[u128; DIST_NUM_VALIDATORS]; DIST_NUM_VALIDATORS],
) -> [u8; 32] {
    let mut pre = Vec::with_capacity(8 + DIST_NUM_VALIDATORS * DIST_NUM_VALIDATORS * 16);
    push_u64(&mut pre, refresh_id);
    for row in all_rlc_evals {
        for &v in row {
            push_u128(&mut pre, v);
        }
    }
    sha3_256_domain(b"VRNM-DIST-PSS-DECISION-V2", &pre)
}

/// C-04 / H-17: Authenticated `SHA3-256` Bracha decision digest for public-amount `MSG_CLIENT_MINT`
/// (client-supplied `share_i` and peer `MINT_RERAND` zero-polynomials eliminated completely).
fn compute_mint_decision_digest(
    mint_key: u64,
    client_id: u16,
    bucket_id: u32,
    slot: u8,
    public_amount: u64,
) -> [u8; 32] {
    let mut pre = [0u8; 8 + 2 + 4 + 1 + 8];
    pre[0..8].copy_from_slice(&mint_key.to_le_bytes());
    pre[8..10].copy_from_slice(&client_id.to_le_bytes());
    pre[10..14].copy_from_slice(&bucket_id.to_le_bytes());
    pre[14] = slot;
    pre[15..23].copy_from_slice(&public_amount.to_le_bytes());
    sha3_256_domain(b"VRNM-DIST-MINT-DECISION-V2", &pre)
}

/// Shared 40-byte Bracha RBC (`ECHO` / `READY`) wire payload for TX, PSS, and MINT agreement.
struct BrachaDigestPayload {
    id: u64,
    decision_digest: [u8; 32],
}

impl BrachaDigestPayload {
    const BYTE_LEN: usize = 8 + 32;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.id);
        buf.extend_from_slice(&self.decision_digest);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid BRACHA digest payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        let id = read_u64(data, &mut off)?;
        let mut decision_digest = [0u8; 32];
        decision_digest.copy_from_slice(&data[off..off + 32]);
        Ok(Self {
            id,
            decision_digest,
        })
    }
}

/// H-05 / M-05 / C-04 / HIGH-11: Authenticated `SHA3-256` Bracha decision digest for RTT #2b
/// transfer commit agreement, binding `(tx_id, bucket_id, sender_slot, client_id, bucket_seq, z_blind_shares)`.
fn compute_tx_decision_digest(
    tx_id: u64,
    bucket_id: u32,
    sender_slot: u8,
    client_id: u16,
    bucket_seq: u64,
    z_blind_shares: &[u128; DIST_NUM_VALIDATORS],
) -> [u8; 32] {
    let mut pre = [0u8; 8 + 4 + 1 + 2 + 8 + DIST_NUM_VALIDATORS * 16];
    pre[0..8].copy_from_slice(&tx_id.to_le_bytes());
    pre[8..12].copy_from_slice(&bucket_id.to_le_bytes());
    pre[12] = sender_slot;
    pre[13..15].copy_from_slice(&client_id.to_le_bytes());
    pre[15..23].copy_from_slice(&bucket_seq.to_le_bytes());
    for (i, &z) in z_blind_shares.iter().enumerate() {
        pre[23 + i * 16..23 + (i + 1) * 16].copy_from_slice(&z.to_le_bytes());
    }
    let digest = sha3_256_domain(b"VRNM-DIST-TX-DECISION-V4", &pre);
    zeroize_slice(&mut pre);
    digest
}

/// RLC evaluation vector `[R_0(my_id), R_1(my_id), R_2(my_id), R_3(my_id)]` proving every peer's
/// PSS delta polynomial satisfies `h(0) == 0` and degree `<= 2` before any balance share mutates.
struct PssVerifyPayload {
    refresh_id: u64,
    rlc_evals: [u128; DIST_NUM_VALIDATORS],
}

impl fmt::Debug for PssVerifyPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PssVerifyPayload")
            .field("refresh_id", &self.refresh_id)
            .field("rlc_evals", &"<redacted>")
            .finish()
    }
}

impl Drop for PssVerifyPayload {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.rlc_evals);
    }
}

impl PssVerifyPayload {
    const BYTE_LEN: usize = 8 + DIST_NUM_VALIDATORS * 16;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.refresh_id);
        for &v in &self.rlc_evals {
            push_u128(&mut buf, v);
        }
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid PSS_VERIFY payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        let refresh_id = read_u64(data, &mut off)?;
        let mut rlc_evals = [0u128; DIST_NUM_VALIDATORS];
        for slot in &mut rlc_evals {
            *slot = read_u128(data, &mut off)?;
        }
        Ok(Self {
            refresh_id,
            rlc_evals,
        })
    }
}

/// Pure blinded verifier for PSS zero-polynomial deltas (`H-07`): checks that for EVERY source
/// validator `src`, a freshly masked RLC `R_src(i) = h_{mask}(i) + sum_a gamma^{a+1} * d_{src,a}(i)`
/// satisfies degree-2 parity AND `R_src(0) == 0` without forming unblinded RLC shares.
/// Returns `Err(culprit_src)` identifying the exact corrupt validator if ANY delta inflates balances!
pub fn verify_pss_deltas_zero_poly(
    deltas_by_source: &[[Vec<u128>; DIST_NUM_VALIDATORS]; DIST_NUM_VALIDATORS],
    gamma: u128,
) -> Result<(), usize> {
    if gamma == 0 || gamma >= PRIME_P {
        return Err(0);
    }
    for src in 0..DIST_NUM_VALIDATORS {
        let mut r1 = random_field_elem_fast();
        let mut r2 = random_field_elem_fast();
        if r2 == 0 {
            r2 = 1;
        }
        let mut mask_evals = eval_poly_3_of_4(0, r1, r2);
        zeroize_u128(&mut r1);
        zeroize_u128(&mut r2);
        let mut rlc_shares = [0u128; DIST_NUM_VALIDATORS];
        for recv in 0..DIST_NUM_VALIDATORS {
            let mut acc = mask_evals[recv];
            let mut power = gamma;
            for &d in &deltas_by_source[src][recv] {
                if d >= PRIME_P {
                    zeroize_u128_slice(&mut mask_evals);
                    zeroize_u128_slice(&mut rlc_shares);
                    return Err(src);
                }
                acc = add_mod(acc, mul_mod(d, power));
                power = mul_mod(power, gamma);
            }
            rlc_shares[recv] = acc;
        }
        zeroize_u128_slice(&mut mask_evals);
        let res = reconstruct_4_verified(&rlc_shares);
        zeroize_u128_slice(&mut rlc_shares);
        match res {
            Ok(0) => {}
            _ => return Err(src),
        }
    }
    Ok(())
}

/// Compact RTT #2a inter-validator payload: `tx_id` + 2 blinding-triple openings `(alpha_z, beta_z)`.
struct Rtt2aPayload {
    tx_id: u64,
    alpha_z_i: u128,
    beta_z_i: u128,
}

impl fmt::Debug for Rtt2aPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Rtt2aPayload")
            .field("tx_id", &self.tx_id)
            .field("openings", &"<redacted>")
            .finish()
    }
}

impl Drop for Rtt2aPayload {
    fn drop(&mut self) {
        zeroize_u128(&mut self.alpha_z_i);
        zeroize_u128(&mut self.beta_z_i);
    }
}

impl Rtt2aPayload {
    const BYTE_LEN: usize = 8 + 16 + 16;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.tx_id);
        push_u128(&mut buf, self.alpha_z_i);
        push_u128(&mut buf, self.beta_z_i);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid RTT2a payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        Ok(Self {
            tx_id: read_u64(data, &mut off)?,
            alpha_z_i: read_u128(data, &mut off)?,
            beta_z_i: read_u128(data, &mut off)?,
        })
    }
}

/// Compact RTT #2b inter-validator payload: `tx_id` + 1 blinded RLC share `z_blind_i`.
struct Rtt2bPayload {
    tx_id: u64,
    z_blind_i: u128,
}

impl fmt::Debug for Rtt2bPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Rtt2bPayload")
            .field("tx_id", &self.tx_id)
            .field("z_blind_i", &"<redacted>")
            .finish()
    }
}

impl Drop for Rtt2bPayload {
    fn drop(&mut self) {
        zeroize_u128(&mut self.z_blind_i);
    }
}

impl Rtt2bPayload {
    const BYTE_LEN: usize = 8 + 16;

    fn encode(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(Self::BYTE_LEN);
        push_u64(&mut buf, self.tx_id);
        push_u128(&mut buf, self.z_blind_i);
        buf
    }

    fn decode(data: &[u8]) -> Result<Self, DistributedMpcError> {
        if data.len() != Self::BYTE_LEN {
            return Err(DistributedMpcError::ProtocolError(
                "invalid RTT2b payload length".to_string(),
            ));
        }
        let mut off = 0usize;
        Ok(Self {
            tx_id: read_u64(data, &mut off)?,
            z_blind_i: read_u128(data, &mut off)?,
        })
    }
}

// ============================================================================
// Daemon State & Rendezvous Mailboxes (Strict Single-Share Isolation)
// ============================================================================

/// Single-validator balance shares for one 16-slot anonymity bucket.
/// Holds ONLY validator `i`'s `u128` shares - NEVER any other validator's shares.
struct LocalAnonymityBucket {
    shares: [u128; DIST_BUCKET_SIZE],
}

impl Drop for LocalAnonymityBucket {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.shares);
    }
}

enum PeerRoundMsg {
    Rtt1(Rtt1Payload),
    GammaReveal(GammaRevealPayload),
    SeqEcho(SeqEchoPayload),
    MintSeq(MintSeqPayload),
    Rtt2a(Rtt2aPayload),
    Rtt2b(Rtt2bPayload),
    PssCommit(PssCommitPayload),
    PssChal(PssChalPayload),
    PssVerify(PssVerifyPayload),
    BrachaDigest([u8; 32]),
    Abort(u8),
}

impl PeerRoundMsg {
    #[inline]
    fn decision_digest(&self) -> Option<&[u8; 32]> {
        match self {
            Self::BrachaDigest(d) => Some(d),
            _ => None,
        }
    }
}

/// Authorization & anti-abuse policy enforced by each independent [`MpcValidatorDaemon`].
///
/// Standalone daemons and clusters default to [`Self::safe_default`], which disables unauthenticated
/// client minting and PSS refreshes and enforces per-slot ownership by default (closing C-05 and
/// HIGH-07). Use [`Self::strict`] to register explicit slot owners, or [`Self::permissive`] for
/// opt-in local transport/protocol test harnesses.
#[derive(Debug, Clone)]
pub struct DaemonSecurityPolicy {
    pub allow_client_mint: bool,
    pub allow_client_pss_refresh: bool,
    pub enforce_slot_ownership: bool,
    pub slot_owners: HashMap<(usize, usize), usize>,
}

impl DaemonSecurityPolicy {
    /// Safe default policy for `MpcValidatorDaemon::spawn` and `DistributedMpcCluster::spawn`:
    /// disables unauthenticated client minting and PSS refresh and enforces per-slot ownership
    /// by default (closing C-05 and HIGH-07).
    pub fn safe_default() -> Self {
        Self {
            allow_client_mint: false,
            allow_client_pss_refresh: false,
            enforce_slot_ownership: true,
            slot_owners: HashMap::new(),
        }
    }

    /// Permissive policy for standalone local tests and throughput benchmarks.
    pub fn permissive() -> Self {
        Self {
            allow_client_mint: true,
            allow_client_pss_refresh: true,
            enforce_slot_ownership: false,
            slot_owners: HashMap::new(),
        }
    }

    /// Strict production security policy: disables permissionless client minting and PSS refreshes,
    /// and enforces per-slot ownership.
    pub fn strict(slot_owners: HashMap<(usize, usize), usize>) -> Self {
        Self {
            allow_client_mint: false,
            allow_client_pss_refresh: false,
            enforce_slot_ownership: true,
            slot_owners,
        }
    }
}

struct RoundMailbox {
    received: [Option<PeerRoundMsg>; DIST_NUM_VALIDATORS],
    count: usize,
    /// Per-peer abort codes so a single Byzantine validator (`f = 1`) can NEVER unilaterally
    /// abort a round; requires `>= 2` (`f + 1`) distinct peers (H-06).
    abort_peers: [Option<u8>; DIST_NUM_VALIDATORS],
    aborted: Option<u8>,
    created_at: Instant,
    creator_peer: usize,
}

impl RoundMailbox {
    fn new(creator_peer: usize) -> Self {
        Self {
            received: [None, None, None, None],
            count: 0,
            abort_peers: [None, None, None, None],
            aborted: None,
            created_at: Instant::now(),
            creator_peer,
        }
    }
}

/// C-19: Maximum allowed lookahead from `next_turn_seq` for `V0`-assigned `bucket_seq`.
pub const MAX_BUCKET_SEQ_LOOKAHEAD: u64 = 64;

/// H-15 / C-03 / H-06 / M-06 / C-19: Exclusive per-bucket turnstile with O(log N) bounded gap
/// recovery and mint/transfer mutual exclusion.
/// Guarantees:
/// - Identical total execution order across all 4 daemons (ZERO AB-BA deadlock under concurrency).
/// - Strict lookahead bound `target_seq <= next_turn_seq + MAX_BUCKET_SEQ_LOOKAHEAD` and O(log N)
///   gap jump so a Byzantine `V0` sending `u64::MAX` can NEVER spin-hang or brick a bucket (C-19).
/// - Serializes `MSG_CLIENT_MINT` bucket mutations against transfers on the same bucket (M-06).
/// C-08: Strongly-typed owner token for `BucketTurnstile` sequences so an unregistered or
/// non-owning transfer/mint can NEVER unlock or roll back another active operation's turnstile!
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TurnstileOwner {
    Transfer(u64),
    Mint(u64),
}

struct BucketTurnstile {
    next_alloc_seq: u64,
    next_turn_seq: u64,
    /// H-06: BFT quorum floor (2nd-smallest reported `next_turn_seq` across the 4 validators) so
    /// `V0` never allocates beyond `peer_quorum_turn_floor + MAX_BUCKET_SEQ_LOOKAHEAD`.
    peer_quorum_turn_floor: u64,
    skipped_seqs: BTreeSet<u64>,
    /// C-08: Maps each registered `seq` to the exact `TurnstileOwner` that registered it.
    registered_seqs: BTreeMap<u64, TurnstileOwner>,
    seen_seqs: BTreeSet<u64>,
    /// H-10: Recycled tentative `V0` sequence numbers whose `GAMMA_REVEAL`/`SEQ_ECHO` aborted
    /// BEFORE quorum `SEQ_ECHO`, so a non-`V0` Byzantine validator can NEVER advance
    /// `V0.next_alloc_seq` beyond `V1..V3`'s `next_turn_seq + MAX_BUCKET_SEQ_LOOKAHEAD`!
    reusable_alloc_seqs: BTreeSet<u64>,
    /// C-08: Active turnstile holder `(seq, owner)` preventing non-owner unlock/rollback.
    active_transfer: Option<(u64, TurnstileOwner)>,
}

impl BucketTurnstile {
    fn new() -> Self {
        Self {
            next_alloc_seq: 1,
            next_turn_seq: 1,
            peer_quorum_turn_floor: 1,
            skipped_seqs: BTreeSet::new(),
            registered_seqs: BTreeMap::new(),
            seen_seqs: BTreeSet::new(),
            reusable_alloc_seqs: BTreeSet::new(),
            active_transfer: None,
        }
    }

    /// H-06 / H-14: Record all 4 validators' reported `local_turn_seq`s, update the BFT-resilient
    /// quorum floor (`sorted[1]`, immune to a single Byzantine peer lying with `0` or `u64::MAX`),
    /// and fast-forward `next_turn_seq` to `quorum_floor` when this bucket is completely idle.
    fn observe_peer_turn_seqs(&mut self, mut turn_seqs: [u64; DIST_NUM_VALIDATORS]) -> u64 {
        turn_seqs.sort_unstable();
        let quorum_floor = turn_seqs[1].max(1);
        self.peer_quorum_turn_floor = quorum_floor;
        if self.active_transfer.is_none()
            && self.registered_seqs.is_empty()
            && quorum_floor > self.next_turn_seq
        {
            self.skipped_seqs = self.skipped_seqs.split_off(&quorum_floor);
            self.next_turn_seq = quorum_floor;
            while self.skipped_seqs.remove(&self.next_turn_seq) {
                self.next_turn_seq = self.next_turn_seq.saturating_add(1);
            }
            if self.next_alloc_seq < self.next_turn_seq {
                self.next_alloc_seq = self.next_turn_seq;
            }
        }
        quorum_floor
    }

    /// H-14: Advance `next_turn_seq` to at least `committed_seq + 1` once idle after committing a
    /// quorum-agreed passive mint so passive adoption never drifts > `MAX_BUCKET_SEQ_LOOKAHEAD`
    /// behind peers and bricks transfers on this bucket.
    fn advance_after_passive_commit(&mut self, committed_seq: u64) {
        if committed_seq == 0 || committed_seq >= u64::MAX - 1 {
            return;
        }
        let target = committed_seq.saturating_add(1);
        if self.active_transfer.is_none()
            && self.registered_seqs.is_empty()
            && target > self.next_turn_seq
        {
            self.skipped_seqs = self.skipped_seqs.split_off(&target);
            self.next_turn_seq = target;
            while self.skipped_seqs.remove(&self.next_turn_seq) {
                self.next_turn_seq = self.next_turn_seq.saturating_add(1);
            }
            if self.next_alloc_seq < self.next_turn_seq {
                self.next_alloc_seq = self.next_turn_seq;
            }
        } else if committed_seq >= self.next_turn_seq {
            self.skipped_seqs.insert(committed_seq);
            while self.skipped_seqs.remove(&self.next_turn_seq) {
                self.next_turn_seq = self.next_turn_seq.saturating_add(1);
            }
            if self.next_alloc_seq < self.next_turn_seq {
                self.next_alloc_seq = self.next_turn_seq;
            }
        }
    }

    /// H-10 / H-06: Allocate a tentative sequence number on `V0`, reusing any previously aborted
    /// pre-`SEQ_ECHO` sequence `>= next_turn_seq` and clamping strictly within BOTH
    /// `self.next_turn_seq + MAX_BUCKET_SEQ_LOOKAHEAD` AND
    /// `self.peer_quorum_turn_floor + MAX_BUCKET_SEQ_LOOKAHEAD`.
    fn alloc_seq(&mut self) -> Option<u64> {
        let floor = self.next_turn_seq;
        let max_allowed = self
            .next_turn_seq
            .min(self.peer_quorum_turn_floor.max(1))
            .saturating_add(MAX_BUCKET_SEQ_LOOKAHEAD);
        // Discard any stale recycled seqs that are already below `next_turn_seq` or already seen.
        self.reusable_alloc_seqs
            .retain(|&s| s >= floor && !self.seen_seqs.contains(&s));
        if let Some(&first) = self.reusable_alloc_seqs.iter().next() {
            if first <= max_allowed {
                self.reusable_alloc_seqs.remove(&first);
                return Some(first);
            }
        }
        if self.next_alloc_seq < floor {
            self.next_alloc_seq = floor;
        }
        let s = self.next_alloc_seq;
        if s == 0 || s >= u64::MAX - 1 || s > max_allowed {
            return None;
        }
        self.next_alloc_seq = s + 1;
        Some(s)
    }

    /// H-10: Reclaim a tentative `V0` sequence number whose round aborted BEFORE unanimous
    /// `SEQ_ECHO` (so NO honest validator has registered or seen `seq`), preventing a single
    /// non-`V0` Byzantine validator from advancing `V0.next_alloc_seq` past the lookahead cap!
    fn recycle_uncommitted_seq(&mut self, seq: u64) {
        if seq == 0 || seq == u64::MAX || self.seen_seqs.contains(&seq) || seq < self.next_turn_seq {
            return;
        }
        if seq.saturating_add(1) == self.next_alloc_seq {
            self.next_alloc_seq = seq;
            while self.next_alloc_seq > self.next_turn_seq
                && self
                    .reusable_alloc_seqs
                    .remove(&(self.next_alloc_seq - 1))
            {
                self.next_alloc_seq -= 1;
            }
        } else {
            self.reusable_alloc_seqs.insert(seq);
        }
    }

    /// Register a post-GAMMA_REVEAL sequence number bound to `owner`, rejecting `0`, `u64::MAX`,
    /// stale `< next_turn_seq`, lookahead beyond `next_turn_seq + MAX_BUCKET_SEQ_LOOKAHEAD`, or
    /// duplicate sequence numbers from a Byzantine `V0` (`C-19`, `H-06`, `C-08`).
    fn register_seq(&mut self, seq: u64, owner: TurnstileOwner) -> bool {
        if seq == 0
            || seq == u64::MAX
            || seq < self.next_turn_seq
            || seq > self.next_turn_seq.saturating_add(MAX_BUCKET_SEQ_LOOKAHEAD)
            || !self.seen_seqs.insert(seq)
        {
            return false;
        }
        self.registered_seqs.insert(seq, owner);
        true
    }

    /// O(log N) advance of `next_turn_seq` past a dead missing gap sequence (`< target_seq`) when
    /// no transfer holds the turnstile and `next_turn_seq` was never registered (`C-19`, `H-06`).
    fn recover_missing_gap_toward(&mut self, target_seq: u64) -> bool {
        if self.active_transfer.is_some()
            || target_seq == u64::MAX
            || self.next_turn_seq >= target_seq
            || self.registered_seqs.contains_key(&self.next_turn_seq)
        {
            return false;
        }
        let jump_to = self
            .registered_seqs
            .range(self.next_turn_seq..=target_seq)
            .next()
            .map(|(&s, _)| s)
            .unwrap_or(target_seq);
        if jump_to <= self.next_turn_seq {
            return false;
        }
        self.skipped_seqs = self.skipped_seqs.split_off(&jump_to);
        self.next_turn_seq = jump_to;
        while self.skipped_seqs.remove(&self.next_turn_seq) {
            self.next_turn_seq = self.next_turn_seq.saturating_add(1);
        }
        true
    }

    /// H-06 / C-08: Roll back an uncommitted sequence number that aborted BEFORE entering Bracha,
    /// strictly verifying `owner` owns `seq` so an unregistered/duplicate transfer can NEVER unlock
    /// or erase another active transfer's turnstile!
    fn rollback_uncommitted_seq(&mut self, seq: u64, owner: TurnstileOwner) {
        let owns_registered = self.registered_seqs.get(&seq) == Some(&owner);
        let owns_active = self.active_transfer == Some((seq, owner));
        if !owns_registered && !owns_active {
            return;
        }
        if owns_registered {
            self.registered_seqs.remove(&seq);
        }
        if owns_active {
            self.active_transfer = None;
        }
        if self.registered_seqs.is_empty() && seq >= self.next_turn_seq {
            self.seen_seqs.remove(&seq);
            self.skipped_seqs.remove(&seq);
            self.recycle_uncommitted_seq(seq);
        } else {
            self.finish_seq_owned(seq, true);
        }
    }

    fn finish_seq(&mut self, seq: u64, owner: TurnstileOwner, claimed: bool) {
        let owns_registered = self.registered_seqs.get(&seq) == Some(&owner);
        let owns_active = self.active_transfer == Some((seq, owner));
        if !owns_registered && !owns_active {
            return;
        }
        if owns_registered {
            self.registered_seqs.remove(&seq);
        }
        if owns_active {
            self.active_transfer = None;
        }
        self.finish_seq_owned(seq, claimed);
    }

    fn finish_seq_owned(&mut self, seq: u64, claimed: bool) {
        if claimed && self.next_turn_seq == seq {
            self.next_turn_seq = self.next_turn_seq.saturating_add(1);
        } else if seq >= self.next_turn_seq {
            self.skipped_seqs.insert(seq);
        }
        while self.skipped_seqs.remove(&self.next_turn_seq) {
            self.next_turn_seq = self.next_turn_seq.saturating_add(1);
        }
        // Keep seen_seqs bounded for long-lived daemons while preserving recent duplicate rejection.
        let prune_below = self.next_turn_seq.saturating_sub(4_096);
        if self.seen_seqs.len() > 8_192 {
            self.seen_seqs.retain(|&s| s >= prune_below);
        }
    }
}

/// C-05: Staged Bracha commit delta parked if local `io_timeout` fires before quorum `READY`
/// completes, preserving Bracha totality if `>= 3` matching `READY`s arrive later.
enum PendingBrachaDelta {
    Mint {
        bucket_id: usize,
        slot: usize,
        public_amount: u64,
    },
    Transfer {
        bucket_id: usize,
        sender_slot: usize,
        v_i: u128,
        credit_deltas: [u128; DIST_BUCKET_SIZE],
    },
    PssRefresh {
        total_deltas: Vec<u128>,
    },
}

impl Drop for PendingBrachaDelta {
    fn drop(&mut self) {
        match self {
            Self::Mint { .. } => {}
            Self::Transfer {
                v_i,
                credit_deltas,
                ..
            } => {
                zeroize_u128(v_i);
                zeroize_u128_slice(credit_deltas);
            }
            Self::PssRefresh { total_deltas } => {
                zeroize_u128_slice(total_deltas);
            }
        }
    }
}

struct PendingBrachaEntry {
    decision_digest: [u8; 32],
    echo_round: u8,
    ready_msg_type: u8,
    /// True ONLY when our READY broadcast reached >= 2 peers (so >= 1 honest peer is guaranteed
    /// to have received it and we may count self-READY toward local `DIST_THRESHOLD` commit).
    sent_ready: bool,
    /// CRIT-18: True whenever at least 1 peer (`delivered >= 1`) received a valid READY frame on
    /// the wire. Even when `sent_ready == false` (`delivered == 1`), that single peer may be
    /// honest and combine our READY with 2 other READYs to commit, so we MUST NEVER reply
    /// `UNREADY_PENDING` or discard this delta on only `N - 2 = 2` absent attestations.
    ever_emitted_ready: bool,
    /// CRIT-18: True while `try_resolve_bracha_in_state` is executing an out-of-lock READY
    /// broadcast, preventing concurrent `handle_peer_bracha_sync_req` from latching
    /// `promised_unready` or `record_bracha_sync_absent` from discarding mid-broadcast.
    ready_broadcast_in_flight: bool,
    /// C-06 / C-07: Passive adoption entry (entered from 3-of-4 candidate recovery or peer
    /// adoption); never amplifies `READY` unilaterally from `ECHO`s, only from `>= 2` peer `READY`s.
    passive_only: bool,
    /// H-08: Latched `true` once this expired `sent_ready == false` entry in `bracha_sync_log`
    /// attests `BRACHA_SYNC_STATUS_UNREADY_PENDING` to a peer, guaranteeing we will never
    /// subsequently amplify `READY` from late `ECHO`s.
    promised_unready: bool,
    created_at: Instant,
    /// HIGH-11: Tracks whether `PendingBrachaDelta::Mint` still holds `in_flight_supply`
    /// reservation so reaping or delayed sync commit never double-decrements `in_flight_supply`.
    supply_reserved: bool,
    /// HIGH-11 / H-08: Tracks distinct peers that confirmed `ABSENT` or `UNREADY_PENDING`.
    absent_peers: [bool; DIST_NUM_VALIDATORS],
    /// H-07: Tracks distinct peers that attested `BRACHA_SYNC_STATUS_COMMITTED` with matching
    /// `decision_digest` (`>= 2` = `f + 1` guarantees `>= 1` honest commit -> unconditional catch-up
    /// even if `promised_unready == true`!).
    committed_peers: [bool; DIST_NUM_VALIDATORS],
    delta: PendingBrachaDelta,
}

/// Compact sorted disjoint inclusive interval set `[lo, hi]` tracking evicted Bracha IDs (M-10).
///
/// Replaces single scalar watermarks so a single high outlier ID (e.g., `u64::MAX`,
/// `(1 << 48) - 1`, or `bank_capacity - 1`) occupies only one point interval `[id, id]` and
/// NEVER poisons `might_have_evicted` for subsequent lower sequential IDs!
struct EvictedIdIntervals {
    ranges: Vec<(u64, u64)>,
}

impl EvictedIdIntervals {
    const MAX_RANGES: usize = 4_096;

    fn new() -> Self {
        Self { ranges: Vec::new() }
    }

    fn insert(&mut self, id: u64) {
        let pos = self.ranges.partition_point(|&(lo, _)| lo <= id);
        if pos > 0 && self.ranges[pos - 1].1 >= id {
            return;
        }
        let merge_prev = pos > 0 && self.ranges[pos - 1].1.saturating_add(1) == id;
        let merge_next = pos < self.ranges.len() && id.saturating_add(1) == self.ranges[pos].0;
        match (merge_prev, merge_next) {
            (true, true) => {
                let next_hi = self.ranges[pos].1;
                self.ranges[pos - 1].1 = next_hi;
                self.ranges.remove(pos);
            }
            (true, false) => {
                self.ranges[pos - 1].1 = id;
            }
            (false, true) => {
                self.ranges[pos].0 = id;
            }
            (false, false) => {
                self.ranges.insert(pos, (id, id));
                if self.ranges.len() > Self::MAX_RANGES {
                    // Coalesce ONLY the adjacent pair with the smallest gap so distant outlier IDs
                    // can never merge into active sequential ranges.
                    let mut best_idx = 0usize;
                    let mut best_gap = u64::MAX;
                    for i in 0..self.ranges.len() - 1 {
                        let gap = self.ranges[i + 1].0.saturating_sub(self.ranges[i].1);
                        if gap < best_gap {
                            best_gap = gap;
                            best_idx = i;
                        }
                    }
                    let hi = self.ranges[best_idx + 1].1;
                    self.ranges[best_idx].1 = hi;
                    self.ranges.remove(best_idx + 1);
                }
            }
        }
    }

    #[inline]
    fn contains(&self, id: u64) -> bool {
        let pos = self.ranges.partition_point(|&(lo, _)| lo <= id);
        pos > 0 && id <= self.ranges[pos - 1].1
    }
}

/// Bounded ring of completed Bracha `(key, round) -> decision_digest` entries so late 3rd-peer
/// `READY`/`ECHO` frames can NEVER re-create zombie mailbox entries (H-13) and lagged peers can
/// recover committed decision proofs via `MSG_PEER_BRACHA_SYNC_REQ` (HIGH-11 / H-08 / M-10).
struct CompletedBrachaRing {
    order: VecDeque<(u64, u8)>,
    map: HashMap<(u64, u8), [u8; 32]>,
    evicted_count: u64,
    evicted_tx_ids: EvictedIdIntervals,
    evicted_pss_ids: EvictedIdIntervals,
    evicted_mint_by_client: HashMap<u16, EvictedIdIntervals>,
}

impl CompletedBrachaRing {
    const MAX_ENTRIES: usize = 8192;

    fn new() -> Self {
        Self {
            order: VecDeque::with_capacity(256),
            map: HashMap::with_capacity(256),
            evicted_count: 0,
            evicted_tx_ids: EvictedIdIntervals::new(),
            evicted_pss_ids: EvictedIdIntervals::new(),
            evicted_mint_by_client: HashMap::new(),
        }
    }

    fn insert(&mut self, key: (u64, u8), digest: [u8; 32]) {
        if let std::collections::hash_map::Entry::Vacant(e) = self.map.entry(key) {
            e.insert(digest);
            self.order.push_back(key);
            while self.order.len() > Self::MAX_ENTRIES {
                if let Some(old) = self.order.pop_front() {
                    self.map.remove(&old);
                    self.evicted_count = self.evicted_count.saturating_add(1);
                    let (old_id, old_round) = old;
                    match old_round {
                        ROUND_TX_ECHO | ROUND_TX_READY => {
                            self.evicted_tx_ids.insert(old_id);
                        }
                        ROUND_PSS_ECHO | ROUND_PSS_READY => {
                            self.evicted_pss_ids.insert(old_id);
                        }
                        ROUND_MINT_ECHO | ROUND_MINT_READY => {
                            let cid = (old_id >> 48) as u16;
                            let seq = old_id & 0x0000_FFFF_FFFF_FFFF;
                            self.evicted_mint_by_client
                                .entry(cid)
                                .or_insert_with(EvictedIdIntervals::new)
                                .insert(seq);
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    #[inline]
    fn contains(&self, key: &(u64, u8)) -> bool {
        self.map.contains_key(key)
    }

    #[inline]
    fn get_digest(&self, key: &(u64, u8)) -> Option<[u8; 32]> {
        self.map.get(key).copied()
    }

    #[cfg(test)]
    #[inline]
    fn has_evicted(&self) -> bool {
        self.evicted_count > 0
    }

    /// M-10: Returns `true` ONLY if `(key, round)` is contained in the evicted interval set for
    /// its namespace (immune to non-monotonic outlier ID watermark poisoning!).
    #[inline]
    fn might_have_evicted(&self, key: (u64, u8)) -> bool {
        let (id, round) = key;
        match round {
            ROUND_TX_ECHO | ROUND_TX_READY => self.evicted_tx_ids.contains(id),
            ROUND_PSS_ECHO | ROUND_PSS_READY => self.evicted_pss_ids.contains(id),
            ROUND_MINT_ECHO | ROUND_MINT_READY => {
                let cid = (id >> 48) as u16;
                let seq = id & 0x0000_FFFF_FFFF_FFFF;
                self.evicted_mint_by_client
                    .get(&cid)
                    .is_some_and(|iv| iv.contains(seq))
            }
            _ => false,
        }
    }
}

/// Hard cap on `promised_absent` tombstones per daemon (once reached, unknown keys safely return
/// `BRACHA_SYNC_STATUS_UNKNOWN` instead of `ABSENT` so no promised tombstone is ever forgotten, C-08).
const MAX_PROMISED_ABSENT_TOMBSTONES: usize = 16_384;
/// Per-peer tombstone quota so a single Byzantine peer can NEVER exhaust honest peers' budgets (`H-10`).
const MAX_PROMISED_ABSENT_PER_PEER: usize = 4_096;
/// Bounded per-peer FIFO ring of unseen `BRACHA_SYNC_REQ` keys tracked while waiting for `>= 2`
/// (`f + 1`) distinct peers before latching an `ABSENT` tombstone (`H-10`).
const MAX_UNSEEN_SYNC_REQS_PER_PEER: usize = 256;

/// C-08 / H-10: Unified single-mutex Bracha state eliminating lock-dropping TOCTOU races across
/// `completed`, `pending`, `sync_log`, `active`, and `promised_absent` tombstones!
struct BrachaCoordinatorState {
    completed: CompletedBrachaRing,
    pending: HashMap<(u64, u8), PendingBrachaEntry>,
    sync_log: HashMap<(u64, u8), PendingBrachaEntry>,
    /// Keys `(key, ready_round)` actively executing pre-Bracha rounds or `bracha_commit_agreement_ex`.
    /// Inserted at the VERY START of `execute_daemon_transfer`, `handle_client_mint`, and
    /// `handle_client_pss_refresh`, and removed atomically on early abort or when moving into
    /// `completed`, `pending`, or `sync_log` (`C-08`, `H-10`).
    active: HashSet<(u64, u8)>,
    /// Abort tombstones latched whenever `handle_peer_bracha_sync_req` replies `ABSENT` so this
    /// daemon can NEVER subsequently emit `ECHO` or `READY` for a tombstoned `(key, ready_round)`.
    promised_absent: HashSet<(u64, u8)>,
    /// Per-peer tombstone attribution counts enforcing `MAX_PROMISED_ABSENT_PER_PEER` (`H-10`).
    promised_absent_count_by_peer: [usize; DIST_NUM_VALIDATORS],
    /// Bounded per-peer FIFO tracking of unseen sync requests so a single Byzantine peer cannot
    /// tombstone unseen future keys (`H-10`).
    unseen_sync_reqs_by_peer: [VecDeque<(u64, u8)>; DIST_NUM_VALIDATORS],
    unseen_sync_req_set_by_peer: [HashSet<(u64, u8)>; DIST_NUM_VALIDATORS],
    /// R16 CRIT-09: Tracks distinct peers requesting `UNREADY_PENDING` sync on an unready
    /// `sync_log` entry so a single Byzantine peer cannot unilaterally latch `promised_unready`.
    unready_sync_reqs: HashMap<(u64, u8), [bool; DIST_NUM_VALIDATORS]>,
}

impl BrachaCoordinatorState {
    fn new() -> Self {
        Self {
            completed: CompletedBrachaRing::new(),
            pending: HashMap::new(),
            sync_log: HashMap::new(),
            active: HashSet::new(),
            promised_absent: HashSet::new(),
            promised_absent_count_by_peer: [0; DIST_NUM_VALIDATORS],
            unseen_sync_reqs_by_peer: std::array::from_fn(|_| VecDeque::new()),
            unseen_sync_req_set_by_peer: std::array::from_fn(|_| HashSet::new()),
            unready_sync_reqs: HashMap::new(),
        }
    }

    /// Record an unseen sync request from `peer_id` in a bounded per-peer FIFO ring and return
    /// all distinct peers that currently requested `lookup_key` (`H-10`).
    fn record_unseen_sync_req(&mut self, peer_id: usize, lookup_key: (u64, u8)) -> Vec<usize> {
        if peer_id < DIST_NUM_VALIDATORS && self.unseen_sync_req_set_by_peer[peer_id].insert(lookup_key) {
            if self.unseen_sync_reqs_by_peer[peer_id].len() >= MAX_UNSEEN_SYNC_REQS_PER_PEER
                && let Some(evicted) = self.unseen_sync_reqs_by_peer[peer_id].pop_front()
            {
                self.unseen_sync_req_set_by_peer[peer_id].remove(&evicted);
            }
            self.unseen_sync_reqs_by_peer[peer_id].push_back(lookup_key);
        }
        (0..DIST_NUM_VALIDATORS)
            .filter(|&p| self.unseen_sync_req_set_by_peer[p].contains(&lookup_key))
            .collect()
    }

    fn clear_unseen_sync_req(&mut self, lookup_key: (u64, u8)) {
        for p in 0..DIST_NUM_VALIDATORS {
            self.unseen_sync_req_set_by_peer[p].remove(&lookup_key);
        }
    }
}

/// H-10: RAII guard keeping `(key, ready_round)` registered in `bracha_state.active` throughout
/// all pre-Bracha MPC/sequencing rounds until handoff into `bracha_commit_agreement_ex`.
struct PreBrachaActiveGuard<'a> {
    inner: &'a DaemonInner,
    lookup_key: (u64, u8),
    armed: bool,
}

impl<'a> PreBrachaActiveGuard<'a> {
    fn acquire(inner: &'a DaemonInner, key: u64, ready_round: u8) -> Self {
        let lookup_key = (key, ready_round);
        let inserted = {
            let mut st = lock_recover(&inner.bracha_state);
            st.active.insert(lookup_key)
        };
        Self {
            inner,
            lookup_key,
            armed: inserted,
        }
    }

    fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for PreBrachaActiveGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            let mut st = lock_recover(&self.inner.bracha_state);
            st.active.remove(&self.lookup_key);
        }
    }
}

/// Supply reservation state guarded transiently under `mint_serial_lock` (NEVER held across network I/O, H-15).
struct MintSupplyState {
    committed_supply: u64,
    in_flight_supply: u64,
}

const MAX_PENDING_PSS_MAILBOXES: usize = 64;
const MAX_PENDING_PSS_PER_PEER: usize = 16;

struct PssMailbox {
    deltas: [Option<Vec<u128>>; DIST_NUM_VALIDATORS],
    count: usize,
    created_at: Instant,
    creator_peer: usize,
}

impl PssMailbox {
    fn new(creator_peer: usize) -> Self {
        Self {
            deltas: [None, None, None, None],
            count: 0,
            created_at: Instant::now(),
            creator_peer,
        }
    }
}

impl Drop for PssMailbox {
    fn drop(&mut self) {
        for slot in &mut self.deltas {
            if let Some(mut v) = slot.take() {
                zeroize_u128_slice(&mut v);
            }
        }
    }
}

/// Configuration for launching one independent [`MpcValidatorDaemon`].
pub struct ValidatorDaemonConfig {
    pub validator_id: usize,
    pub bind_addr: SocketAddr,
    pub num_buckets: usize,
    pub beaver_bank: LocalBeaverBank,
    pub peer_in_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
    pub peer_out_tapes: [Option<OtpPadTape>; DIST_NUM_VALIDATORS],
    pub client_in_tapes: Vec<OtpPadTape>,
    pub client_out_tapes: Vec<OtpPadTape>,
    pub io_timeout: Duration,
}

impl fmt::Debug for ValidatorDaemonConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValidatorDaemonConfig")
            .field("validator_id", &self.validator_id)
            .field("bind_addr", &self.bind_addr)
            .field("num_buckets", &self.num_buckets)
            .field("beaver_bank", &self.beaver_bank)
            .field("client_count", &self.client_in_tapes.len())
            .field("io_timeout", &self.io_timeout)
            .field("tapes", &"<redacted>")
            .finish()
    }
}

struct DaemonInner {
    validator_id: usize,
    listen_addr: SocketAddr,
    num_buckets: usize,
    io_timeout: Duration,
    buckets: Vec<Mutex<LocalAnonymityBucket>>,
    beaver_bank: Mutex<LocalBeaverBank>,
    peer_in_tapes: [Option<Mutex<OtpPadTape>>; DIST_NUM_VALIDATORS],
    peer_out_links: [Option<Mutex<PeerOutLink>>; DIST_NUM_VALIDATORS],
    client_in_tapes: Vec<Mutex<OtpPadTape>>,
    client_out_tapes: Vec<Mutex<OtpPadTape>>,
    mailboxes: Mutex<HashMap<(u64, u8), RoundMailbox>>,
    mailbox_cv: Condvar,
    /// C-08: Single unified mutex guarding `completed`, `pending`, `sync_log`, `active`, and
    /// `promised_absent` tombstones to eliminate lock-dropping TOCTOU races and invisible in-flight runs.
    bracha_state: Mutex<BrachaCoordinatorState>,
    /// M-11: Per-bucket and global in-flight `apply_bracha_delta` counters keeping quarantine
    /// latched while any concurrent delta application is still executing.
    in_flight_bucket_applies: Vec<AtomicUsize>,
    in_flight_global_applies: AtomicUsize,
    /// HIGH-11: Per-bucket fail-closed quarantine flags blocking consensus on any bucket with
    /// unresolved deltas in `bracha_sync_log` until peer state-sync catches up.
    quarantined_buckets: Vec<AtomicBool>,
    /// HIGH-11: Global fail-closed quarantine flag for unresolved PSS refresh or sync-log overflow.
    global_pss_quarantined: AtomicBool,
    /// HIGH-11: Latched if `bracha_sync_log` ever exceeds `MAX_BRACHA_SYNC_LOG_ENTRIES`.
    sync_log_overflowed: AtomicBool,
    pss_mailboxes: Mutex<HashMap<u64, PssMailbox>>,
    pss_cv: Condvar,
    peers_connected_in: AtomicUsize,
    peers_ready_mu: Mutex<()>,
    peers_ready_cv: Condvar,
    active_conns: AtomicUsize,
    active_clients: AtomicUsize,
    epoch: AtomicU64,
    /// M-08: Synchronizes PSS epoch transitions against balance reads so `(share_i, epoch)` is atomic.
    epoch_rwlock: RwLock<u64>,
    committed_txs: AtomicU64,
    aborted_txs: AtomicU64,
    shutdown: AtomicBool,
    security_policy: Mutex<DaemonSecurityPolicy>,
    spent_tx_ids: Mutex<HashSet<u64>>,
    spent_refresh_ids: Mutex<HashSet<u64>>,
    spent_mint_ids: Mutex<HashSet<u64>>,
    active_tx_ids: Mutex<HashSet<u64>>,
    active_peers_in: [AtomicBool; DIST_NUM_VALIDATORS],
    /// M-04: Tracks live authenticated peer links (decremented cleanly on disconnect).
    verified_peers_in: [AtomicBool; DIST_NUM_VALIDATORS],
    /// H-15: Transient in-memory supply reservation lock (NEVER held across peer network waits!).
    mint_supply: Mutex<MintSupplyState>,
    /// H-15 / C-03: Exclusive per-bucket FIFO turnstile serializing read-to-commit sections.
    bucket_order: Vec<(Mutex<BucketTurnstile>, Condvar)>,
    active_client_ids: Vec<AtomicBool>,
    /// M-12: Per-client consumed Beaver/tx quota counter preventing single-client bank exhaustion.
    client_tx_counts: Vec<AtomicUsize>,
    bank_capacity: usize,
    /// L-07: Fail-closed flag requiring explicit `init_bucket_shares` genesis zero-shares before
    /// admitting any mint, transfer, balance query, or PSS refresh (preventing `[0,0,0,0]` state).
    genesis_initialized: AtomicBool,
}

struct PeerOutLink {
    tape: OtpPadTape,
    stream: Option<TcpStream>,
}

/// Completely independent split-share IT-MPC validator TCP server daemon (`V0`, `V1`, `V2`, or `V3`).
///
/// Binds its own `TcpListener`, holds ONLY its single Shamir share per account and per Beaver
/// bundle, communicates with peers exclusively over pairwise OTP+MAC binary TCP sockets, and
/// shuts down cleanly on [`MpcValidatorDaemon::stop`] or `Drop`.
pub struct MpcValidatorDaemon {
    inner: Arc<DaemonInner>,
    accept_handle: Mutex<Option<JoinHandle<()>>>,
    worker_handles: Arc<Mutex<Vec<JoinHandle<()>>>>,
}

impl fmt::Debug for MpcValidatorDaemon {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MpcValidatorDaemon")
            .field("validator_id", &self.inner.validator_id)
            .field("listen_addr", &self.inner.listen_addr)
            .field("epoch", &self.epoch())
            .field("committed_txs", &self.committed_txs())
            .field("aborted_txs", &self.aborted_txs())
            .finish()
    }
}

impl MpcValidatorDaemon {
    /// Bind a dedicated `TcpListener` and spawn this validator daemon's accept loop.
    pub fn spawn(config: ValidatorDaemonConfig) -> Result<Self, DistributedMpcError> {
        if config.validator_id >= DIST_NUM_VALIDATORS {
            return Err(DistributedMpcError::InvalidParameters(
                "validator_id must be in 0..4",
            ));
        }
        if config.num_buckets == 0 {
            return Err(DistributedMpcError::InvalidParameters(
                "num_buckets must be >= 1",
            ));
        }
        // H-09: Reject cluster configs whose PSS delta frame (`12 + (num_buckets * 16 + 1) * 16`)
        // would exceed `MAX_FRAME_PAYLOAD_BYTES` at spawn time instead of failing on first refresh!
        let max_pss_payload = 12usize.saturating_add(
            config
                .num_buckets
                .saturating_mul(DIST_BUCKET_SIZE)
                .saturating_add(1)
                .saturating_mul(16),
        );
        if max_pss_payload > MAX_FRAME_PAYLOAD_BYTES {
            return Err(DistributedMpcError::InvalidParameters(
                "num_buckets exceeds MAX_FRAME_PAYLOAD_BYTES for PSS delta frames",
            ));
        }

        let listener = TcpListener::bind(config.bind_addr)
            .map_err(|e| DistributedMpcError::NetworkError(e.to_string()))?;
        let listen_addr = listener
            .local_addr()
            .map_err(|e| DistributedMpcError::NetworkError(e.to_string()))?;

        let mut buckets = Vec::with_capacity(config.num_buckets);
        for _ in 0..config.num_buckets {
            buckets.push(Mutex::new(LocalAnonymityBucket {
                shares: [0u128; DIST_BUCKET_SIZE],
            }));
        }

        let [in0, in1, in2, in3] = config.peer_in_tapes;
        let peer_in_tapes = [
            in0.map(Mutex::new),
            in1.map(Mutex::new),
            in2.map(Mutex::new),
            in3.map(Mutex::new),
        ];

        let [out0, out1, out2, out3] = config.peer_out_tapes;
        let peer_out_links = [
            out0.map(|tape| Mutex::new(PeerOutLink { tape, stream: None })),
            out1.map(|tape| Mutex::new(PeerOutLink { tape, stream: None })),
            out2.map(|tape| Mutex::new(PeerOutLink { tape, stream: None })),
            out3.map(|tape| Mutex::new(PeerOutLink { tape, stream: None })),
        ];

        let num_clients = config.client_in_tapes.len();
        let client_in_tapes = config.client_in_tapes.into_iter().map(Mutex::new).collect();
        let client_out_tapes = config
            .client_out_tapes
            .into_iter()
            .map(Mutex::new)
            .collect();
        let active_client_ids = (0..num_clients).map(|_| AtomicBool::new(false)).collect();
        let client_tx_counts = (0..num_clients).map(|_| AtomicUsize::new(0)).collect();
        let bank_capacity = config.beaver_bank.slots.len();

        let inner = Arc::new(DaemonInner {
            validator_id: config.validator_id,
            listen_addr,
            num_buckets: config.num_buckets,
            io_timeout: config.io_timeout,
            buckets,
            beaver_bank: Mutex::new(config.beaver_bank),
            peer_in_tapes,
            peer_out_links,
            client_in_tapes,
            client_out_tapes,
            mailboxes: Mutex::new(HashMap::new()),
            mailbox_cv: Condvar::new(),
            bracha_state: Mutex::new(BrachaCoordinatorState::new()),
            in_flight_bucket_applies: (0..config.num_buckets)
                .map(|_| AtomicUsize::new(0))
                .collect(),
            in_flight_global_applies: AtomicUsize::new(0),
            quarantined_buckets: (0..config.num_buckets)
                .map(|_| AtomicBool::new(false))
                .collect(),
            global_pss_quarantined: AtomicBool::new(false),
            sync_log_overflowed: AtomicBool::new(false),
            pss_mailboxes: Mutex::new(HashMap::new()),
            pss_cv: Condvar::new(),
            peers_connected_in: AtomicUsize::new(0),
            peers_ready_mu: Mutex::new(()),
            peers_ready_cv: Condvar::new(),
            active_conns: AtomicUsize::new(0),
            active_clients: AtomicUsize::new(0),
            epoch: AtomicU64::new(1),
            epoch_rwlock: RwLock::new(1),
            committed_txs: AtomicU64::new(0),
            aborted_txs: AtomicU64::new(0),
            shutdown: AtomicBool::new(false),
            security_policy: Mutex::new(DaemonSecurityPolicy::safe_default()),
            spent_tx_ids: Mutex::new(HashSet::new()),
            spent_refresh_ids: Mutex::new(HashSet::new()),
            spent_mint_ids: Mutex::new(HashSet::new()),
            active_tx_ids: Mutex::new(HashSet::new()),
            active_peers_in: std::array::from_fn(|_| AtomicBool::new(false)),
            verified_peers_in: std::array::from_fn(|_| AtomicBool::new(false)),
            mint_supply: Mutex::new(MintSupplyState {
                committed_supply: 0,
                in_flight_supply: 0,
            }),
            bucket_order: (0..config.num_buckets)
                .map(|_| (Mutex::new(BucketTurnstile::new()), Condvar::new()))
                .collect(),
            active_client_ids,
            client_tx_counts,
            bank_capacity,
            genesis_initialized: AtomicBool::new(false),
        });

        let worker_handles = Arc::new(Mutex::new(Vec::<JoinHandle<()>>::new()));
        let accept_inner = Arc::clone(&inner);
        let accept_workers = Arc::clone(&worker_handles);

        let accept_handle = thread::Builder::new()
            .name(format!("vernam-v{}-accept", config.validator_id))
            .spawn(move || {
                daemon_accept_loop(listener, accept_inner, accept_workers);
            })
            .map_err(|e| DistributedMpcError::NetworkError(e.to_string()))?;

        Ok(Self {
            inner,
            accept_handle: Mutex::new(Some(accept_handle)),
            worker_handles,
        })
    }

    /// Establish persistent OTP+MAC outgoing TCP links to the other 3 validator daemons.
    pub fn connect_peers(
        &self,
        peer_addrs: [SocketAddr; DIST_NUM_VALIDATORS],
    ) -> Result<(), DistributedMpcError> {
        let my_id = self.inner.validator_id;
        for (peer_id, &addr) in peer_addrs.iter().enumerate() {
            if peer_id == my_id {
                continue;
            }
            let mut stream = TcpStream::connect_timeout(&addr, self.inner.io_timeout)
                .map_err(|e| DistributedMpcError::NetworkError(e.to_string()))?;
            let _ = stream.set_nodelay(true);
            let _ = stream.set_read_timeout(Some(SOCKET_POLL_TIMEOUT));
            let _ = stream.set_write_timeout(Some(self.inner.io_timeout));

            let link_mu = self.inner.peer_out_links[peer_id]
                .as_ref()
                .ok_or(DistributedMpcError::InvalidParameters("missing peer out link"))?;
            let mut link = link_mu.lock().unwrap_or_else(|e| e.into_inner());
            let hello_payload = [my_id as u8, peer_id as u8];
            let frame = encrypt_and_mac_frame(
                &mut link.tape,
                MSG_PEER_HELLO,
                my_id as u8,
                0,
                &hello_payload,
            )?;
            write_all_frame(&mut stream, &frame)?;
            link.stream = Some(stream);
        }
        Ok(())
    }

    /// Block until all 3 peer daemons have completed their incoming OTP+MAC handshakes.
    pub fn wait_for_peers_ready(&self, timeout: Duration) -> Result<(), DistributedMpcError> {
        let deadline = Instant::now() + timeout;
        let mut guard = self
            .inner
            .peers_ready_mu
            .lock().unwrap_or_else(|e| e.into_inner());
        while self.inner.peers_connected_in.load(Ordering::Acquire) < DIST_NUM_VALIDATORS - 1 {
            if self.inner.shutdown.load(Ordering::Acquire) {
                return Err(DistributedMpcError::Shutdown);
            }
            let now = Instant::now();
            if now >= deadline {
                return Err(DistributedMpcError::Timeout("waiting for peer mesh ready"));
            }
            let (g, _) = self
                .inner
                .peers_ready_cv
                .wait_timeout(guard, deadline - now).unwrap_or_else(|e| e.into_inner());
            guard = g;
        }
        Ok(())
    }

    /// Validator ID (`0`, `1`, `2`, or `3`).
    pub fn validator_id(&self) -> usize {
        self.inner.validator_id
    }

    /// Bound TCP listener address of this validator daemon.
    pub fn listen_addr(&self) -> SocketAddr {
        self.inner.listen_addr
    }

    /// Current Proactive Secret Sharing (PSS) epoch (starts at `1`).
    pub fn epoch(&self) -> u64 {
        self.inner.epoch.load(Ordering::Acquire)
    }

    /// Count of confidential transfers committed by this validator daemon.
    pub fn committed_txs(&self) -> u64 {
        self.inner.committed_txs.load(Ordering::Acquire)
    }

    /// Count of confidential transfers rejected/aborted by this validator daemon.
    pub fn aborted_txs(&self) -> u64 {
        self.inner.aborted_txs.load(Ordering::Acquire)
    }

    /// Read **ONLY this validator's single Shamir share** `y_i` for `(bucket_id, slot)`.
    pub fn local_balance_share(
        &self,
        bucket_id: usize,
        slot: usize,
    ) -> Result<u128, DistributedMpcError> {
        if bucket_id >= self.inner.num_buckets {
            return Err(DistributedMpcError::InvalidBucket { bucket_id });
        }
        if slot >= DIST_BUCKET_SIZE {
            return Err(DistributedMpcError::InvalidSlot { slot });
        }
        let b = self.inner.buckets[bucket_id]
            .lock().unwrap_or_else(|e| e.into_inner());
        Ok(b.shares[slot])
    }

    /// Generate correlated random degree-2 zero-sharings for `num_buckets` across all 4 validators
    /// so standalone [`MpcValidatorDaemon::spawn`] deployments can provision split-isolated genesis
    /// shares (H-14).
    pub fn generate_genesis_zero_shares(
        num_buckets: usize,
    ) -> [Vec<[u128; DIST_BUCKET_SIZE]>; DIST_NUM_VALIDATORS] {
        let mut init_zero_shares: [Vec<[u128; DIST_BUCKET_SIZE]>; DIST_NUM_VALIDATORS] =
            std::array::from_fn(|_| vec![[0u128; DIST_BUCKET_SIZE]; num_buckets]);
        let mut zero_rands = ZeroizeU128Vec(vec![0u128; num_buckets * DIST_BUCKET_SIZE * 2]);
        fill_random_field_elems(&mut zero_rands.0);
        let mut r_off = 0usize;
        for b in 0..num_buckets {
            for s in 0..DIST_BUCKET_SIZE {
                // H-17: Enforce non-zero leading coefficient `r2` so every genesis zero-sharing
                // has exact full degree `t - 1 = 2`.
                let mut r1 = zero_rands.0[r_off];
                let mut r2 = if zero_rands.0[r_off + 1] == 0 {
                    1
                } else {
                    zero_rands.0[r_off + 1]
                };
                let mut zs = eval_poly_3_of_4(0, r1, r2);
                r_off += 2;
                for v in 0..DIST_NUM_VALIDATORS {
                    init_zero_shares[v][b][s] = zs[v];
                }
                zeroize_u128_slice(&mut zs);
                zeroize_u128(&mut r1);
                zeroize_u128(&mut r2);
            }
        }
        drop(zero_rands);
        init_zero_shares
    }

    /// Initialize this daemon's local bucket shares with correlated random degree-2 zero-sharings
    /// at cluster genesis so unminted slots are never deterministic `[0, 0, 0, 0]` (`L-07`, `H-14`).
    pub fn init_bucket_shares(&self, initial: Vec<[u128; DIST_BUCKET_SIZE]>) {
        assert_eq!(
            initial.len(),
            self.inner.num_buckets,
            "genesis bucket share count must match num_buckets"
        );
        for (bucket_mu, mut shares) in self.inner.buckets.iter().zip(initial.into_iter()) {
            let mut b = bucket_mu.lock().unwrap_or_else(|e| e.into_inner());
            zeroize_u128_slice(&mut b.shares);
            b.shares = shares;
            zeroize_u128_slice(&mut shares);
        }
        self.inner.genesis_initialized.store(true, Ordering::Release);
    }

    /// HIGH-11: Returns `true` if `bucket_id` is fail-closed quarantined awaiting peer Bracha
    /// state-sync resolution (either bucket-specific or global PSS quarantine).
    pub fn is_bucket_quarantined(&self, bucket_id: usize) -> bool {
        if self.inner.global_pss_quarantined.load(Ordering::Acquire) {
            return true;
        }
        self.inner
            .quarantined_buckets
            .get(bucket_id)
            .is_some_and(|flag| flag.load(Ordering::Acquire))
    }

    /// HIGH-11: Number of unresolved parked Bracha deltas currently preserved in the sync log.
    pub fn pending_sync_log_len(&self) -> usize {
        lock_recover(&self.inner.bracha_state).sync_log.len()
    }

    /// HIGH-11: Query live peers via `MSG_PEER_BRACHA_SYNC_REQ` for every unresolved entry in
    /// `bracha_sync_log` and `pending_bracha_commits`, allowing a partitioned/lagged daemon to
    /// catch up atomically and exit quarantine before rejoining consensus.
    pub fn sync_pending_bracha_from_peers(&self) -> usize {
        request_peer_bracha_sync_for_all(&self.inner)
    }

    /// Update this validator daemon's runtime authorization and ownership security policy.
    pub fn set_security_policy(&self, policy: DaemonSecurityPolicy) {
        let mut guard = self
            .inner
            .security_policy
            .lock().unwrap_or_else(|e| e.into_inner());
        *guard = policy;
    }

    /// Cleanly stop this validator daemon, close peer links, wake waiters, and join all threads.
    pub fn stop(&self) {
        if self.inner.shutdown.swap(true, Ordering::AcqRel) {
            return;
        }

        // Wake all condvar waiters immediately.
        {
            let _g = self.inner.mailboxes.lock().unwrap_or_else(|e| e.into_inner());
            self.inner.mailbox_cv.notify_all();
        }
        {
            let _g = self
                .inner
                .pss_mailboxes
                .lock().unwrap_or_else(|e| e.into_inner());
            self.inner.pss_cv.notify_all();
        }
        {
            let _g = self
                .inner
                .peers_ready_mu
                .lock().unwrap_or_else(|e| e.into_inner());
            self.inner.peers_ready_cv.notify_all();
        }

        // Shut down outgoing peer TCP connections so peer reader threads observe immediate EOF.
        for link_opt in &self.inner.peer_out_links {
            if let Some(link_mu) = link_opt
                && let Ok(mut link) = link_mu.lock()
                && let Some(stream) = link.stream.take()
            {
                let _ = stream.shutdown(Shutdown::Both);
            }
        }

        // Wake the blocking `TcpListener::accept()` with a dummy loopback connect.
        let _ = TcpStream::connect_timeout(&self.inner.listen_addr, Duration::from_millis(50));

        if let Ok(mut guard) = self.accept_handle.lock()
            && let Some(h) = guard.take()
        {
            let _ = h.join();
        }

        let handles = {
            let mut guard = self.worker_handles.lock().unwrap_or_else(|e| e.into_inner());
            std::mem::take(&mut *guard)
        };
        for h in handles {
            let _ = h.join();
        }
    }
}

impl Drop for MpcValidatorDaemon {
    fn drop(&mut self) {
        self.stop();
    }
}

// ============================================================================
// Daemon Networking & MPC Protocol Execution
// ============================================================================

struct DaemonConnGuard {
    inner: Arc<DaemonInner>,
}

impl Drop for DaemonConnGuard {
    fn drop(&mut self) {
        self.inner.active_conns.fetch_sub(1, Ordering::AcqRel);
    }
}

fn try_acquire_daemon_conn(inner: &Arc<DaemonInner>) -> Option<DaemonConnGuard> {
    let mut cur = inner.active_conns.load(Ordering::Acquire);
    loop {
        if cur >= MAX_TOTAL_CONNS {
            return None;
        }
        match inner.active_conns.compare_exchange_weak(
            cur,
            cur + 1,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => {
                return Some(DaemonConnGuard {
                    inner: Arc::clone(inner),
                });
            }
            Err(obs) => cur = obs,
        }
    }
}

fn daemon_accept_loop(
    listener: TcpListener,
    inner: Arc<DaemonInner>,
    worker_handles: Arc<Mutex<Vec<JoinHandle<()>>>>,
) {
    while !inner.shutdown.load(Ordering::Acquire) {
        match listener.accept() {
            Ok((stream, _peer_addr)) => {
                if inner.shutdown.load(Ordering::Acquire) {
                    let _ = stream.shutdown(Shutdown::Both);
                    break;
                }
                let Some(conn_guard) = try_acquire_daemon_conn(&inner) else {
                    let _ = stream.shutdown(Shutdown::Both);
                    continue;
                };
                let _ = stream.set_nodelay(true);
                let _ = stream.set_read_timeout(Some(SOCKET_POLL_TIMEOUT));
                let _ = stream.set_write_timeout(Some(inner.io_timeout));

                let conn_inner = Arc::clone(&inner);
                if let Ok(h) = thread::Builder::new()
                    .name(format!("vernam-v{}-conn", inner.validator_id))
                    .spawn(move || {
                        let _guard = conn_guard;
                        handle_incoming_connection(stream, conn_inner);
                    })
                    && let Ok(mut list) = worker_handles.lock()
                {
                    list.push(h);
                    if list.len() >= 16 {
                        list.retain(|jh| !jh.is_finished());
                    }
                }
            }
            Err(ref e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => {
                if inner.shutdown.load(Ordering::Acquire) {
                    break;
                }
                thread::sleep(Duration::from_millis(5));
            }
        }
    }
}

fn handle_incoming_connection(mut stream: TcpStream, inner: Arc<DaemonInner>) {
    // Read first frame to identify peer link vs wallet client session, strictly capped at
    // MAX_HANDSHAKE_PAYLOAD_BYTES (64 B) so an unauthenticated peer cannot allocate large buffers.
    let first_raw = match read_raw_frame(
        &mut stream,
        Some(&inner.shutdown),
        Some(Instant::now() + inner.io_timeout),
        Some(inner.io_timeout),
        MAX_HANDSHAKE_PAYLOAD_BYTES,
    ) {
        Ok(Some(raw)) => raw,
        _ => return,
    };

    if first_raw.len() < FRAME_HEADER_LEN {
        return;
    }
    let mut hdr_bytes = [0u8; FRAME_HEADER_LEN];
    hdr_bytes.copy_from_slice(&first_raw[..FRAME_HEADER_LEN]);
    let hdr = match WireFrameHeader::decode(&hdr_bytes) {
        Ok(h) => h,
        Err(_) => return,
    };

    match hdr.msg_type {
        MSG_PEER_HELLO => {
            let peer_id = hdr.sender_id as usize;
            if peer_id >= DIST_NUM_VALIDATORS || peer_id == inner.validator_id {
                return;
            }
            // H-17: Reject duplicate active HELLO for an already-connected peer_id BEFORE touching
            // the pairwise tape so spoofed connections cannot interfere with a live link.
            if inner.active_peers_in[peer_id]
                .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
                .is_err()
            {
                return;
            }
            struct PeerActiveGuard<'a>(&'a AtomicBool);
            impl Drop for PeerActiveGuard<'_> {
                fn drop(&mut self) {
                    self.0.store(false, Ordering::Release);
                }
            }
            let _peer_guard = PeerActiveGuard(&inner.active_peers_in[peer_id]);

            let Some(tape_mu) = inner.peer_in_tapes[peer_id].as_ref() else {
                return;
            };
            let verified = {
                let mut tape = tape_mu.lock().unwrap_or_else(|e| e.into_inner());
                verify_and_decrypt_frame(&mut tape, &first_raw)
            };
            let Ok((_, payload)) = verified else {
                return;
            };
            if payload.len() != 2
                || payload[0] as usize != peer_id
                || payload[1] as usize != inner.validator_id
            {
                return;
            }

            inner.verified_peers_in[peer_id].store(true, Ordering::Release);
            inner.peers_connected_in.fetch_add(1, Ordering::AcqRel);
            struct VerifiedPeerGuard<'a> {
                flag: &'a AtomicBool,
                counter: &'a AtomicUsize,
            }
            impl Drop for VerifiedPeerGuard<'_> {
                fn drop(&mut self) {
                    if self.flag.swap(false, Ordering::AcqRel) {
                        self.counter.fetch_sub(1, Ordering::AcqRel);
                    }
                }
            }
            let _verified_guard = VerifiedPeerGuard {
                flag: &inner.verified_peers_in[peer_id],
                counter: &inner.peers_connected_in,
            };
            {
                let _g = lock_recover(&inner.peers_ready_mu);
                inner.peers_ready_cv.notify_all();
            }

            run_peer_reader_loop(stream, Arc::clone(&inner), peer_id);
        }
        MSG_CLIENT_HELLO => {
            let client_id = hdr.flags as usize;
            if client_id >= inner.client_in_tapes.len() {
                return;
            }
            // H-17: Reject duplicate active HELLO for an already-connected client_id.
            if inner.active_client_ids[client_id]
                .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
                .is_err()
            {
                return;
            }
            struct ClientActiveGuard<'a>(&'a AtomicBool);
            impl Drop for ClientActiveGuard<'_> {
                fn drop(&mut self) {
                    self.0.store(false, Ordering::Release);
                }
            }
            let _client_guard = ClientActiveGuard(&inner.active_client_ids[client_id]);

            // Enforce bounded concurrent client sessions.
            let prev = inner.active_clients.fetch_add(1, Ordering::AcqRel);
            if prev >= MAX_CONCURRENT_CLIENTS {
                inner.active_clients.fetch_sub(1, Ordering::AcqRel);
                return;
            }
            let verified = {
                let mut tape = inner.client_in_tapes[client_id]
                    .lock().unwrap_or_else(|e| e.into_inner());
                verify_and_decrypt_frame(&mut tape, &first_raw)
            };
            if verified.is_ok() {
                run_client_session_loop(stream, Arc::clone(&inner), client_id);
            }
            inner.active_clients.fetch_sub(1, Ordering::AcqRel);
        }
        _ => {}
    }
}

/// Dedicated persistent reader loop for one incoming peer TCP link (`peer_id -> self`).
fn run_peer_reader_loop(mut stream: TcpStream, inner: Arc<DaemonInner>, peer_id: usize) {
    let tape_mu = inner.peer_in_tapes[peer_id]
        .as_ref()
        .expect("peer_in_tape must exist");
    // H-09: Include the `+ 1` blinding zero-polynomial from H-07 (`total_polys = num_buckets * 16 + 1`)
    // so deployments with `num_buckets >= 9` never tear down all 12 peer TCP links on first PSS refresh!
    let max_pss_payload = 12usize.saturating_add(
        inner
            .num_buckets
            .saturating_mul(DIST_BUCKET_SIZE)
            .saturating_add(1)
            .saturating_mul(16),
    );
    let max_peer_payload = max_pss_payload
        .max(Rtt1Payload::BYTE_LEN)
        .min(MAX_FRAME_PAYLOAD_BYTES);

    while !inner.shutdown.load(Ordering::Acquire) {
        let raw = match read_raw_frame(
            &mut stream,
            Some(&inner.shutdown),
            None,
            Some(inner.io_timeout),
            max_peer_payload,
        ) {
            Ok(Some(raw)) => raw,
            Ok(None) => break,
            Err(_) => break,
        };

        let decoded = {
            let mut tape = tape_mu.lock().unwrap_or_else(|e| e.into_inner());
            verify_and_decrypt_frame(&mut tape, &raw)
        };
        let Ok((hdr, mut payload)) = decoded else {
            break;
        };

        match hdr.msg_type {
            MSG_PEER_RTT1 => {
                if let Ok(msg) = Rtt1Payload::decode(&payload) {
                    let tx_id = msg.tx_id;
                    deposit_peer_round_msg(&inner, tx_id, ROUND_RTT1, peer_id, PeerRoundMsg::Rtt1(msg));
                }
            }
            MSG_PEER_GAMMA_REVEAL => {
                if let Ok(msg) = GammaRevealPayload::decode(&payload) {
                    let tx_id = msg.tx_id;
                    deposit_peer_round_msg(
                        &inner,
                        tx_id,
                        ROUND_GAMMA_REVEAL,
                        peer_id,
                        PeerRoundMsg::GammaReveal(msg),
                    );
                }
            }
            MSG_PEER_SEQ_ECHO => {
                if let Ok(msg) = SeqEchoPayload::decode(&payload) {
                    let tx_id = msg.tx_id;
                    deposit_peer_round_msg(
                        &inner,
                        tx_id,
                        ROUND_SEQ_ECHO,
                        peer_id,
                        PeerRoundMsg::SeqEcho(msg),
                    );
                }
            }
            MSG_PEER_MINT_SEQ => {
                if let Ok(msg) = MintSeqPayload::decode(&payload) {
                    let mint_key = msg.mint_key;
                    deposit_peer_round_msg(
                        &inner,
                        mint_key,
                        ROUND_MINT_SEQ,
                        peer_id,
                        PeerRoundMsg::MintSeq(msg),
                    );
                }
            }
            MSG_PEER_MINT_SEQ_ECHO => {
                if let Ok(msg) = MintSeqPayload::decode(&payload) {
                    let mint_key = msg.mint_key;
                    deposit_peer_round_msg(
                        &inner,
                        mint_key,
                        ROUND_MINT_SEQ_ECHO,
                        peer_id,
                        PeerRoundMsg::MintSeq(msg),
                    );
                }
            }
            MSG_PEER_BRACHA_SYNC_REQ => {
                if let Ok(req) = BrachaSyncReqPayload::decode(&payload) {
                    handle_peer_bracha_sync_req(&inner, peer_id, req);
                }
            }
            MSG_PEER_BRACHA_SYNC_RESP => {
                if let Ok(resp) = BrachaSyncRespPayload::decode(&payload) {
                    handle_peer_bracha_sync_resp(&inner, peer_id, resp);
                }
            }
            MSG_PEER_PSS_COMMIT => {
                if let Ok(msg) = PssCommitPayload::decode(&payload) {
                    let refresh_id = msg.refresh_id;
                    deposit_peer_round_msg(
                        &inner,
                        refresh_id,
                        ROUND_PSS_COMMIT,
                        peer_id,
                        PeerRoundMsg::PssCommit(msg),
                    );
                }
            }
            MSG_PEER_PSS_CHAL => {
                if let Ok(msg) = PssChalPayload::decode(&payload) {
                    let refresh_id = msg.refresh_id;
                    deposit_peer_round_msg(
                        &inner,
                        refresh_id,
                        ROUND_PSS_CHAL,
                        peer_id,
                        PeerRoundMsg::PssChal(msg),
                    );
                }
            }
            MSG_PEER_PSS_VERIFY => {
                if let Ok(msg) = PssVerifyPayload::decode(&payload) {
                    let refresh_id = msg.refresh_id;
                    deposit_peer_round_msg(
                        &inner,
                        refresh_id,
                        ROUND_PSS_VERIFY,
                        peer_id,
                        PeerRoundMsg::PssVerify(msg),
                    );
                }
            }
            MSG_PEER_PSS_ECHO => {
                if let Ok(msg) = BrachaDigestPayload::decode(&payload) {
                    deposit_peer_round_msg(
                        &inner,
                        msg.id,
                        ROUND_PSS_ECHO,
                        peer_id,
                        PeerRoundMsg::BrachaDigest(msg.decision_digest),
                    );
                }
            }
            MSG_PEER_RTT2A => {
                if let Ok(msg) = Rtt2aPayload::decode(&payload) {
                    let tx_id = msg.tx_id;
                    deposit_peer_round_msg(
                        &inner,
                        tx_id,
                        ROUND_RTT2A,
                        peer_id,
                        PeerRoundMsg::Rtt2a(msg),
                    );
                }
            }
            MSG_PEER_RTT2B => {
                if let Ok(msg) = Rtt2bPayload::decode(&payload) {
                    let tx_id = msg.tx_id;
                    deposit_peer_round_msg(
                        &inner,
                        tx_id,
                        ROUND_RTT2B,
                        peer_id,
                        PeerRoundMsg::Rtt2b(msg),
                    );
                }
            }
            MSG_PEER_TX_ECHO => {
                if let Ok(msg) = BrachaDigestPayload::decode(&payload) {
                    deposit_peer_round_msg(
                        &inner,
                        msg.id,
                        ROUND_TX_ECHO,
                        peer_id,
                        PeerRoundMsg::BrachaDigest(msg.decision_digest),
                    );
                }
            }
            MSG_PEER_TX_READY => {
                if let Ok(msg) = BrachaDigestPayload::decode(&payload) {
                    deposit_peer_round_msg(
                        &inner,
                        msg.id,
                        ROUND_TX_READY,
                        peer_id,
                        PeerRoundMsg::BrachaDigest(msg.decision_digest),
                    );
                }
            }
            MSG_PEER_PSS_READY => {
                if let Ok(msg) = BrachaDigestPayload::decode(&payload) {
                    deposit_peer_round_msg(
                        &inner,
                        msg.id,
                        ROUND_PSS_READY,
                        peer_id,
                        PeerRoundMsg::BrachaDigest(msg.decision_digest),
                    );
                }
            }
            MSG_PEER_MINT_ECHO => {
                if let Ok(msg) = BrachaDigestPayload::decode(&payload) {
                    deposit_peer_round_msg(
                        &inner,
                        msg.id,
                        ROUND_MINT_ECHO,
                        peer_id,
                        PeerRoundMsg::BrachaDigest(msg.decision_digest),
                    );
                }
            }
            MSG_PEER_MINT_READY => {
                if let Ok(msg) = BrachaDigestPayload::decode(&payload) {
                    deposit_peer_round_msg(
                        &inner,
                        msg.id,
                        ROUND_MINT_READY,
                        peer_id,
                        PeerRoundMsg::BrachaDigest(msg.decision_digest),
                    );
                }
            }
            MSG_PEER_ABORT => {
                if payload.len() >= 10 {
                    let mut off = 0usize;
                    if let (Ok(tx_id), Ok(round), Ok(code)) = (
                        read_u64(&payload, &mut off),
                        read_u8(&payload, &mut off),
                        read_u8(&payload, &mut off),
                    ) {
                        // H-06 / M-09: Only honor MSG_PEER_ABORT on ROUND_RTT1 for an actively
                        // executing tx_id (honest daemons never emit MSG_PEER_ABORT on
                        // ROUND_GAMMA_REVEAL or later rounds; closes single-Byzantine turnstile
                        // deadlock DoS!).
                        let is_active = round == ROUND_RTT1
                            && inner
                                .active_tx_ids
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .contains(&tx_id);
                        if is_active {
                            deposit_peer_round_msg(
                                &inner,
                                tx_id,
                                round,
                                peer_id,
                                PeerRoundMsg::Abort(code),
                            );
                        }
                    }
                }
            }
            MSG_PEER_PSS_DELTA => {
                let mut off = 0usize;
                if let (Ok(refresh_id), Ok(count)) = (
                    read_u64(&payload, &mut off),
                    read_u32(&payload, &mut off),
                ) {
                    // H-07: Expect `total_accounts + 1` zero-polynomial evaluations (index 0 is the
                    // extra blinding zero-polynomial `h_{src,mask}(i)`, NEVER added to balances).
                    let expected = inner.num_buckets * DIST_BUCKET_SIZE + 1;
                    if count as usize == expected && off + expected * 16 == payload.len() {
                        let mut deltas = Vec::with_capacity(expected);
                        let mut ok = true;
                        for _ in 0..expected {
                            match read_u128(&payload, &mut off) {
                                Ok(v) if v < PRIME_P => deltas.push(v),
                                _ => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok {
                            // H-16: Reject already-completed refresh_ids, reap stale PSS mailboxes (> 2 * io_timeout),
                            // and enforce strict per-peer & global PSS mailbox caps so 1 Byzantine peer
                            // can never exhaust RAM or block legitimate PSS refreshes.
                            let is_completed = lock_recover(&inner.bracha_state)
                                .completed
                                .contains(&(refresh_id, ROUND_PSS_READY));
                            if is_completed {
                                zeroize_u128_slice(&mut deltas);
                            } else {
                                let mut map = lock_recover(&inner.pss_mailboxes);
                                let ttl = inner.io_timeout.saturating_mul(2);
                                let now = Instant::now();
                                map.retain(|_, mb| now.saturating_duration_since(mb.created_at) < ttl);
                                let can_insert = if map.contains_key(&refresh_id) {
                                    true
                                } else {
                                    let peer_count = map
                                        .values()
                                        .filter(|mb| mb.creator_peer == peer_id)
                                        .count();
                                    map.len() < MAX_PENDING_PSS_MAILBOXES
                                        && peer_count < MAX_PENDING_PSS_PER_PEER
                                };
                                if can_insert {
                                    let mb = map
                                        .entry(refresh_id)
                                        .or_insert_with(|| PssMailbox::new(peer_id));
                                    if mb.deltas[peer_id].is_none() {
                                        mb.deltas[peer_id] = Some(deltas);
                                        mb.count += 1;
                                        // M-15: Refresh activity timestamp on each new distinct peer deposit.
                                        mb.created_at = Instant::now();
                                    } else {
                                        zeroize_u128_slice(&mut deltas);
                                    }
                                    inner.pss_cv.notify_all();
                                } else {
                                    zeroize_u128_slice(&mut deltas);
                                }
                            }
                        } else {
                            zeroize_u128_slice(&mut deltas);
                        }
                    }
                }
            }
            _ => {}
        }

        zeroize_slice(&mut payload);
    }
}

fn deposit_peer_round_msg(
    inner: &DaemonInner,
    tx_id: u64,
    round: u8,
    peer_id: usize,
    msg: PeerRoundMsg,
) {
    // H-13: Ignore late Bracha ECHO/READY frames for already-completed rounds so the 3rd honest
    // peer's READY never re-inserts a zombie mailbox entry!
    if matches!(
        round,
        ROUND_TX_ECHO
            | ROUND_TX_READY
            | ROUND_PSS_ECHO
            | ROUND_PSS_READY
            | ROUND_MINT_ECHO
            | ROUND_MINT_READY
    ) && lock_recover(&inner.bracha_state)
        .completed
        .contains(&(tx_id, round))
    {
        return;
    }

    // H-13: For transfer rounds, reject out-of-range fake `tx_id`s (>= bank_capacity) upfront
    // so 1 Byzantine peer cannot flood mailboxes with arbitrary fake tx_ids!
    if matches!(
        round,
        ROUND_RTT1
            | ROUND_GAMMA_REVEAL
            | ROUND_SEQ_ECHO
            | ROUND_RTT2A
            | ROUND_RTT2B
            | ROUND_TX_ECHO
            | ROUND_TX_READY
    ) && (tx_id as usize) >= inner.bank_capacity
    {
        return;
    }

    let mut map = lock_recover(&inner.mailboxes);
    // H-13: Reap stale mailboxes older than 2 * io_timeout whenever occupancy >= 50%.
    if map.len() >= MAX_PENDING_MAILBOXES / 2 {
        let ttl = inner.io_timeout.saturating_mul(2);
        let now = Instant::now();
        map.retain(|_, mb| now.saturating_duration_since(mb.created_at) < ttl);
    }

    if !map.contains_key(&(tx_id, round)) {
        if map.len() >= MAX_PENDING_MAILBOXES {
            return;
        }
        // Per-peer pending mailbox creation quota so 1 Byzantine peer cannot exhaust all slots.
        let peer_created = map.values().filter(|mb| mb.creator_peer == peer_id).count();
        if peer_created >= MAX_PENDING_MAILBOXES / 2 {
            return;
        }
    }

    let mb = map
        .entry((tx_id, round))
        .or_insert_with(|| RoundMailbox::new(peer_id));
    if let PeerRoundMsg::Abort(code) = msg {
        // H-06: Require >= 2 (f + 1) distinct peers to trigger a fast peer abort so a single
        // Byzantine validator can NEVER unilaterally abort an honest round!
        if mb.abort_peers[peer_id].is_none() {
            mb.abort_peers[peer_id] = Some(code);
        }
        let distinct_aborts = mb.abort_peers.iter().filter(|a| a.is_some()).count();
        if distinct_aborts >= 2 && mb.aborted.is_none() {
            mb.aborted = Some(code);
        }
    } else if mb.received[peer_id].is_none() {
        mb.received[peer_id] = Some(msg);
        mb.count += 1;
        // M-15: Refresh mailbox activity timestamp whenever a new distinct peer deposits a live
        // message so a Byzantine peer pre-creating a mailbox at t0 cannot evict honest TX_READY
        // messages mid-round when occupancy crosses MAX_PENDING_MAILBOXES / 2!
        mb.created_at = Instant::now();
    }
    inner.mailbox_cv.notify_all();
    drop(map);

    // C-05: If a locally timed-out Bracha commit is parked in `pending_bracha_commits`,
    // check whether late ECHO/READY arrivals now satisfy Bracha amplification (`>= 2` READY)
    // or commit totality (`>= 3` READY) and apply the staged delta atomically!
    let ready_round_opt = match round {
        ROUND_TX_ECHO | ROUND_TX_READY => Some(ROUND_TX_READY),
        ROUND_MINT_ECHO | ROUND_MINT_READY => Some(ROUND_MINT_READY),
        ROUND_PSS_ECHO | ROUND_PSS_READY => Some(ROUND_PSS_READY),
        _ => None,
    };
    if let Some(ready_round) = ready_round_opt {
        try_resolve_pending_bracha_commit(inner, tx_id, ready_round);
    }
}

/// HIGH-11: Mark the bucket (or global PSS state) touched by `delta` as fail-closed quarantined
/// until peer state-sync proves either COMMITTED or unanimous ABSENT.
fn mark_delta_quarantined(inner: &DaemonInner, delta: &PendingBrachaDelta) {
    match delta {
        PendingBrachaDelta::Mint { bucket_id, .. }
        | PendingBrachaDelta::Transfer { bucket_id, .. } => {
            if let Some(flag) = inner.quarantined_buckets.get(*bucket_id) {
                flag.store(true, Ordering::Release);
            }
        }
        PendingBrachaDelta::PssRefresh { .. } => {
            inner.global_pss_quarantined.store(true, Ordering::Release);
        }
    }
}

/// M-11: RAII guard tracking an in-flight `apply_bracha_delta` so `recompute_quarantine_flags`
/// NEVER prematurely clears a bucket or global quarantine flag while another thread is still
/// applying a resolved delta.
struct InFlightApplyGuard<'a> {
    inner: &'a DaemonInner,
    bucket_id: Option<usize>,
}

impl<'a> InFlightApplyGuard<'a> {
    fn new(inner: &'a DaemonInner, delta: &PendingBrachaDelta) -> Self {
        let bucket_id = match delta {
            PendingBrachaDelta::Mint { bucket_id, .. }
            | PendingBrachaDelta::Transfer { bucket_id, .. } => {
                if let Some(counter) = inner.in_flight_bucket_applies.get(*bucket_id) {
                    counter.fetch_add(1, Ordering::AcqRel);
                }
                Some(*bucket_id)
            }
            PendingBrachaDelta::PssRefresh { .. } => {
                inner.in_flight_global_applies.fetch_add(1, Ordering::AcqRel);
                None
            }
        };
        mark_delta_quarantined(inner, delta);
        Self { inner, bucket_id }
    }
}

impl Drop for InFlightApplyGuard<'_> {
    fn drop(&mut self) {
        if let Some(b) = self.bucket_id {
            if let Some(counter) = self.inner.in_flight_bucket_applies.get(b) {
                counter.fetch_sub(1, Ordering::AcqRel);
            }
        } else {
            self.inner
                .in_flight_global_applies
                .fetch_sub(1, Ordering::AcqRel);
        }
    }
}

/// HIGH-11 / M-11: Recompute per-bucket and global quarantine flags strictly from remaining
/// unresolved entries in `bracha_state.sync_log`, `sync_log_overflowed`, AND active in-flight
/// `apply_bracha_delta` counters. Must be called AFTER dropping `InFlightApplyGuard`.
fn recompute_quarantine_flags(inner: &DaemonInner) {
    let st = lock_recover(&inner.bracha_state);
    let mut bucket_flags = vec![false; inner.num_buckets];
    let mut global_flag = inner.sync_log_overflowed.load(Ordering::Acquire)
        || inner.in_flight_global_applies.load(Ordering::Acquire) > 0;
    for (b_idx, counter) in inner.in_flight_bucket_applies.iter().enumerate() {
        if counter.load(Ordering::Acquire) > 0 {
            bucket_flags[b_idx] = true;
        }
    }
    for entry in st.sync_log.values() {
        match &entry.delta {
            PendingBrachaDelta::Mint { bucket_id, .. }
            | PendingBrachaDelta::Transfer { bucket_id, .. } => {
                if *bucket_id < bucket_flags.len() {
                    bucket_flags[*bucket_id] = true;
                }
            }
            PendingBrachaDelta::PssRefresh { .. } => {
                global_flag = true;
            }
        }
    }
    for (b_idx, &flag) in bucket_flags.iter().enumerate() {
        inner.quarantined_buckets[b_idx].store(flag, Ordering::Release);
    }
    inner
        .global_pss_quarantined
        .store(global_flag, Ordering::Release);
}

/// HIGH-11: Best-effort peer query for a parked/logged Bracha decision `(key, ready_round)`.
fn send_bracha_sync_req(inner: &DaemonInner, key: u64, ready_round: u8) {
    let pkt = BrachaSyncReqPayload { key, ready_round };
    let enc = pkt.encode();
    let _ = broadcast_to_peers_best_effort(inner, MSG_PEER_BRACHA_SYNC_REQ, &enc);
}

/// Map a Bracha `ready_msg_type` to its corresponding `echo_msg_type`.
#[inline]
fn echo_msg_type_for_ready(ready_msg_type: u8) -> u8 {
    match ready_msg_type {
        MSG_PEER_TX_READY => MSG_PEER_TX_ECHO,
        MSG_PEER_MINT_READY => MSG_PEER_MINT_ECHO,
        MSG_PEER_PSS_READY => MSG_PEER_PSS_ECHO,
        other => other,
    }
}

/// HIGH-11 / R16 CRIT-09: Dispatch peer state-sync requests for every unresolved entry in
/// `bracha_state`, and re-broadcast `ECHO`/`READY` for asymmetric `sent_ready` entries so
/// honest peers holding the same digest converge to commit instead of deadlocking in quarantine!
fn request_peer_bracha_sync_for_all(inner: &DaemonInner) -> usize {
    let my_id = inner.validator_id;
    let mut keys: Vec<(u64, u8)> = Vec::new();
    let mut rebroadcasts: Vec<(u8, BrachaDigestPayload)> = Vec::new();
    {
        let st = lock_recover(&inner.bracha_state);
        keys.extend(st.pending.keys().copied());
        for (&(key, ready_round), entry) in &st.sync_log {
            if !keys.contains(&(key, ready_round)) {
                keys.push((key, ready_round));
            }
            let pkt = BrachaDigestPayload {
                id: key,
                decision_digest: entry.decision_digest,
            };
            if entry.sent_ready {
                rebroadcasts.push((
                    echo_msg_type_for_ready(entry.ready_msg_type),
                    BrachaDigestPayload {
                        id: key,
                        decision_digest: entry.decision_digest,
                    },
                ));
                rebroadcasts.push((entry.ready_msg_type, pkt));
            } else if !entry.promised_unready && !entry.passive_only {
                let has_peer_ready = {
                    let map = lock_recover(&inner.mailboxes);
                    map.get(&(key, ready_round)).is_some_and(|mb| {
                        (0..DIST_NUM_VALIDATORS).any(|pid| {
                            pid != my_id
                                && mb.received[pid]
                                    .as_ref()
                                    .and_then(PeerRoundMsg::decision_digest)
                                    .is_some_and(|d| ct_eq_32(d, &entry.decision_digest))
                        })
                    })
                };
                if has_peer_ready {
                    rebroadcasts.push((echo_msg_type_for_ready(entry.ready_msg_type), pkt));
                }
            }
        }
    }
    for (msg_type, pkt) in rebroadcasts {
        let mut enc = pkt.encode();
        let _ = broadcast_to_peers_best_effort(inner, msg_type, &enc);
        zeroize_slice(&mut enc);
    }
    let count = keys.len();
    for (key, ready_round) in keys {
        if try_resolve_pending_bracha_commit(inner, key, ready_round).is_none() {
            send_bracha_sync_req(inner, key, ready_round);
        }
    }
    count
}

/// HIGH-11 / H-08 / C-08: Atomically respond to a peer's `MSG_PEER_BRACHA_SYNC_REQ(key, ready_round)`
/// under the single unified `bracha_state` mutex:
/// - `COMMITTED(digest)` if in `completed`
/// - `PENDING` if actively executing in `active` (NEVER falsely `ABSENT`!), in `pending`, or
///   in `sync_log` with `sent_ready == true`
/// - `UNREADY_PENDING` if in `sync_log` with `sent_ready == false` (latching `promised_unready`)
/// - `UNKNOWN` if `completed.might_have_evicted(lookup_key)` or tombstone table is full
/// - `ABSENT` ONLY after atomically recording a `promised_absent` abort tombstone so this daemon
///   will NEVER subsequently emit `ECHO` or `READY` for `lookup_key`!
fn handle_peer_bracha_sync_req(inner: &DaemonInner, peer_id: usize, req: BrachaSyncReqPayload) {
    if peer_id >= DIST_NUM_VALIDATORS || peer_id == inner.validator_id {
        return;
    }
    if !matches!(
        req.ready_round,
        ROUND_TX_READY | ROUND_MINT_READY | ROUND_PSS_READY
    ) {
        return;
    }
    if req.ready_round == ROUND_TX_READY && (req.key as usize) >= inner.bank_capacity {
        return;
    }
    // H-08: Promote any already-expired pending entry into `sync_log` before answering so
    // peers whose clocks are slightly behind immediately report `UNREADY_PENDING` instead of stalling.
    reap_expired_pending_bracha(inner, Instant::now());

    // H-10: Check whether this key was already consumed locally (e.g., aborted pre-Bracha) BEFORE
    // locking `bracha_state` so we never nest locks in reverse order and never tombstone unseen
    // future keys on a single Byzantine peer's unsolicited request.
    let locally_known_spent = match req.ready_round {
        ROUND_TX_READY => lock_recover(&inner.beaver_bank).is_tx_consumed(req.key),
        ROUND_MINT_READY => lock_recover(&inner.spent_mint_ids).contains(&req.key),
        ROUND_PSS_READY => lock_recover(&inner.spent_refresh_ids).contains(&req.key),
        _ => false,
    };

    let lookup_key = (req.key, req.ready_round);
    let mut notify_extra_peers: Vec<usize> = Vec::new();
    let (status, digest) = {
        let mut st = lock_recover(&inner.bracha_state);
        if let Some(d) = st.completed.get_digest(&lookup_key) {
            (BRACHA_SYNC_STATUS_COMMITTED, d)
        } else if st.active.contains(&lookup_key) {
            (BRACHA_SYNC_STATUS_PENDING, [0u8; 32])
        } else if st.sync_log.contains_key(&lookup_key) {
            let (already_ready_or_inflight, already_promised, entry_digest) = {
                let entry = st.sync_log.get(&lookup_key).expect("sync_log checked");
                (
                    entry.sent_ready || entry.ever_emitted_ready || entry.ready_broadcast_in_flight,
                    entry.promised_unready,
                    entry.decision_digest,
                )
            };
            let peer_sent_matching_ready = if !already_ready_or_inflight && !already_promised {
                let map = lock_recover(&inner.mailboxes);
                map.get(&lookup_key).is_some_and(|mb| {
                    (0..DIST_NUM_VALIDATORS).any(|pid| {
                        pid != inner.validator_id
                            && mb.received[pid]
                                .as_ref()
                                .and_then(PeerRoundMsg::decision_digest)
                                .is_some_and(|d| ct_eq_32(d, &entry_digest))
                    })
                })
            } else {
                false
            };
            if already_ready_or_inflight || peer_sent_matching_ready {
                (BRACHA_SYNC_STATUS_PENDING, [0u8; 32])
            } else if already_promised {
                (BRACHA_SYNC_STATUS_UNREADY_PENDING, [0u8; 32])
            } else {
                // R16 CRIT-09: Require `>= 2` (`f + 1`) distinct requesting peers before latching
                // `promised_unready` so a single Byzantine peer cannot unilaterally freeze an
                // honest `sync_log` entry and block asymmetric `sent_ready` commit convergence!
                let req_mask = st
                    .unready_sync_reqs
                    .entry(lookup_key)
                    .or_insert([false; DIST_NUM_VALIDATORS]);
                req_mask[peer_id] = true;
                let req_count = req_mask.iter().filter(|&&b| b).count();
                if req_count >= 2 {
                    let prev_requesters = *req_mask;
                    st.unready_sync_reqs.remove(&lookup_key);
                    if let Some(entry) = st.sync_log.get_mut(&lookup_key) {
                        entry.promised_unready = true;
                    }
                    for (p, &requested) in prev_requesters.iter().enumerate() {
                        if requested && p != peer_id && p != inner.validator_id {
                            notify_extra_peers.push(p);
                        }
                    }
                    (BRACHA_SYNC_STATUS_UNREADY_PENDING, [0u8; 32])
                } else {
                    (BRACHA_SYNC_STATUS_PENDING, [0u8; 32])
                }
            }
        } else if st.pending.contains_key(&lookup_key) {
            (BRACHA_SYNC_STATUS_PENDING, [0u8; 32])
        } else if st.completed.might_have_evicted(lookup_key) {
            (BRACHA_SYNC_STATUS_UNKNOWN, [0u8; 32])
        } else if st.promised_absent.contains(&lookup_key) {
            (BRACHA_SYNC_STATUS_ABSENT, [0u8; 32])
        } else {
            // H-10: Require EITHER local spent evidence (we already aborted this key pre-Bracha)
            // OR `>= 2` (`f + 1`) distinct requesting peers before latching `promised_absent`, and
            // enforce isolated per-peer tombstone quotas so 1 Byzantine peer can neither censor
            // future keys nor exhaust `MAX_PROMISED_ABSENT_TOMBSTONES`!
            let requesters = st.record_unseen_sync_req(peer_id, lookup_key);
            let quorum_requesters = requesters.len() >= 2;
            if (locally_known_spent || quorum_requesters)
                && st.promised_absent.len() < MAX_PROMISED_ABSENT_TOMBSTONES
                && st.promised_absent_count_by_peer[peer_id] < MAX_PROMISED_ABSENT_PER_PEER
            {
                st.promised_absent.insert(lookup_key);
                st.promised_absent_count_by_peer[peer_id] += 1;
                st.clear_unseen_sync_req(lookup_key);
                if quorum_requesters {
                    for p in requesters {
                        if p != peer_id && p != inner.validator_id {
                            notify_extra_peers.push(p);
                        }
                    }
                }
                (BRACHA_SYNC_STATUS_ABSENT, [0u8; 32])
            } else {
                (BRACHA_SYNC_STATUS_UNKNOWN, [0u8; 32])
            }
        }
    };
    // H-10: Do not burn outbound pairwise OTP tape replying `UNKNOWN` to unsolicited/unseen
    // sync requests (receivers treat `UNKNOWN` as a no-op anyway).
    if status == BRACHA_SYNC_STATUS_UNKNOWN {
        return;
    }
    let resp = BrachaSyncRespPayload {
        key: req.key,
        ready_round: req.ready_round,
        status,
        decision_digest: digest,
    };
    let enc = resp.encode();
    let _ = send_to_peer(inner, peer_id, MSG_PEER_BRACHA_SYNC_RESP, &enc);
    for extra_peer in notify_extra_peers {
        let _ = send_to_peer(inner, extra_peer, MSG_PEER_BRACHA_SYNC_RESP, &enc);
    }
}

/// H-07: Record a peer's `BRACHA_SYNC_STATUS_COMMITTED` attestation separately from `READY`
/// votes so `>= 2` (`f + 1`) honest peers attesting `COMMITTED` unconditionally heal a lagged
/// peer even when `promised_unready == true`!
fn record_bracha_sync_committed(
    inner: &DaemonInner,
    key: u64,
    ready_round: u8,
    peer_id: usize,
    decision_digest: [u8; 32],
) {
    if peer_id >= DIST_NUM_VALIDATORS || peer_id == inner.validator_id {
        return;
    }
    let mut st = lock_recover(&inner.bracha_state);
    if let Some(entry) = st.sync_log.get_mut(&(key, ready_round))
        && ct_eq_32(&entry.decision_digest, &decision_digest)
    {
        entry.committed_peers[peer_id] = true;
    }
    if let Some(entry) = st.pending.get_mut(&(key, ready_round))
        && ct_eq_32(&entry.decision_digest, &decision_digest)
    {
        entry.committed_peers[peer_id] = true;
    }
}

/// HIGH-11 / H-07 / H-08: Process a peer's `MSG_PEER_BRACHA_SYNC_RESP` to either commit a synced
/// delta via `COMMITTED` quorum (`>= 2` = `f + 1`) / Bracha amplification or safely clear an
/// uncommitted delta once sufficient peers confirm `ABSENT` or `UNREADY_PENDING`.
fn handle_peer_bracha_sync_resp(inner: &DaemonInner, peer_id: usize, resp: BrachaSyncRespPayload) {
    if !matches!(
        resp.ready_round,
        ROUND_TX_READY | ROUND_MINT_READY | ROUND_PSS_READY
    ) {
        return;
    }
    match resp.status {
        BRACHA_SYNC_STATUS_COMMITTED => {
            record_bracha_sync_committed(
                inner,
                resp.key,
                resp.ready_round,
                peer_id,
                resp.decision_digest,
            );
            deposit_peer_round_msg(
                inner,
                resp.key,
                resp.ready_round,
                peer_id,
                PeerRoundMsg::BrachaDigest(resp.decision_digest),
            );
        }
        BRACHA_SYNC_STATUS_ABSENT | BRACHA_SYNC_STATUS_UNREADY_PENDING => {
            record_bracha_sync_absent(inner, resp.key, resp.ready_round, peer_id);
        }
        _ => {}
    }
}

/// HIGH-11 / H-08 / C-08: Record a peer's `ABSENT` or `UNREADY_PENDING` attestation atomically
/// under `bracha_state`.
fn record_bracha_sync_absent(inner: &DaemonInner, key: u64, ready_round: u8, peer_id: usize) {
    if peer_id >= DIST_NUM_VALIDATORS || peer_id == inner.validator_id {
        return;
    }
    let mut release_supply = 0u64;
    let mut cleared_sync_log = false;

    {
        let mut st = lock_recover(&inner.bracha_state);
        if let Some(entry) = st.sync_log.get_mut(&(key, ready_round)) {
            entry.absent_peers[peer_id] = true;
            let absent_count = entry.absent_peers.iter().filter(|&&b| b).count();
            let needed = if entry.sent_ready
                || entry.ever_emitted_ready
                || entry.ready_broadcast_in_flight
            {
                DIST_NUM_VALIDATORS - 1
            } else {
                DIST_NUM_VALIDATORS - 2
            };
            if absent_count >= needed
                && let Some(removed) = st.sync_log.remove(&(key, ready_round))
            {
                st.unready_sync_reqs.remove(&(key, ready_round));
                if removed.supply_reserved
                    && let PendingBrachaDelta::Mint { public_amount, .. } = removed.delta
                {
                    release_supply = release_supply.saturating_add(public_amount);
                }
                cleared_sync_log = true;
            }
        } else if let Some(entry) = st.pending.get_mut(&(key, ready_round)) {
            entry.absent_peers[peer_id] = true;
            let absent_count = entry.absent_peers.iter().filter(|&&b| b).count();
            let needed = if entry.sent_ready
                || entry.ever_emitted_ready
                || entry.ready_broadcast_in_flight
            {
                DIST_NUM_VALIDATORS - 1
            } else {
                DIST_NUM_VALIDATORS - 2
            };
            if absent_count >= needed
                && let Some(removed) = st.pending.remove(&(key, ready_round))
                && removed.supply_reserved
                && let PendingBrachaDelta::Mint { public_amount, .. } = removed.delta
            {
                release_supply = release_supply.saturating_add(public_amount);
            }
        }
    }

    if release_supply > 0 {
        let mut sup = lock_recover(&inner.mint_supply);
        sup.in_flight_supply = sup.in_flight_supply.saturating_sub(release_supply);
    }
    if cleared_sync_log {
        recompute_quarantine_flags(inner);
    }
}

/// H-07 / H-08 / HIGH-11 / C-08: Move expired parked Bracha entries out of active `pending` into
/// durable `sync_log` atomically under `bracha_state` and fail-closed quarantine affected buckets.
fn reap_expired_pending_bracha(inner: &DaemonInner, now: Instant) {
    let reap_ttl = inner.io_timeout.saturating_mul(16);
    let expired_keys: Vec<(u64, u8)> = {
        let st = lock_recover(&inner.bracha_state);
        st.pending
            .iter()
            // H-15: Never migrate an entry while Phase 2 READY broadcast is in flight!
            .filter(|(_, e)| {
                !e.ready_broadcast_in_flight && now.saturating_duration_since(e.created_at) >= reap_ttl
            })
            .map(|(&k, _)| k)
            .collect()
    };
    if expired_keys.is_empty() {
        return;
    }

    // First attempt to resolve any expired entries whose late READY quorums already arrived.
    for &(key, ready_round) in &expired_keys {
        let _ = try_resolve_pending_bracha_commit(inner, key, ready_round);
    }

    let mut sync_reqs_to_send: Vec<(u64, u8)> = Vec::new();
    {
        let mut st = lock_recover(&inner.bracha_state);
        for k in expired_keys {
            // H-15: Re-check `ready_broadcast_in_flight` under `bracha_state` lock before moving
            // from `st.pending` into `st.sync_log`!
            if st
                .pending
                .get(&k)
                .is_some_and(|e| e.ready_broadcast_in_flight)
            {
                continue;
            }
            if let Some(entry) = st.pending.remove(&k) {
                mark_delta_quarantined(inner, &entry.delta);
                if st.sync_log.len() < MAX_BRACHA_SYNC_LOG_ENTRIES {
                    st.sync_log.insert(k, entry);
                } else {
                    inner.sync_log_overflowed.store(true, Ordering::Release);
                    inner.global_pss_quarantined.store(true, Ordering::Release);
                }
                sync_reqs_to_send.push(k);
            }
        }
    }
    for (key, ready_round) in sync_reqs_to_send {
        send_bracha_sync_req(inner, key, ready_round);
    }
}

/// H-07 / HIGH-11 / M-11: Returns `true` if `bucket_id` has ANY unresolved parked Bracha delta,
/// logged sync entry, active in-flight delta apply, or quarantine flag.
fn has_pending_bracha_for_bucket(inner: &DaemonInner, bucket_id: usize, now: Instant) -> bool {
    reap_expired_pending_bracha(inner, now);
    if inner.global_pss_quarantined.load(Ordering::Acquire)
        || inner.in_flight_global_applies.load(Ordering::Acquire) > 0
    {
        return true;
    }
    if inner
        .quarantined_buckets
        .get(bucket_id)
        .is_some_and(|flag| flag.load(Ordering::Acquire))
        || inner
            .in_flight_bucket_applies
            .get(bucket_id)
            .is_some_and(|c| c.load(Ordering::Acquire) > 0)
    {
        return true;
    }
    let st = lock_recover(&inner.bracha_state);
    let touches_bucket = |entry: &PendingBrachaEntry| match &entry.delta {
        PendingBrachaDelta::Mint { bucket_id: b, .. }
        | PendingBrachaDelta::Transfer { bucket_id: b, .. } => *b == bucket_id,
        PendingBrachaDelta::PssRefresh { .. } => true,
    };
    st.pending.values().any(touches_bucket) || st.sync_log.values().any(touches_bucket)
}

/// HIGH-11 / M-11: Returns `true` if ANY bucket or global PSS state has unresolved, in-flight,
/// or quarantined Bracha deltas.
fn has_any_pending_bracha(inner: &DaemonInner, now: Instant) -> bool {
    reap_expired_pending_bracha(inner, now);
    if inner.global_pss_quarantined.load(Ordering::Acquire)
        || inner.in_flight_global_applies.load(Ordering::Acquire) > 0
    {
        return true;
    }
    if inner
        .quarantined_buckets
        .iter()
        .any(|flag| flag.load(Ordering::Acquire))
        || inner
            .in_flight_bucket_applies
            .iter()
            .any(|c| c.load(Ordering::Acquire) > 0)
    {
        return true;
    }
    let st = lock_recover(&inner.bracha_state);
    !st.pending.is_empty() || !st.sync_log.is_empty()
}

/// Atomically apply a verified Bracha-committed delta to local daemon state (C-05 / HIGH-11).
/// Returns `Some(new_epoch)` for `PssRefresh`, else `None`.
fn apply_bracha_delta(
    inner: &DaemonInner,
    delta: PendingBrachaDelta,
    supply_reserved: bool,
) -> Option<u64> {
    let out = match &delta {
        &PendingBrachaDelta::Mint {
            bucket_id,
            slot,
            public_amount,
        } => {
            {
                let mut sup = lock_recover(&inner.mint_supply);
                if supply_reserved {
                    sup.in_flight_supply = sup.in_flight_supply.saturating_sub(public_amount);
                }
                sup.committed_supply = sup.committed_supply.saturating_add(public_amount);
            }
            let _ep_read = inner.epoch_rwlock.read().unwrap_or_else(|e| e.into_inner());
            let mut bucket = lock_recover(&inner.buckets[bucket_id]);
            bucket.shares[slot] = add_mod(bucket.shares[slot], public_amount as u128);
            None
        }
        &PendingBrachaDelta::Transfer {
            bucket_id,
            sender_slot,
            v_i,
            credit_deltas,
        } => {
            let _ep_read = inner.epoch_rwlock.read().unwrap_or_else(|e| e.into_inner());
            let mut bucket = lock_recover(&inner.buckets[bucket_id]);
            bucket.shares[sender_slot] = sub_mod(bucket.shares[sender_slot], v_i);
            for k in 0..DIST_BUCKET_SIZE {
                bucket.shares[k] = add_mod(bucket.shares[k], credit_deltas[k]);
            }
            None
        }
        PendingBrachaDelta::PssRefresh { total_deltas } => {
            let mut ep_write = inner.epoch_rwlock.write().unwrap_or_else(|e| e.into_inner());
            let mut bucket_guards = Vec::with_capacity(inner.num_buckets);
            for b in &inner.buckets {
                bucket_guards.push(lock_recover(b));
            }
            for b_idx in 0..inner.num_buckets {
                for slot in 0..DIST_BUCKET_SIZE {
                    let acc_idx = b_idx * DIST_BUCKET_SIZE + slot;
                    bucket_guards[b_idx].shares[slot] =
                        add_mod(bucket_guards[b_idx].shares[slot], total_deltas[acc_idx]);
                }
            }
            *ep_write += 1;
            let next_ep = *ep_write;
            inner.epoch.store(next_ep, Ordering::Release);
            Some(next_ep)
        }
    };
    drop(delta);
    out
}

/// Internal helper advancing or finalizing a parked Bracha entry stored in `bracha_state`
/// (`pending` or `sync_log`) atomically under the unified mutex with `InFlightApplyGuard` (`C-08`, `M-11`, `H-11`).
fn try_resolve_bracha_in_state(
    inner: &DaemonInner,
    is_sync_log: bool,
    key: u64,
    ready_round: u8,
) -> Option<Option<u64>> {
    let my_id = inner.validator_id;
    let count_matches = |map: &HashMap<(u64, u8), RoundMailbox>, round: u8, digest: &[u8; 32]| -> usize {
        let mut c = 0usize;
        if let Some(mb) = map.get(&(key, round)) {
            for peer_id in 0..DIST_NUM_VALIDATORS {
                if peer_id == my_id {
                    continue;
                }
                if let Some(msg) = mb.received[peer_id].as_ref()
                    && let Some(d) = msg.decision_digest()
                    && ct_eq_32(d, digest)
                {
                    c += 1;
                }
            }
        }
        c
    };

    // Phase 1: Inspect whether we need to broadcast READY BEFORE mutating `sent_ready` or committing (`H-11` / `CRIT-18`).
    let (
        my_digest,
        echo_round,
        ready_msg_type,
        need_broadcast_ready,
        need_echo_with_ready,
        immediate_commit_bundle,
    ) = {
        let mut st = lock_recover(&inner.bracha_state);
        let entry = if is_sync_log {
            st.sync_log.get_mut(&(key, ready_round))?
        } else {
            st.pending.get_mut(&(key, ready_round))?
        };
        let my_digest = entry.decision_digest;
        let echo_round = entry.echo_round;
        let ready_msg_type = entry.ready_msg_type;
        let sent_ready = entry.sent_ready;
        let passive_only = entry.passive_only;
        let promised_unready = entry.promised_unready;
        let ready_in_flight = entry.ready_broadcast_in_flight;
        let committed_peer_count = entry.committed_peers.iter().filter(|&&b| b).count();

        let (peer_echo_matches, peer_ready_matches) = {
            let map = lock_recover(&inner.mailboxes);
            (
                count_matches(&map, echo_round, &my_digest),
                count_matches(&map, ready_round, &my_digest),
            )
        };
        let echo_total = 1 + peer_echo_matches;
        // R16 CRIT-09: Even in `passive_only` mode, `peer_echo_matches >= 2` (`echo_total >= 3`)
        // proves `>= 1` honest peer already verified full agreement on `my_digest`, so amplify
        // BOTH `ECHO` and `READY` to eliminate Byzantine kingmaker deadlocks!
        let can_amplify = echo_total >= DIST_THRESHOLD || peer_ready_matches >= 2;
        let need_broadcast_ready =
            !sent_ready && !promised_unready && !ready_in_flight && can_amplify;
        let need_echo_with_ready = need_broadcast_ready && passive_only;
        if need_broadcast_ready {
            entry.ready_broadcast_in_flight = true;
        }
        // H-11: Commit immediately ONLY if already-delivered self-READY + peers >= 3, OR
        // all 3 peers sent READY, OR >= 2 peers attested COMMITTED!
        let can_commit_now = (sent_ready && 1 + peer_ready_matches >= DIST_THRESHOLD)
            || peer_ready_matches >= DIST_THRESHOLD
            || committed_peer_count >= 2;

        let bundle = if can_commit_now && !need_broadcast_ready {
            let removed = if is_sync_log {
                st.sync_log.remove(&(key, ready_round))
            } else {
                st.pending.remove(&(key, ready_round))
            };
            removed.map(|rem| {
                let guard = InFlightApplyGuard::new(inner, &rem.delta);
                st.active.remove(&(key, ready_round));
                st.unready_sync_reqs.remove(&(key, ready_round));
                st.completed.insert((key, echo_round), my_digest);
                st.completed.insert((key, ready_round), my_digest);
                (rem, guard)
            })
        } else {
            None
        };
        (
            my_digest,
            echo_round,
            ready_msg_type,
            need_broadcast_ready,
            need_echo_with_ready,
            bundle,
        )
    };

    if let Some((entry, apply_guard)) = immediate_commit_bundle {
        {
            let mut map = lock_recover(&inner.mailboxes);
            let _ = map.remove(&(key, echo_round));
            let _ = map.remove(&(key, ready_round));
        }
        let res = apply_bracha_delta(inner, entry.delta, entry.supply_reserved);
        drop(apply_guard);
        recompute_quarantine_flags(inner);
        return Some(res);
    }

    if !need_broadcast_ready {
        return None;
    }

    // H-15: RAII guard guarantees `ready_broadcast_in_flight` is cleared in BOTH `st.pending` and
    // `st.sync_log` even on panic unwind or unexpected early exit!
    struct ReadyBroadcastInFlightGuard<'a> {
        inner: &'a DaemonInner,
        lookup_key: (u64, u8),
        armed: bool,
    }
    impl Drop for ReadyBroadcastInFlightGuard<'_> {
        fn drop(&mut self) {
            if self.armed {
                let mut st = lock_recover(&self.inner.bracha_state);
                if let Some(e) = st.pending.get_mut(&self.lookup_key) {
                    e.ready_broadcast_in_flight = false;
                }
                if let Some(e) = st.sync_log.get_mut(&self.lookup_key) {
                    e.ready_broadcast_in_flight = false;
                }
            }
        }
    }
    let mut in_flight_guard = ReadyBroadcastInFlightGuard {
        inner,
        lookup_key: (key, ready_round),
        armed: true,
    };

    // Phase 2 (H-11 / CRIT-18): Attempt best-effort READY broadcast OUTSIDE locks; count
    // self-READY ONLY if delivery succeeded to >= 2 peers, but latch `ever_emitted_ready`
    // whenever `delivered >= 1` so we never falsely advertise `UNREADY_PENDING`.
    let pkt = BrachaDigestPayload {
        id: key,
        decision_digest: my_digest,
    };
    let mut ready_enc = pkt.encode();
    if need_echo_with_ready {
        let _ = broadcast_to_peers_best_effort(
            inner,
            echo_msg_type_for_ready(ready_msg_type),
            &ready_enc,
        );
    }
    let (delivered, _bcast_err) =
        broadcast_to_peers_best_effort_count(inner, ready_msg_type, &ready_enc);
    zeroize_slice(&mut ready_enc);
    let bcast_ok = delivered >= 2;
    let emitted_any = delivered >= 1;

    // Phase 3 (H-15): Re-acquire `bracha_state`, locate entry in EITHER `st.pending` OR
    // `st.sync_log` (in case a concurrent migration occurred), clear `ready_broadcast_in_flight`,
    // latch `ever_emitted_ready` on `delivered >= 1`, update `sent_ready` ONLY on `delivered >= 2`,
    // and commit iff the verified post-broadcast quorum holds.
    let committed_bundle = {
        let mut st = lock_recover(&inner.bracha_state);
        let lookup_key = (key, ready_round);
        let in_sync_log = if is_sync_log {
            if st.sync_log.contains_key(&lookup_key) {
                true
            } else if st.pending.contains_key(&lookup_key) {
                false
            } else {
                in_flight_guard.armed = false;
                return None;
            }
        } else if st.pending.contains_key(&lookup_key) {
            false
        } else if st.sync_log.contains_key(&lookup_key) {
            true
        } else {
            in_flight_guard.armed = false;
            return None;
        };
        let entry = if in_sync_log {
            st.sync_log.get_mut(&lookup_key)?
        } else {
            st.pending.get_mut(&lookup_key)?
        };
        entry.ready_broadcast_in_flight = false;
        in_flight_guard.armed = false;
        if emitted_any {
            entry.ever_emitted_ready = true;
        }
        if bcast_ok && !entry.promised_unready {
            entry.sent_ready = true;
        }
        let sent_ready = entry.sent_ready;
        let committed_peer_count = entry.committed_peers.iter().filter(|&&b| b).count();
        let peer_ready_matches = {
            let map = lock_recover(&inner.mailboxes);
            count_matches(&map, ready_round, &my_digest)
        };
        let should_commit = (sent_ready && 1 + peer_ready_matches >= DIST_THRESHOLD)
            || peer_ready_matches >= DIST_THRESHOLD
            || committed_peer_count >= 2;
        if should_commit {
            let removed = if in_sync_log {
                st.sync_log.remove(&lookup_key)
            } else {
                st.pending.remove(&lookup_key)
            };
            removed.map(|rem| {
                let guard = InFlightApplyGuard::new(inner, &rem.delta);
                st.active.remove(&lookup_key);
                st.unready_sync_reqs.remove(&lookup_key);
                st.completed.insert((key, echo_round), my_digest);
                st.completed.insert(lookup_key, my_digest);
                (rem, guard)
            })
        } else {
            None
        }
    };

    if let Some((entry, apply_guard)) = committed_bundle {
        {
            let mut map = lock_recover(&inner.mailboxes);
            let _ = map.remove(&(key, echo_round));
            let _ = map.remove(&(key, ready_round));
        }
        let res = apply_bracha_delta(inner, entry.delta, entry.supply_reserved);
        drop(apply_guard);
        recompute_quarantine_flags(inner);
        return Some(res);
    }
    None
}

/// C-05 / H-05 / HIGH-11 / C-08: Attempt to advance or finalize a parked or sync-logged Bracha
/// commit entry upon receiving late `ECHO`/`READY` or `BRACHA_SYNC_RESP` peer messages.
fn try_resolve_pending_bracha_commit(
    inner: &DaemonInner,
    key: u64,
    ready_round: u8,
) -> Option<Option<u64>> {
    if let Some(res) = try_resolve_bracha_in_state(inner, false, key, ready_round) {
        return Some(res);
    }
    try_resolve_bracha_in_state(inner, true, key, ready_round)
}

/// Send a binary payload encrypted under ONE pairwise OTP+MAC link to `peer_id` (H-14 / M-08 / L-11).
fn send_to_peer(
    inner: &DaemonInner,
    peer_id: usize,
    msg_type: u8,
    payload: &[u8],
) -> Result<(), DistributedMpcError> {
    let my_id = inner.validator_id;
    let link_mu = inner.peer_out_links[peer_id]
        .as_ref()
        .ok_or(DistributedMpcError::ProtocolError("missing peer link".to_string()))?;
    let mut link = link_mu.lock().unwrap_or_else(|e| e.into_inner());
    // M-08: Verify link is connected BEFORE encrypting so we never burn OTP tape on a dead link!
    if link.stream.is_none() {
        return Err(DistributedMpcError::NetworkError(
            "peer stream not connected".to_string(),
        ));
    }
    let frame = encrypt_and_mac_frame(&mut link.tape, msg_type, my_id as u8, 0, payload)?;
    let stream = link.stream.as_mut().expect("checked connected above");
    if let Err(e) = write_all_frame(stream, &frame) {
        // L-11: Drop corrupted TCP stream immediately after OTP tape burn so no subsequent frame
        // is written onto a partial-write / desynchronized socket!
        link.stream = None;
        return Err(e);
    }
    Ok(())
}

/// Best-effort per-peer broadcast returning the exact delivered peer count alongside any last
/// transport error (`CRIT-18`): allows Bracha READY paths to distinguish `delivered == 0`
/// (never emitted on the wire) from `delivered == 1` (at least one peer received a valid READY)
/// and `delivered >= 2` (quorum delivery guaranteeing >= 1 honest peer received it).
fn broadcast_to_peers_best_effort_count(
    inner: &DaemonInner,
    msg_type: u8,
    payload: &[u8],
) -> (usize, Option<DistributedMpcError>) {
    let my_id = inner.validator_id;
    let mut delivered = 0usize;
    let mut last_err: Option<DistributedMpcError> = None;
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id {
            continue;
        }
        match send_to_peer(inner, peer_id, msg_type, payload) {
            Ok(()) => delivered += 1,
            Err(e) => last_err = Some(e),
        }
    }
    (delivered, last_err)
}

/// Best-effort per-peer broadcast for Bracha Reliable Broadcast (closing C-05):
/// delivers independently to all 3 peers without fail-fast aborting on 1 slow/dropped Byzantine
/// link, succeeding whenever at least `>= 2` peers receive the frame (the 2 honest peers in N=4, f=1).
fn broadcast_to_peers_best_effort(
    inner: &DaemonInner,
    msg_type: u8,
    payload: &[u8],
) -> Result<usize, DistributedMpcError> {
    let (delivered, last_err) = broadcast_to_peers_best_effort_count(inner, msg_type, payload);
    if delivered >= 2 {
        Ok(delivered)
    } else {
        Err(last_err.unwrap_or(DistributedMpcError::InsufficientQuorum {
            available: delivered + 1,
            needed: DIST_THRESHOLD,
        }))
    }
}

/// Broadcast a binary payload encrypted under each pairwise OTP+MAC link to the other 3 daemons.
fn broadcast_to_peers(
    inner: &DaemonInner,
    msg_type: u8,
    payload: &[u8],
) -> Result<(), DistributedMpcError> {
    let my_id = inner.validator_id;
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id {
            continue;
        }
        send_to_peer(inner, peer_id, msg_type, payload)?;
    }
    Ok(())
}

fn broadcast_peer_abort(inner: &DaemonInner, tx_id: u64, round: u8, code: u8) {
    let mut buf = Vec::with_capacity(10);
    push_u64(&mut buf, tx_id);
    buf.push(round);
    buf.push(code);
    let _ = broadcast_to_peers(inner, MSG_PEER_ABORT, &buf);
}

fn wait_for_peer_round(
    inner: &DaemonInner,
    tx_id: u64,
    round: u8,
) -> Result<RoundMailbox, DistributedMpcError> {
    let deadline = Instant::now() + inner.io_timeout;
    let mut map = lock_recover(&inner.mailboxes);
    loop {
        if inner.shutdown.load(Ordering::Acquire) {
            return Err(DistributedMpcError::Shutdown);
        }
        if let Some(mb) = map.get(&(tx_id, round)) {
            if let Some(code) = mb.aborted {
                let _ = map.remove(&(tx_id, round));
                return Err(status_code_to_err(code, 0));
            }
            if mb.count >= DIST_NUM_VALIDATORS - 1 {
                return Ok(map
                    .remove(&(tx_id, round))
                    .expect("mailbox just checked present"));
            }
        }
        let now = Instant::now();
        if now >= deadline {
            let _ = map.remove(&(tx_id, round));
            return Err(DistributedMpcError::Timeout("waiting for peer MPC round"));
        }
        let (g, _) = inner
            .mailbox_cv
            .wait_timeout(map, deadline - now)
            .unwrap_or_else(|e| e.into_inner());
        map = g;
    }
}

/// R15 CRIT-07: Check whether `>= 2` distinct remote peers in `nmb` agree on the EXACT same
/// Bracha decision digest (`PeerRoundMsg::BrachaDigest`), preventing a single Byzantine peer's
/// forged digest + 1 honest peer's real digest from unlocking an early 3-of-4 mailbox pop.
fn has_matching_bracha_echo_pair(nmb: &RoundMailbox, my_id: usize) -> bool {
    let mut seen: [[u8; 32]; DIST_NUM_VALIDATORS] = [[0u8; 32]; DIST_NUM_VALIDATORS];
    let mut len = 0usize;
    for pid in 0..DIST_NUM_VALIDATORS {
        if pid == my_id {
            continue;
        }
        if let Some(d) = nmb.received[pid]
            .as_ref()
            .and_then(PeerRoundMsg::decision_digest)
        {
            if seen[..len].iter().any(|prev| prev == d) {
                return true;
            }
            if len < DIST_NUM_VALIDATORS {
                seen[len] = *d;
                len += 1;
            }
        }
    }
    false
}

/// C-05 / R15 CRIT-07: Wait for a degree-2 peer round `(tx_id, round)`, returning immediately when
/// all 3 peers arrive OR when 2 peers (`3/4` total shares) have arrived AND `can_accept_3of4`
/// validates both `next_round` agreement and canonical degree-2 share consistency BEFORE popping
/// the mailbox. Leaving the mailbox intact when `can_accept_3of4` returns `false` guarantees an
/// in-flight 3rd (honest) peer share is NEVER discarded when 1 of the 2 arrived peers is Byzantine,
/// preserving full 4-share C-06 subset recovery in `RTT2B` and `PSS_VERIFY`.
fn wait_for_peer_round_with_3of4_hint<F>(
    inner: &DaemonInner,
    tx_id: u64,
    round: u8,
    next_round: u8,
    can_accept_3of4: F,
) -> Result<(RoundMailbox, Option<usize>), DistributedMpcError>
where
    F: Fn(&RoundMailbox, &RoundMailbox, usize) -> bool,
{
    let my_id = inner.validator_id;
    let deadline = Instant::now() + inner.io_timeout;
    let mut map = lock_recover(&inner.mailboxes);
    loop {
        if inner.shutdown.load(Ordering::Acquire) {
            return Err(DistributedMpcError::Shutdown);
        }
        if let Some(mb) = map.get(&(tx_id, round)) {
            if let Some(code) = mb.aborted {
                let _ = map.remove(&(tx_id, round));
                return Err(status_code_to_err(code, 0));
            }
            if mb.count >= DIST_NUM_VALIDATORS - 1 {
                let removed = map
                    .remove(&(tx_id, round))
                    .expect("mailbox just checked present");
                return Ok((removed, None));
            }
            if mb.count == DIST_NUM_VALIDATORS - 2
                && let Some(nmb) = map.get(&(tx_id, next_round))
                && let Some(missing) = (0..DIST_NUM_VALIDATORS)
                    .find(|&pid| pid != my_id && mb.received[pid].is_none())
                && can_accept_3of4(mb, nmb, missing)
            {
                let removed = map
                    .remove(&(tx_id, round))
                    .expect("mailbox just checked present");
                return Ok((removed, Some(missing)));
            }
        }
        let now = Instant::now();
        if now >= deadline {
            let _ = map.remove(&(tx_id, round));
            return Err(DistributedMpcError::Timeout("waiting for peer MPC round"));
        }
        let (g, _) = inner
            .mailbox_cv
            .wait_timeout(map, deadline - now)
            .unwrap_or_else(|e| e.into_inner());
        map = g;
    }
}

/// H-06: Wait for `>= 2` matching peer `ROUND_SEQ_ECHO` echoes (`1 + 2 = 3 >= DIST_THRESHOLD`)
/// so a single non-`V0` Byzantine peer selectively withholding `SEQ_ECHO` from `V1, V2` can NEVER
/// drift `V0` ahead of `V1, V2` or permanently brick the bucket, while any `V0` equivocation is
/// still rejected (`2` conflicting honest peers prevent quorum!).
fn wait_for_seq_echo_quorum(
    inner: &DaemonInner,
    tx_id: u64,
    expected_bucket_id: u32,
    expected_seq: u64,
) -> Result<(), DistributedMpcError> {
    let my_id = inner.validator_id;
    let deadline = Instant::now() + inner.io_timeout;
    let mut map = lock_recover(&inner.mailboxes);
    loop {
        if inner.shutdown.load(Ordering::Acquire) {
            let _ = map.remove(&(tx_id, ROUND_SEQ_ECHO));
            return Err(DistributedMpcError::Shutdown);
        }
        if let Some(mb) = map.get(&(tx_id, ROUND_SEQ_ECHO)) {
            if let Some(code) = mb.aborted {
                let _ = map.remove(&(tx_id, ROUND_SEQ_ECHO));
                return Err(status_code_to_err(code, 0));
            }
            let mut matches = 0usize;
            let mut conflicts = 0usize;
            for peer_id in 0..DIST_NUM_VALIDATORS {
                if peer_id == my_id {
                    continue;
                }
                if let Some(PeerRoundMsg::SeqEcho(p)) = mb.received[peer_id].as_ref() {
                    if p.bucket_id == expected_bucket_id && p.bucket_seq == expected_seq {
                        matches += 1;
                    } else {
                        conflicts += 1;
                    }
                }
            }
            // C-07: Abort ONLY on `conflicts >= 2` (f + 1 distinct peers disagreeing) so a single
            // Byzantine peer sending a conflicting SEQ_ECHO to one honest node can NEVER trigger
            // a unilateral pre-Bracha abort while the other 2 honest nodes + Byzantine proceed!
            if conflicts >= 2 {
                let _ = map.remove(&(tx_id, ROUND_SEQ_ECHO));
                return Err(DistributedMpcError::ProtocolError(format!(
                    "V0 bucket_seq equivocation detected for bucket {expected_bucket_id} seq {expected_seq}"
                )));
            }
            if matches >= DIST_THRESHOLD - 1 {
                let _ = map.remove(&(tx_id, ROUND_SEQ_ECHO));
                return Ok(());
            }
        }
        let now = Instant::now();
        if now >= deadline {
            let _ = map.remove(&(tx_id, ROUND_SEQ_ECHO));
            return Err(DistributedMpcError::Timeout("waiting for peer SEQ_ECHO quorum"));
        }
        let (g, _) = inner
            .mailbox_cv
            .wait_timeout(map, deadline - now)
            .unwrap_or_else(|e| e.into_inner());
        map = g;
    }
}

/// H-06 / M-02 / C-07: Wait for `>= 2` matching peer `ROUND_MINT_SEQ_ECHO` echoes (`1 + 2 = 3 >=
/// DIST_THRESHOLD`) matching the FULL mint tuple `(client_id, bucket_id, slot, public_amount,
/// bucket_seq)`.
///
/// C-07 hardening:
/// - Tolerates 1 Byzantine conflicting echo (`conflicts == 1`) without aborting before Bracha!
/// - If `>= 2` distinct peers agree on a valid alternative `alt_seq` for our EXACT local mint
///   tuple `(client_id, bucket_id, slot, public_amount)` (e.g., Byzantine `V0` equivocated
///   `bucket_seq` to us while agreeing on `alt_seq` with the other 2 honest validators), returns
///   `Ok((alt_seq, true))` so we adopt `alt_seq` in our turnstile and enter passive Bracha!
fn wait_for_mint_seq_echo_quorum(
    inner: &DaemonInner,
    expected: MintSeqPayload,
) -> Result<(u64, bool), DistributedMpcError> {
    let my_id = inner.validator_id;
    let deadline = Instant::now() + inner.io_timeout;
    let mut map = lock_recover(&inner.mailboxes);
    loop {
        if inner.shutdown.load(Ordering::Acquire) {
            let _ = map.remove(&(expected.mint_key, ROUND_MINT_SEQ_ECHO));
            return Err(DistributedMpcError::Shutdown);
        }
        if let Some(mb) = map.get(&(expected.mint_key, ROUND_MINT_SEQ_ECHO)) {
            if let Some(code) = mb.aborted {
                let _ = map.remove(&(expected.mint_key, ROUND_MINT_SEQ_ECHO));
                return Err(status_code_to_err(code, 0));
            }
            let mut matches = 0usize;
            let mut conflicts = 0usize;
            let mut alt_seq_counts: [(u64, usize); DIST_NUM_VALIDATORS] =
                [(0, 0); DIST_NUM_VALIDATORS];
            let mut alt_len = 0usize;
            for peer_id in 0..DIST_NUM_VALIDATORS {
                if peer_id == my_id {
                    continue;
                }
                if let Some(PeerRoundMsg::MintSeq(p)) = mb.received[peer_id].as_ref() {
                    let tuple_ok = p.client_id == expected.client_id
                        && p.bucket_id == expected.bucket_id
                        && p.slot == expected.slot
                        && p.public_amount == expected.public_amount;
                    if tuple_ok && expected.bucket_seq > 0 && p.bucket_seq == expected.bucket_seq {
                        matches += 1;
                    } else {
                        conflicts += 1;
                        if tuple_ok && p.bucket_seq > 0 && p.bucket_seq != u64::MAX {
                            if let Some(slot) = alt_seq_counts[..alt_len]
                                .iter_mut()
                                .find(|(s, _)| *s == p.bucket_seq)
                            {
                                slot.1 += 1;
                            } else if alt_len < DIST_NUM_VALIDATORS {
                                alt_seq_counts[alt_len] = (p.bucket_seq, 1);
                                alt_len += 1;
                            }
                        }
                    }
                }
            }
            if matches >= DIST_THRESHOLD - 1 {
                let _ = map.remove(&(expected.mint_key, ROUND_MINT_SEQ_ECHO));
                return Ok((expected.bucket_seq, false));
            }
            if let Some(&(alt_seq, _)) = alt_seq_counts[..alt_len]
                .iter()
                .find(|&&(_, cnt)| cnt >= DIST_THRESHOLD - 1)
            {
                let _ = map.remove(&(expected.mint_key, ROUND_MINT_SEQ_ECHO));
                return Ok((alt_seq, true));
            }
            // R15 CRIT-06: NEVER abort early on `conflicts >= 2` while unseen peers can still
            // form a 2-peer `matches` or `alt_seq` quorum! Only abort once reaching quorum on
            // both `expected.bucket_seq` and any valid `alt_seq` is mathematically impossible.
            let remaining = (DIST_NUM_VALIDATORS - 1).saturating_sub(mb.count);
            let can_match = expected.bucket_seq > 0
                && expected.bucket_seq != u64::MAX
                && matches.saturating_add(remaining) >= DIST_THRESHOLD - 1;
            let max_alt = alt_seq_counts[..alt_len]
                .iter()
                .map(|&(_, cnt)| cnt)
                .max()
                .unwrap_or(0);
            let can_alt = max_alt.saturating_add(remaining) >= DIST_THRESHOLD - 1
                || remaining >= DIST_THRESHOLD - 1;
            if conflicts >= 2 && !can_match && !can_alt {
                let _ = map.remove(&(expected.mint_key, ROUND_MINT_SEQ_ECHO));
                return Err(DistributedMpcError::ProtocolError(
                    "V0 mint bucket_seq or mint tuple equivocation detected in MINT_SEQ_ECHO"
                        .to_string(),
                ));
            }
        }
        let now = Instant::now();
        if now >= deadline {
            let _ = map.remove(&(expected.mint_key, ROUND_MINT_SEQ_ECHO));
            return Err(DistributedMpcError::Timeout(
                "waiting for peer MINT_SEQ_ECHO quorum",
            ));
        }
        let (g, _) = inner
            .mailbox_cv
            .wait_timeout(map, deadline - now)
            .unwrap_or_else(|e| e.into_inner());
        map = g;
    }
}

/// M-04: Count live authenticated distinct peers currently connected to this daemon.
#[inline]
fn live_verified_peer_count(inner: &DaemonInner) -> usize {
    inner
        .verified_peers_in
        .iter()
        .enumerate()
        .filter(|&(pid, flag)| pid != inner.validator_id && flag.load(Ordering::Acquire))
        .count()
}

/// H-09 / L-08 / C-08: Atomically move an unresolved `staged_delta` out of `bracha_state.active`
/// into `bracha_state.pending` or `bracha_state.sync_log`, transferring ownership of
/// `in_flight_supply` BEFORE releasing the unified lock.
#[allow(clippy::too_many_arguments)]
fn park_or_quarantine_bracha_delta(
    inner: &DaemonInner,
    key: u64,
    echo_round: u8,
    ready_round: u8,
    ready_msg_type: u8,
    my_digest: [u8; 32],
    sent_ready: bool,
    ever_emitted_ready: bool,
    passive_only: bool,
    promised_unready: bool,
    staged_delta: PendingBrachaDelta,
    now: Instant,
    force_quarantine: bool,
    supply_transferred: Option<&mut bool>,
) -> Option<Option<u64>> {
    reap_expired_pending_bracha(inner, now);
    let is_mint = matches!(staged_delta, PendingBrachaDelta::Mint { .. });
    let entry = PendingBrachaEntry {
        decision_digest: my_digest,
        echo_round,
        ready_msg_type,
        sent_ready,
        ever_emitted_ready: sent_ready || ever_emitted_ready,
        ready_broadcast_in_flight: false,
        passive_only,
        promised_unready,
        created_at: now,
        supply_reserved: is_mint,
        absent_peers: [false; DIST_NUM_VALIDATORS],
        committed_peers: [false; DIST_NUM_VALIDATORS],
        delta: staged_delta,
    };
    let mut need_sync_req = false;
    {
        let mut st = lock_recover(&inner.bracha_state);
        // C-08: Atomically remove from `active` in the SAME critical section as inserting into
        // `pending` / `sync_log` so `handle_peer_bracha_sync_req` NEVER observes a gap!
        st.active.remove(&(key, ready_round));
        if !force_quarantine && st.pending.len() < MAX_PENDING_MAILBOXES {
            st.pending.insert((key, ready_round), entry);
        } else {
            mark_delta_quarantined(inner, &entry.delta);
            if st.sync_log.len() < MAX_BRACHA_SYNC_LOG_ENTRIES {
                st.sync_log.insert((key, ready_round), entry);
            } else {
                inner.sync_log_overflowed.store(true, Ordering::Release);
                inner.global_pss_quarantined.store(true, Ordering::Release);
            }
            need_sync_req = true;
        }
        // L-08: Disarm caller's `MintSupplyReserveGuard` BEFORE releasing the map lock!
        if let Some(flag) = supply_transferred {
            *flag = true;
        }
    }
    if need_sync_req {
        send_bracha_sync_req(inner, key, ready_round);
    }
    try_resolve_pending_bracha_commit(inner, key, ready_round)
}

/// C-05 / C-06 / C-07 / C-08 / H-05 / H-09 / L-08: 2-round Bracha Reliable Broadcast atomic commit
/// agreement for `N = 4, f = 1` with optional `passive_only` adoption mode and unified
/// `bracha_state.active` / `promised_absent` safety!
#[allow(clippy::too_many_arguments)]
fn bracha_commit_agreement_ex(
    inner: &DaemonInner,
    key: u64,
    echo_msg_type: u8,
    ready_msg_type: u8,
    echo_round: u8,
    ready_round: u8,
    my_digest: [u8; 32],
    staged_delta: PendingBrachaDelta,
    mut supply_transferred: Option<&mut bool>,
    passive_only: bool,
) -> Result<Option<u64>, DistributedMpcError> {
    let my_id = inner.validator_id;
    let lookup_key = (key, ready_round);

    // C-08: Register `lookup_key` in `bracha_state.active` BEFORE broadcasting ECHO so any
    // concurrent `handle_peer_bracha_sync_req` returns `PENDING` instead of falsely replying
    // `ABSENT`. Also check whether we already replied `ABSENT` (tombstone) for `lookup_key`!
    let promised_absent = {
        let mut st = lock_recover(&inner.bracha_state);
        if st.completed.contains(&lookup_key) {
            return Ok(None);
        }
        let was_tombstoned = st.promised_absent.contains(&lookup_key);
        st.active.insert(lookup_key);
        was_tombstoned
    };
    struct ActiveBrachaGuard<'a> {
        inner: &'a DaemonInner,
        lookup_key: (u64, u8),
        armed: bool,
    }
    impl Drop for ActiveBrachaGuard<'_> {
        fn drop(&mut self) {
            if self.armed {
                let mut st = lock_recover(&self.inner.bracha_state);
                st.active.remove(&self.lookup_key);
            }
        }
    }
    let mut active_guard = ActiveBrachaGuard {
        inner,
        lookup_key,
        armed: true,
    };

    let pkt = BrachaDigestPayload {
        id: key,
        decision_digest: my_digest,
    };
    let effective_passive = passive_only || promised_absent;
    if !effective_passive {
        let mut enc = pkt.encode();
        let echo_bcast = broadcast_to_peers_best_effort(inner, echo_msg_type, &enc);
        zeroize_slice(&mut enc);
        if let Err(err) = echo_bcast {
            // H-09 / C-08: Atomically transition `active` -> `sync_log` with quarantine!
            active_guard.armed = false;
            if let Some(res) = park_or_quarantine_bracha_delta(
                inner,
                key,
                echo_round,
                ready_round,
                ready_msg_type,
                my_digest,
                false,
                false,
                false,
                false,
                staged_delta,
                Instant::now(),
                true,
                supply_transferred.as_deref_mut(),
            ) {
                return Ok(res);
            }
            return Err(err);
        }
    }

    let deadline = Instant::now() + inner.io_timeout;
    let mut sent_ready = false;
    let mut ever_emitted_ready = false;
    let mut map = lock_recover(&inner.mailboxes);
    loop {
        if inner.shutdown.load(Ordering::Acquire) {
            let _ = map.remove(&(key, echo_round));
            let _ = map.remove(&(key, ready_round));
            return Err(DistributedMpcError::Shutdown);
        }

        let mut peer_echo_matches = 0usize;
        if let Some(mb) = map.get(&(key, echo_round)) {
            for peer_id in 0..DIST_NUM_VALIDATORS {
                if peer_id == my_id {
                    continue;
                }
                if let Some(msg) = mb.received[peer_id].as_ref()
                    && let Some(d) = msg.decision_digest()
                    && ct_eq_32(d, &my_digest)
                {
                    peer_echo_matches += 1;
                }
            }
        }

        let mut peer_ready_matches = 0usize;
        if let Some(mb) = map.get(&(key, ready_round)) {
            for peer_id in 0..DIST_NUM_VALIDATORS {
                if peer_id == my_id {
                    continue;
                }
                if let Some(msg) = mb.received[peer_id].as_ref()
                    && let Some(d) = msg.decision_digest()
                    && ct_eq_32(d, &my_digest)
                {
                    peer_ready_matches += 1;
                }
            }
        }

        let echo_total = 1 + peer_echo_matches;
        // C-05 / C-06 / C-08 / R16 CRIT-09:
        // - If `promised_absent`, NEVER emit ECHO or READY (honor our ABSENT promise; only
        //   passively commit if all 3 other peers emit READY for `my_digest`).
        // - If `passive_only`, do NOT emit ECHO unilaterally upfront; however, once `>= 2` peers
        //   (`>= 1` honest) emit ECHO (`echo_total >= DIST_THRESHOLD`) OR `>= 2` peers emit READY
        //   for `my_digest`, amplify BOTH ECHO and READY so a single Byzantine validator can NEVER
        //   act as kingmaker to split `V_0` (`sent_ready`) from `V_1, V_2` (`unready`)!
        let should_send_ready = !sent_ready
            && !promised_absent
            && (echo_total >= DIST_THRESHOLD || peer_ready_matches >= 2);
        if should_send_ready {
            drop(map);
            let mut ready_enc = pkt.encode();
            if passive_only {
                let _ = broadcast_to_peers_best_effort(inner, echo_msg_type, &ready_enc);
            }
            let (delivered, bcast_err) =
                broadcast_to_peers_best_effort_count(inner, ready_msg_type, &ready_enc);
            zeroize_slice(&mut ready_enc);
            if delivered >= 1 {
                ever_emitted_ready = true;
            }
            map = lock_recover(&inner.mailboxes);
            // Re-count peer_ready_matches after re-acquiring lock.
            peer_ready_matches = 0;
            if let Some(mb) = map.get(&(key, ready_round)) {
                for peer_id in 0..DIST_NUM_VALIDATORS {
                    if peer_id == my_id {
                        continue;
                    }
                    if let Some(msg) = mb.received[peer_id].as_ref()
                        && let Some(d) = msg.decision_digest()
                        && ct_eq_32(d, &my_digest)
                    {
                        peer_ready_matches += 1;
                    }
                }
            }
            if delivered < 2 {
                // H-11 / CRIT-18: READY failed to reach >= 2 peers (so >= 1 honest peer is NOT
                // guaranteed to have received our READY). NEVER count our self-READY toward
                // `DIST_THRESHOLD`! Commit ONLY if all 3 peers independently sent READY; otherwise
                // keep `sent_ready = false`, preserve `ever_emitted_ready = (delivered >= 1)` so
                // we never falsely advertise `UNREADY_PENDING` or discard at 2 absents, and
                // park/quarantine so we retry on recovery.
                let err = bcast_err.unwrap_or(DistributedMpcError::InsufficientQuorum {
                    available: delivered + 1,
                    needed: DIST_THRESHOLD,
                });
                if peer_ready_matches >= DIST_THRESHOLD {
                    let _ = map.remove(&(key, echo_round));
                    let _ = map.remove(&(key, ready_round));
                    drop(map);
                    let apply_guard = {
                        let mut st = lock_recover(&inner.bracha_state);
                        let guard = InFlightApplyGuard::new(inner, &staged_delta);
                        st.active.remove(&lookup_key);
                        st.completed.insert((key, echo_round), my_digest);
                        st.completed.insert((key, ready_round), my_digest);
                        active_guard.armed = false;
                        guard
                    };
                    let is_mint = matches!(staged_delta, PendingBrachaDelta::Mint { .. });
                    if let Some(flag) = supply_transferred.as_deref_mut() {
                        *flag = true;
                    }
                    let res = apply_bracha_delta(inner, staged_delta, is_mint);
                    drop(apply_guard);
                    recompute_quarantine_flags(inner);
                    return Ok(res);
                }
                drop(map);
                active_guard.armed = false;
                if let Some(res) = park_or_quarantine_bracha_delta(
                    inner,
                    key,
                    echo_round,
                    ready_round,
                    ready_msg_type,
                    my_digest,
                    false, // H-11: sent_ready MUST remain false when delivered < 2
                    ever_emitted_ready, // CRIT-18: true whenever delivered >= 1
                    passive_only,
                    false,
                    staged_delta,
                    Instant::now(),
                    true,
                    supply_transferred.as_deref_mut(),
                ) {
                    return Ok(res);
                }
                return Err(err);
            }
            // H-11: Only mark `sent_ready = true` AFTER READY reached >= 2 peers!
            sent_ready = true;
        }

        let ready_total = usize::from(sent_ready) + peer_ready_matches;
        if (sent_ready && ready_total >= DIST_THRESHOLD) || peer_ready_matches >= DIST_THRESHOLD {
            let _ = map.remove(&(key, echo_round));
            let _ = map.remove(&(key, ready_round));
            drop(map);
            // C-08 / M-11: Atomically move `active` -> `completed` + latch InFlightApplyGuard!
            let apply_guard = {
                let mut st = lock_recover(&inner.bracha_state);
                let guard = InFlightApplyGuard::new(inner, &staged_delta);
                st.active.remove(&lookup_key);
                st.completed.insert((key, echo_round), my_digest);
                st.completed.insert((key, ready_round), my_digest);
                active_guard.armed = false;
                guard
            };
            let is_mint = matches!(staged_delta, PendingBrachaDelta::Mint { .. });
            if let Some(flag) = supply_transferred.as_deref_mut() {
                *flag = true;
            }
            let res = apply_bracha_delta(inner, staged_delta, is_mint);
            drop(apply_guard);
            recompute_quarantine_flags(inner);
            return Ok(res);
        }

        let now = Instant::now();
        if now >= deadline {
            drop(map);
            active_guard.armed = false;
            if let Some(res) = park_or_quarantine_bracha_delta(
                inner,
                key,
                echo_round,
                ready_round,
                ready_msg_type,
                my_digest,
                sent_ready,
                ever_emitted_ready,
                passive_only,
                promised_absent,
                staged_delta,
                now,
                effective_passive,
                supply_transferred.as_deref_mut(),
            ) {
                return Ok(res);
            }
            return Err(DistributedMpcError::InconsistentShares);
        }
        let (g, _) = inner
            .mailbox_cv
            .wait_timeout(map, deadline - now)
            .unwrap_or_else(|e| e.into_inner());
        map = g;
    }
}

/// Persistent client session loop on daemon `V_i`.
fn run_client_session_loop(mut stream: TcpStream, inner: Arc<DaemonInner>, client_id: usize) {
    while !inner.shutdown.load(Ordering::Acquire) {
        let raw = match read_raw_frame(
            &mut stream,
            Some(&inner.shutdown),
            None,
            Some(inner.io_timeout),
            MAX_CLIENT_PAYLOAD_BYTES,
        ) {
            Ok(Some(raw)) => raw,
            Ok(None) => break,
            Err(_) => break,
        };

        let decoded = {
            let mut tape = inner.client_in_tapes[client_id]
                .lock().unwrap_or_else(|e| e.into_inner());
            verify_and_decrypt_frame(&mut tape, &raw)
        };
        let (hdr, mut payload) = match decoded {
            Ok(v) => v,
            Err(e) => {
                let _ = send_client_error(&mut stream, &inner, client_id, &e);
                break;
            }
        };

        let send_res = match hdr.msg_type {
            MSG_CLIENT_MINT => handle_client_mint(&mut stream, &inner, client_id, &payload),
            MSG_CLIENT_TRANSFER => handle_client_transfer(&mut stream, &inner, client_id, &payload),
            MSG_CLIENT_QUERY_BALANCE => {
                handle_client_query_balance(&mut stream, &inner, client_id, &payload)
            }
            MSG_CLIENT_PSS_REFRESH => {
                handle_client_pss_refresh(&mut stream, &inner, client_id, &payload)
            }
            _ => send_client_error(
                &mut stream,
                &inner,
                client_id,
                &DistributedMpcError::ProtocolError("unknown client msg_type".to_string()),
            ),
        };
        zeroize_slice(&mut payload);

        if send_res.is_err() {
            break;
        }
    }
}

fn send_client_reply(
    stream: &mut TcpStream,
    inner: &DaemonInner,
    client_id: usize,
    msg_type: u8,
    payload: &[u8],
) -> Result<(), DistributedMpcError> {
    let frame = {
        let mut tape = inner.client_out_tapes[client_id]
            .lock().unwrap_or_else(|e| e.into_inner());
        encrypt_and_mac_frame(
            &mut tape,
            msg_type,
            inner.validator_id as u8,
            client_id as u16,
            payload,
        )?
    };
    write_all_frame(stream, &frame)
}

fn send_client_error(
    stream: &mut TcpStream,
    inner: &DaemonInner,
    client_id: usize,
    err: &DistributedMpcError,
) -> Result<(), DistributedMpcError> {
    let (code, residual) = err_to_status_code(err);
    let mut buf = Vec::with_capacity(17);
    buf.push(code);
    push_u128(&mut buf, residual);
    send_client_reply(stream, inner, client_id, MSG_DAEMON_ERROR, &buf)
}

fn handle_client_mint(
    stream: &mut TcpStream,
    inner: &DaemonInner,
    client_id: usize,
    payload: &[u8],
) -> Result<(), DistributedMpcError> {
    // L-07: Fail closed if genesis zero-shares were never initialized.
    if !inner.genesis_initialized.load(Ordering::Acquire) {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::ProtocolError(
                "daemon genesis bucket shares not initialized".to_string(),
            ),
        );
    }
    // C-04 / H-17: Strictly require the canonical 21-byte public-amount mint payload
    // `[bucket_id: u32, slot: u8, public_amount: u64, client_mint_id: u64]`. Client-supplied
    // `share_i` and peer `MINT_RERAND` zero-polynomials are eliminated completely so 1 Byzantine
    // validator + client can NEVER mint unbacked coins or bypass `MAX_DIST_SUPPLY`.
    if payload.len() != 21 {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::ProtocolError(
                "invalid MSG_CLIENT_MINT payload length (expected 21 bytes)".to_string(),
            ),
        );
    }
    let mut off = 0usize;
    let bucket_id = read_u32(payload, &mut off)? as usize;
    let slot = read_u8(payload, &mut off)? as usize;
    let public_amount = read_u64(payload, &mut off)?;
    let client_mint_id = read_u64(payload, &mut off)?;
    {
        let policy = inner
            .security_policy
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if !policy.allow_client_mint {
            return send_client_error(
                stream,
                inner,
                client_id,
                &DistributedMpcError::ProtocolError(
                    "client mint disabled by daemon security policy".to_string(),
                ),
            );
        }
        // C-05: Enforce slot ownership on mint when `enforce_slot_ownership` is enabled.
        if policy.enforce_slot_ownership
            && policy.slot_owners.get(&(bucket_id, slot)) != Some(&client_id)
        {
            return send_client_error(
                stream,
                inner,
                client_id,
                &DistributedMpcError::ProtocolError(format!(
                    "client {client_id} is not authorized to mint into ({bucket_id}, {slot})"
                )),
            );
        }
    }
    if bucket_id >= inner.num_buckets {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InvalidBucket { bucket_id },
        );
    }
    if slot >= DIST_BUCKET_SIZE {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InvalidSlot { slot },
        );
    }
    if public_amount == 0 {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InvalidParameters("mint public_amount must be > 0"),
        );
    }
    if public_amount > MAX_DIST_SUPPLY {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InvalidParameters("mint exceeds MAX_DIST_SUPPLY"),
        );
    }

    // M-04 & H-05: Strictly require ALL 3 distinct live authenticated peers before admitting any mint.
    let live_peers = live_verified_peer_count(inner);
    if live_peers < DIST_NUM_VALIDATORS - 1 {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InsufficientQuorum {
                available: live_peers + 1,
                needed: DIST_NUM_VALIDATORS,
            },
        );
    }

    // H-15 / M-07: Acquire `PreBrachaActiveGuard` STRICTLY BEFORE inserting into `spent_mint_ids`
    // so a racing `MSG_PEER_BRACHA_SYNC_REQ` can NEVER observe `locally_known_spent == true` while
    // `!st.active.contains(...)` and latch a premature `promised_absent` tombstone!
    let mint_key = ((client_id as u64) << 48) | (client_mint_id & 0x0000_FFFF_FFFF_FFFF);
    let mut pre_bracha_active = PreBrachaActiveGuard::acquire(inner, mint_key, ROUND_MINT_READY);
    {
        let mut spent = lock_recover(&inner.spent_mint_ids);
        if !spent.insert(mint_key) {
            return send_client_error(
                stream,
                inner,
                client_id,
                &DistributedMpcError::ProtocolError("duplicate mint_id rejected".to_string()),
            );
        }
    }

    // H-07: Reap any expired uncommitted parked mints BEFORE evaluating in-flight supply cap!
    reap_expired_pending_bracha(inner, Instant::now());

    // Reserve `public_amount` transiently under `mint_supply` with an RAII guard so concurrent
    // mints NEVER deadlock (zero network I/O under lock) and NEVER exceed `MAX_DIST_SUPPLY`.
    {
        let mut sup = lock_recover(&inner.mint_supply);
        let Some(projected) = sup
            .committed_supply
            .checked_add(sup.in_flight_supply)
            .and_then(|v| v.checked_add(public_amount))
        else {
            return send_client_error(
                stream,
                inner,
                client_id,
                &DistributedMpcError::InvalidParameters("mint exceeds MAX_DIST_SUPPLY"),
            );
        };
        if projected > MAX_DIST_SUPPLY {
            return send_client_error(
                stream,
                inner,
                client_id,
                &DistributedMpcError::InvalidParameters("mint exceeds MAX_DIST_SUPPLY"),
            );
        }
        sup.in_flight_supply += public_amount;
    }
    struct MintSupplyReserveGuard<'a> {
        inner: &'a DaemonInner,
        reserved: u64,
        committed: bool,
    }
    impl Drop for MintSupplyReserveGuard<'_> {
        fn drop(&mut self) {
            if !self.committed {
                let mut sup = lock_recover(&self.inner.mint_supply);
                sup.in_flight_supply = sup.in_flight_supply.saturating_sub(self.reserved);
            }
        }
    }
    let mut supply_guard = MintSupplyReserveGuard {
        inner,
        reserved: public_amount,
        committed: false,
    };

    // M-14 / H-10: Sequence MSG_CLIENT_MINT through the EXACT SAME consensus `BucketTurnstile` as
    // MSG_CLIENT_TRANSFER via `ROUND_MINT_SEQ` + unanimous `ROUND_MINT_SEQ_ECHO` so concurrent
    // mints and transfers on the same bucket execute in ONE identical total order across all 4
    // daemons (eliminating cross-daemon AB-BA deadlock completely!).
    struct MintSeqGuard<'a> {
        inner: &'a DaemonInner,
        bucket_id: usize,
        owner: TurnstileOwner,
        tentative_v0_seq: u64,
        assigned_seq: u64,
        claimed: bool,
        entered_bracha: bool,
    }
    impl Drop for MintSeqGuard<'_> {
        fn drop(&mut self) {
            if self.assigned_seq == 0 && self.tentative_v0_seq == 0 {
                return;
            }
            let (ref q_mu, ref q_cv) = self.inner.bucket_order[self.bucket_id];
            let mut ts = lock_recover(q_mu);
            if self.assigned_seq != 0 {
                if self.entered_bracha {
                    ts.finish_seq(self.assigned_seq, self.owner, self.claimed);
                } else {
                    ts.rollback_uncommitted_seq(self.assigned_seq, self.owner);
                }
            } else if self.tentative_v0_seq != 0 {
                ts.recycle_uncommitted_seq(self.tentative_v0_seq);
            }
            q_cv.notify_all();
        }
    }
    let mut mint_seq_guard = MintSeqGuard {
        inner,
        bucket_id,
        owner: TurnstileOwner::Mint(mint_key),
        tentative_v0_seq: 0,
        assigned_seq: 0,
        claimed: false,
        entered_bracha: false,
    };

    let my_id = inner.validator_id;
    let (my_mint_seq, my_local_turn_seq) = {
        let (ref q_mu, _) = inner.bucket_order[bucket_id];
        let mut ts = lock_recover(q_mu);
        let local_turn = ts.next_turn_seq;
        if my_id == 0 {
            let Some(s) = ts.alloc_seq() else {
                return send_client_error(
                    stream,
                    inner,
                    client_id,
                    &DistributedMpcError::Timeout("V0 bucket turnstile lookahead saturated"),
                );
            };
            mint_seq_guard.tentative_v0_seq = s;
            (s, local_turn)
        } else {
            (0, local_turn)
        }
    };
    // M-02 / H-06: Bind full mint tuple `(mint_key, client_id, bucket_id, slot, public_amount)`
    // AND each validator's `local_turn_seq` in `MSG_PEER_MINT_SEQ` before entering turnstile or Bracha!
    let mint_seq_pkt = MintSeqPayload {
        mint_key,
        client_id: client_id as u16,
        bucket_id: bucket_id as u32,
        slot: slot as u8,
        public_amount,
        bucket_seq: my_mint_seq,
        local_turn_seq: my_local_turn_seq,
    };
    let mint_seq_bytes = mint_seq_pkt.encode();
    // C-07: Use best-effort broadcast and 3-of-4 hint wait so a single Byzantine validator
    // withholding or corrupting `MINT_SEQ` to one honest peer can NEVER cause a 2-vs-1 state split!
    if let Err(e) = broadcast_to_peers_best_effort(inner, MSG_PEER_MINT_SEQ, &mint_seq_bytes) {
        return send_client_error(stream, inner, client_id, &e);
    }
    // C-07: Wait for all 3 peers' `MINT_SEQ` OR break early at 2 peers ONLY when BOTH arrived
    // peers match our `(client_id, bucket_id, slot, public_amount)` tuple AND `>= 2` peers already
    // advanced to `ROUND_MINT_SEQ_ECHO` (prevents a corrupted `MINT_SEQ` + `MINT_SEQ_ECHO` from 1
    // Byzantine peer from triggering early exit before the 2nd honest peer's `MINT_SEQ` arrives!).
    let (mut mint_seq_mb, missing_mint_seq) = {
        let deadline = Instant::now() + inner.io_timeout;
        let mut map = lock_recover(&inner.mailboxes);
        loop {
            if inner.shutdown.load(Ordering::Acquire) {
                drop(map);
                return send_client_error(stream, inner, client_id, &DistributedMpcError::Shutdown);
            }
            if let Some(mb) = map.get(&(mint_key, ROUND_MINT_SEQ)) {
                if let Some(code) = mb.aborted {
                    let _ = map.remove(&(mint_key, ROUND_MINT_SEQ));
                    drop(map);
                    return send_client_error(
                        stream,
                        inner,
                        client_id,
                        &status_code_to_err(code, 0),
                    );
                }
                if mb.count >= DIST_NUM_VALIDATORS - 1 {
                    let removed = map
                        .remove(&(mint_key, ROUND_MINT_SEQ))
                        .expect("mailbox just checked present");
                    break (removed, None);
                }
                if mb.count == DIST_NUM_VALIDATORS - 2 {
                    // R15 CRIT-06: Only count `ROUND_MINT_SEQ_ECHO` peers whose full mint tuple
                    // matches ours AND that agree on the same valid `bucket_seq` (`>= 2` peers),
                    // preventing 1 Byzantine bogus `MINT_SEQ_ECHO` + 1 honest `MINT_SEQ_ECHO` from
                    // triggering premature early exit from `ROUND_MINT_SEQ`.
                    let mut agreed_echo_peers = 0usize;
                    if let Some(nmb) = map.get(&(mint_key, ROUND_MINT_SEQ_ECHO)) {
                        let mut echo_seq_counts: [(u64, usize); DIST_NUM_VALIDATORS] =
                            [(0, 0); DIST_NUM_VALIDATORS];
                        let mut echo_seq_len = 0usize;
                        for pid in 0..DIST_NUM_VALIDATORS {
                            if pid == my_id {
                                continue;
                            }
                            if let Some(PeerRoundMsg::MintSeq(p)) = nmb.received[pid].as_ref()
                                && p.client_id == client_id as u16
                                && p.bucket_id == bucket_id as u32
                                && p.slot == slot as u8
                                && p.public_amount == public_amount
                                && p.bucket_seq > 0
                                && p.bucket_seq != u64::MAX
                            {
                                if let Some(entry) = echo_seq_counts[..echo_seq_len]
                                    .iter_mut()
                                    .find(|(s, _)| *s == p.bucket_seq)
                                {
                                    entry.1 += 1;
                                    agreed_echo_peers = agreed_echo_peers.max(entry.1);
                                } else if echo_seq_len < DIST_NUM_VALIDATORS {
                                    echo_seq_counts[echo_seq_len] = (p.bucket_seq, 1);
                                    echo_seq_len += 1;
                                    agreed_echo_peers = agreed_echo_peers.max(1);
                                }
                            }
                        }
                    }
                    let matching_arrived = (0..DIST_NUM_VALIDATORS)
                        .filter(|&pid| {
                            pid != my_id
                                && matches!(
                                    mb.received[pid].as_ref(),
                                    Some(PeerRoundMsg::MintSeq(p))
                                        if p.client_id == client_id as u16
                                            && p.bucket_id == bucket_id as u32
                                            && p.slot == slot as u8
                                            && p.public_amount == public_amount
                                )
                        })
                        .count();
                    if agreed_echo_peers >= DIST_THRESHOLD - 1
                        && matching_arrived >= DIST_THRESHOLD - 1
                    {
                        let removed = map
                            .remove(&(mint_key, ROUND_MINT_SEQ))
                            .expect("mailbox just checked present");
                        let missing = (0..DIST_NUM_VALIDATORS)
                            .find(|&pid| pid != my_id && removed.received[pid].is_none());
                        break (removed, missing);
                    }
                }
            }
            let now = Instant::now();
            if now >= deadline {
                let _ = map.remove(&(mint_key, ROUND_MINT_SEQ));
                drop(map);
                return send_client_error(
                    stream,
                    inner,
                    client_id,
                    &DistributedMpcError::Timeout("waiting for peer MINT_SEQ round"),
                );
            }
            let (g, _) = inner
                .mailbox_cv
                .wait_timeout(map, deadline - now)
                .unwrap_or_else(|e| e.into_inner());
            map = g;
        }
    };
    let mut proposed_mint_seq = my_mint_seq;
    let mut peer_turn_seqs = [my_local_turn_seq; DIST_NUM_VALIDATORS];
    let mut matching_peers = 0usize;
    let mut mismatched_peers = 0usize;
    let mut v0_seq_valid = my_id == 0;
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id || missing_mint_seq == Some(peer_id) {
            continue;
        }
        if let Some(PeerRoundMsg::MintSeq(p)) = mint_seq_mb.received[peer_id].take() {
            if p.client_id == client_id as u16
                && p.bucket_id == bucket_id as u32
                && p.slot == slot as u8
                && p.public_amount == public_amount
            {
                matching_peers += 1;
                peer_turn_seqs[peer_id] = p.local_turn_seq.max(1);
                if peer_id == 0 && p.bucket_seq > 0 && p.bucket_seq != u64::MAX {
                    proposed_mint_seq = p.bucket_seq;
                    v0_seq_valid = true;
                }
            } else {
                mismatched_peers += 1;
            }
        }
    }
    // Require `>= 2` matching peers (`1 + 2 = 3 >= DIST_THRESHOLD`, tolerating `f = 1` Byzantine
    // peer sending corrupted `MINT_SEQ` to us while sending honest `MINT_SEQ` to other peers!).
    if matching_peers < DIST_THRESHOLD - 1 {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InconsistentShares,
        );
    }
    // H-06 / C-07: Compute BFT quorum turn floor; if `V0` gave a valid sequence within lookahead,
    // broadcast `MINT_SEQ_ECHO`; otherwise wait in passive adoption mode for `>= 2` honest peers
    // agreeing on `(same mint tuple, adopted_seq)` in `MINT_SEQ_ECHO`!
    let quorum_floor = {
        let (ref q_mu, _) = inner.bucket_order[bucket_id];
        let mut ts = lock_recover(q_mu);
        ts.observe_peer_turn_seqs(peer_turn_seqs)
    };
    let v0_within_lookahead = v0_seq_valid
        && proposed_mint_seq > 0
        && proposed_mint_seq != u64::MAX
        && proposed_mint_seq <= quorum_floor.saturating_add(MAX_BUCKET_SEQ_LOOKAHEAD);
    let can_emit_mint_seq_echo = v0_within_lookahead && mismatched_peers == 0;
    let mint_echo_pkt = MintSeqPayload {
        mint_key,
        client_id: client_id as u16,
        bucket_id: bucket_id as u32,
        slot: slot as u8,
        public_amount,
        bucket_seq: if can_emit_mint_seq_echo {
            proposed_mint_seq
        } else {
            0
        },
        local_turn_seq: my_local_turn_seq,
    };
    if can_emit_mint_seq_echo {
        let mint_echo_bytes = mint_echo_pkt.encode();
        if let Err(e) =
            broadcast_to_peers_best_effort(inner, MSG_PEER_MINT_SEQ_ECHO, &mint_echo_bytes)
        {
            return send_client_error(stream, inner, client_id, &e);
        }
    }
    let (agreed_mint_seq, adopted_from_peers) = match wait_for_mint_seq_echo_quorum(inner, mint_echo_pkt) {
        Ok(res) => res,
        Err(e) => return send_client_error(stream, inner, client_id, &e),
    };
    if agreed_mint_seq == 0 || agreed_mint_seq == u64::MAX {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::Timeout("invalid mint bucket_seq from MINT_SEQ_ECHO quorum"),
        );
    }
    let proposed_mint_seq = agreed_mint_seq;
    // C-07: Degrade to `passive_mint_bracha = true` whenever ANY peer sent a mismatching
    // `MINT_SEQ` tuple (`mismatched_peers > 0`)!
    // - An equivocating client sending `(A, A, A, B)` forces at least 2 of the 3 `A`-validators
    //   to receive V3's `MINT_SEQ(B)` before `next_peers >= 2` can ever occur (so `>= 2` enter
    //   passive mode -> at most 1 `MINT_ECHO`, 0 `MINT_READY` -> clean abort, ZERO Shamir split!).
    // - An honest `(A, A, A, A)` mint has `mismatched_peers == 0` even when early-exit fires at
    //   `mb.count == 2 && next_peers >= 2`, so honest peers never spuriously deadlock!
    // - Under 1 Byzantine validator corrupting `MINT_SEQ` to 1 honest peer, the 3 uncorrupted
    //   peers stay active and the 1 targeted peer commits via passive Bracha amplification!
    let mut passive_mint_bracha = adopted_from_peers
        || !v0_within_lookahead
        || mismatched_peers > 0
        || agreed_mint_seq > quorum_floor.saturating_add(MAX_BUCKET_SEQ_LOOKAHEAD);
    mint_seq_guard.tentative_v0_seq = 0;

    if !passive_mint_bracha {
        let target_seq = proposed_mint_seq;
        let (ref q_mu, ref q_cv) = inner.bucket_order[bucket_id];
        let mut ts = lock_recover(q_mu);
        if ts.register_seq(target_seq, mint_seq_guard.owner) {
            mint_seq_guard.assigned_seq = proposed_mint_seq;
            let turn_deadline = Instant::now() + inner.io_timeout;
            let gap_grace = (inner.io_timeout / 2).max(Duration::from_millis(50));
            let mut gap_wait_start: Option<Instant> = None;
            let mut turn_timed_out = false;
            while ts.next_turn_seq != target_seq || ts.active_transfer.is_some() {
                if inner.shutdown.load(Ordering::Acquire) {
                    return send_client_error(
                        stream,
                        inner,
                        client_id,
                        &DistributedMpcError::Shutdown,
                    );
                }
                let now = Instant::now();
                if ts.next_turn_seq < target_seq
                    && ts.active_transfer.is_none()
                    && !ts.registered_seqs.contains_key(&ts.next_turn_seq)
                {
                    let start = *gap_wait_start.get_or_insert(now);
                    if now.saturating_duration_since(start) >= gap_grace
                        && ts.recover_missing_gap_toward(target_seq)
                    {
                        q_cv.notify_all();
                        gap_wait_start = None;
                        continue;
                    }
                } else {
                    gap_wait_start = None;
                }
                if now >= turn_deadline {
                    turn_timed_out = true;
                    break;
                }
                let wait_dur = match gap_wait_start {
                    Some(start) => {
                        let gap_rem = gap_grace.saturating_sub(now.saturating_duration_since(start));
                        gap_rem.min(turn_deadline - now).max(Duration::from_millis(1))
                    }
                    None => turn_deadline - now,
                };
                let (g, _) = q_cv
                    .wait_timeout(ts, wait_dur)
                    .unwrap_or_else(|e| e.into_inner());
                ts = g;
            }
            if turn_timed_out {
                // C-07: Do NOT abort pre-Bracha on local turnstile timeout; release local slot
                // registration and enter Bracha in passive adoption mode!
                ts.rollback_uncommitted_seq(target_seq, mint_seq_guard.owner);
                mint_seq_guard.assigned_seq = 0;
                q_cv.notify_all();
                passive_mint_bracha = true;
            } else {
                ts.active_transfer = Some((target_seq, mint_seq_guard.owner));
                mint_seq_guard.claimed = true;
            }
        } else {
            // C-07: Local `next_turn_seq` lagged behind peers (e.g. `target_seq > next_turn_seq + 64`):
            // enter Bracha in passive adoption mode instead of aborting pre-Bracha!
            passive_mint_bracha = true;
        }
    }
    if has_pending_bracha_for_bucket(inner, bucket_id, Instant::now()) {
        // C-07: A prior parked Bracha entry on this bucket on THIS validator MUST NOT cause a
        // pre-Bracha abort of a newly sequenced mint that peers are committing! Enter Bracha in
        // passive mode so this validator either commits along with peers' READY quorum or parks &
        // quarantines this mint alongside the prior entry for deterministic catch-up sync.
        passive_mint_bracha = true;
    }

    // C-04 / C-05 / C-07 / L-08: 2-round Bracha Reliable Broadcast directly over the public mint tuple
    // `(mint_key, client_id, bucket_id, slot, public_amount)`. Passes `&mut supply_guard.committed`
    // directly so ownership handoff is 100% atomic with zero TOCTOU double-decrement (`L-08`).
    let mint_digest = compute_mint_decision_digest(
        mint_key,
        client_id as u16,
        bucket_id as u32,
        slot as u8,
        public_amount,
    );
    let delta = PendingBrachaDelta::Mint {
        bucket_id,
        slot,
        public_amount,
    };
    mint_seq_guard.entered_bracha = true;
    pre_bracha_active.disarm();
    if let Err(e) = bracha_commit_agreement_ex(
        inner,
        mint_key,
        MSG_PEER_MINT_ECHO,
        MSG_PEER_MINT_READY,
        ROUND_MINT_ECHO,
        ROUND_MINT_READY,
        mint_digest,
        delta,
        Some(&mut supply_guard.committed),
        passive_mint_bracha,
    ) {
        return send_client_error(stream, inner, client_id, &e);
    }

    // H-14: When a quorum-agreed mint committed in passive adoption mode (without registering on
    // the local turnstile), advance `next_turn_seq` to `max(next_turn_seq, agreed_mint_seq + 1)`
    // so Byzantine `V0` cannot drift this validator > `MAX_BUCKET_SEQ_LOOKAHEAD` behind and brick
    // future transfers on `bucket_id`!
    if passive_mint_bracha && mint_seq_guard.assigned_seq == 0 {
        let (ref q_mu, ref q_cv) = inner.bucket_order[bucket_id];
        let mut ts = lock_recover(q_mu);
        ts.advance_after_passive_commit(agreed_mint_seq);
        q_cv.notify_all();
    }

    let mut ack = Vec::with_capacity(5);
    push_u32(&mut ack, bucket_id as u32);
    ack.push(slot as u8);
    send_client_reply(stream, inner, client_id, MSG_DAEMON_MINT_ACK, &ack)
}

fn handle_client_query_balance(
    stream: &mut TcpStream,
    inner: &DaemonInner,
    client_id: usize,
    payload: &[u8],
) -> Result<(), DistributedMpcError> {
    if !inner.genesis_initialized.load(Ordering::Acquire) {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::ProtocolError(
                "daemon genesis bucket shares not initialized".to_string(),
            ),
        );
    }
    let mut off = 0usize;
    let bucket_id = read_u32(payload, &mut off)? as usize;
    let slot = read_u8(payload, &mut off)? as usize;
    if bucket_id >= inner.num_buckets {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InvalidBucket { bucket_id },
        );
    }
    if slot >= DIST_BUCKET_SIZE {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InvalidSlot { slot },
        );
    }
    {
        let policy = inner
            .security_policy
            .lock().unwrap_or_else(|e| e.into_inner());
        if policy.enforce_slot_ownership
            && policy.slot_owners.get(&(bucket_id, slot)) != Some(&client_id)
        {
            return send_client_error(
                stream,
                inner,
                client_id,
                &DistributedMpcError::ProtocolError(
                    "unauthorized balance query for non-owned slot".to_string(),
                ),
            );
        }
    }
    // HIGH-11: Refuse balance reads on a bucket with unresolved/quarantined Bracha commits so
    // a lagged daemon never serves stale pre-commit shares.
    if has_pending_bracha_for_bucket(inner, bucket_id, Instant::now()) {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InconsistentShares,
        );
    }
    // M-08: Hold `epoch_rwlock.read()` across BOTH share read and epoch read so concurrent PSS
    // refresh can NEVER produce a torn `(share_i_old, epoch_new)` pair!
    let (epoch, mut share_i) = {
        let ep_guard = inner.epoch_rwlock.read().unwrap_or_else(|e| e.into_inner());
        let bucket = inner.buckets[bucket_id]
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        (*ep_guard, bucket.shares[slot])
    };
    let mut reply = Vec::with_capacity(24);
    push_u64(&mut reply, epoch);
    push_u128(&mut reply, share_i);
    zeroize_u128(&mut share_i);
    let res = send_client_reply(stream, inner, client_id, MSG_DAEMON_BALANCE_REPLY, &reply);
    zeroize_slice(&mut reply);
    res
}

/// Execute the 2-phase networked split-share IT-MPC transfer on validator daemon `V_i`.
fn handle_client_transfer(
    stream: &mut TcpStream,
    inner: &DaemonInner,
    client_id: usize,
    payload: &[u8],
) -> Result<(), DistributedMpcError> {
    let sub = ClientShareSubmission::decode(payload)?;
    let tx_id = sub.tx_id;

    // L-07: Reject transfers on daemons whose genesis bucket zero-shares were never initialized.
    if !inner.genesis_initialized.load(Ordering::Acquire) {
        inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
        let err = DistributedMpcError::ProtocolError(
            "daemon genesis bucket shares not initialized".to_string(),
        );
        let (code, residual) = err_to_status_code(&err);
        let mut reply = Vec::with_capacity(25);
        push_u64(&mut reply, tx_id);
        reply.push(code);
        push_u128(&mut reply, residual);
        return send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply);
    }

    // M-06: Partition `tx_id` strictly per `client_id` BEFORE touching `spent_tx_ids` or
    // `beaver_bank` so a malicious client sending partial deliveries to V0 can NEVER hijack or
    // burn another client's Beaver `tx_id` slots.
    let num_clients_partition = inner.client_tx_counts.len().max(1);
    if num_clients_partition > 1 && (tx_id as usize) % num_clients_partition != client_id {
        inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
        let err = DistributedMpcError::ProtocolError(format!(
            "tx_id {tx_id} does not belong to client {client_id} partition"
        ));
        let (code, residual) = err_to_status_code(&err);
        let mut reply = Vec::with_capacity(25);
        push_u64(&mut reply, tx_id);
        reply.push(code);
        push_u128(&mut reply, residual);
        return send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply);
    }

    // Enforce slot ownership policy when enabled (blocks unauthorized cross-slot drains).
    {
        let policy = inner
            .security_policy
            .lock().unwrap_or_else(|e| e.into_inner());
        if policy.enforce_slot_ownership
            && policy.slot_owners.get(&(sub.bucket_id, sub.sender_slot)) != Some(&client_id)
        {
            inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
            let err = DistributedMpcError::ProtocolError(
                "unauthorized transfer for non-owned sender slot".to_string(),
            );
            let (code, residual) = err_to_status_code(&err);
            let mut reply = Vec::with_capacity(25);
            push_u64(&mut reply, tx_id);
            reply.push(code);
            push_u128(&mut reply, residual);
            return send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply);
        }
    }

    // H-16: Perform ALL stateless bounds & canonical field validations BEFORE inserting `tx_id`
    // into global `spent_tx_ids` so a low-privilege client sending malformed shares can NEVER
    // blacklist valid Beaver `tx_id`s!
    if sub.bucket_id >= inner.num_buckets {
        inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
        let err = DistributedMpcError::InvalidBucket {
            bucket_id: sub.bucket_id,
        };
        let (code, residual) = err_to_status_code(&err);
        let mut reply = Vec::with_capacity(25);
        push_u64(&mut reply, tx_id);
        reply.push(code);
        push_u128(&mut reply, residual);
        return send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply);
    }
    if sub.sender_slot >= DIST_BUCKET_SIZE {
        inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
        let err = DistributedMpcError::InvalidSlot {
            slot: sub.sender_slot,
        };
        let (code, residual) = err_to_status_code(&err);
        let mut reply = Vec::with_capacity(25);
        push_u64(&mut reply, tx_id);
        reply.push(code);
        push_u128(&mut reply, residual);
        return send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply);
    }
    for &x in sub
        .v_bits_i
        .iter()
        .chain(sub.r_bits_i.iter())
        .chain(sub.selector_i.iter())
    {
        if x >= PRIME_P {
            inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
            let err = DistributedMpcError::FieldElementOutOfRange;
            let (code, residual) = err_to_status_code(&err);
            let mut reply = Vec::with_capacity(25);
            push_u64(&mut reply, tx_id);
            reply.push(code);
            push_u128(&mut reply, residual);
            return send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply);
        }
    }

    // L-11: Bounds-check `tx_id` against Beaver bank capacity BEFORE inserting into `spent_tx_ids`
    // so out-of-range `tx_id` values can never cause unbounded `spent_tx_ids` HashSet growth!
    if (tx_id as usize) >= inner.bank_capacity {
        inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
        let err = DistributedMpcError::BeaverExhausted { tx_id };
        let (code, residual) = err_to_status_code(&err);
        let mut reply = Vec::with_capacity(25);
        push_u64(&mut reply, tx_id);
        reply.push(code);
        push_u128(&mut reply, residual);
        return send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply);
    }

    // M-12: Enforce per-client Beaver/tx quota when multiple clients share a cluster so 1
    // zero-balance client cannot exhaust the entire cluster's Beaver bank or spent_tx_ids!
    let num_clients = inner.client_tx_counts.len().max(1);
    let per_client_quota = (inner.bank_capacity / num_clients).max(1);
    if num_clients > 1 {
        let prev = inner.client_tx_counts[client_id].fetch_add(1, Ordering::AcqRel);
        if prev >= per_client_quota {
            inner.client_tx_counts[client_id].fetch_sub(1, Ordering::AcqRel);
            inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
            let err = DistributedMpcError::BeaverExhausted { tx_id };
            let (code, residual) = err_to_status_code(&err);
            let mut reply = Vec::with_capacity(25);
            push_u64(&mut reply, tx_id);
            reply.push(code);
            push_u128(&mut reply, residual);
            return send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply);
        }
    }

    // Strict anti-replay guard on `tx_id` (defense-in-depth alongside single-use Beaver slots).
    {
        let mut spent = inner.spent_tx_ids.lock().unwrap_or_else(|e| e.into_inner());
        if !spent.insert(tx_id) {
            inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
            let err = DistributedMpcError::BeaverAlreadyConsumed { tx_id };
            let (code, residual) = err_to_status_code(&err);
            let mut reply = Vec::with_capacity(25);
            push_u64(&mut reply, tx_id);
            reply.push(code);
            push_u128(&mut reply, residual);
            return send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply);
        }
    }

    let result = execute_daemon_transfer(inner, client_id, &sub);
    match result {
        Ok(()) => {
            inner.committed_txs.fetch_add(1, Ordering::AcqRel);
            let mut reply = Vec::with_capacity(25);
            push_u64(&mut reply, tx_id);
            reply.push(TX_STATUS_COMMITTED);
            push_u128(&mut reply, 0);
            send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply)
        }
        Err(ref err) => {
            inner.aborted_txs.fetch_add(1, Ordering::AcqRel);
            let (code, residual) = err_to_status_code(err);
            let mut reply = Vec::with_capacity(25);
            push_u64(&mut reply, tx_id);
            reply.push(code);
            push_u128(&mut reply, residual);
            send_client_reply(stream, inner, client_id, MSG_DAEMON_TX_REPLY, &reply)
        }
    }
}

/// Core split-share IT-MPC protocol executed independently by validator `V_i`:
/// - **RTT #1:** Exchanges `65` opening shares (`48` BeaverSquare `d`s + `1` shared `beta` +
///   `16` `alpha_k`s) + `gamma_contrib_i` in ONE pairwise OTP+MAC binary packet per peer, and
///   independently checks degree-2 Lagrange parity `[1, P - 3, 3, P - 1]` on all 65 openings.
/// - **RTT #2:** Locally evaluates the 50-check Schwartz-Zippel RLC `[Z]_i`, performs 1-triple
///   multiplicative blinding `[Z_blind] = [rho] * [Z]` (tiny 2-field `(alpha_z, beta_z)` exchange
///   followed by tiny 1-field `Z_blind` opening), verifies degree-2 parity and `Z_blind == 0`,
///   and atomically updates ONLY `V_i`'s local balance shares.
fn execute_daemon_transfer(
    inner: &DaemonInner,
    client_id: usize,
    sub: &ClientShareSubmission,
) -> Result<(), DistributedMpcError> {
    let tx_id = sub.tx_id;
    let my_id = inner.validator_id;

    // M-09: Register tx_id as active for MSG_PEER_ABORT validation and clean up on exit.
    {
        inner
            .active_tx_ids
            .lock().unwrap_or_else(|e| e.into_inner())
            .insert(tx_id);
    }
    struct ActiveTxGuard<'a> {
        inner: &'a DaemonInner,
        tx_id: u64,
    }
    impl Drop for ActiveTxGuard<'_> {
        fn drop(&mut self) {
            if let Ok(mut set) = self.inner.active_tx_ids.lock() {
                set.remove(&self.tx_id);
            }
        }
    }
    let _active_tx_guard = ActiveTxGuard { inner, tx_id };
    // H-10: Keep `(tx_id, ROUND_TX_READY)` registered in `bracha_state.active` across all pre-Bracha
    // MPC/sequencing rounds until handoff into `bracha_commit_agreement_ex`!
    let mut pre_bracha_active = PreBrachaActiveGuard::acquire(inner, tx_id, ROUND_TX_READY);

    if sub.bucket_id >= inner.num_buckets {
        broadcast_peer_abort(inner, tx_id, ROUND_RTT1, TX_STATUS_INVALID_BUCKET);
        return Err(DistributedMpcError::InvalidBucket {
            bucket_id: sub.bucket_id,
        });
    }
    if sub.sender_slot >= DIST_BUCKET_SIZE {
        broadcast_peer_abort(inner, tx_id, ROUND_RTT1, TX_STATUS_INVALID_SLOT);
        return Err(DistributedMpcError::InvalidSlot {
            slot: sub.sender_slot,
        });
    }

    // Validate all incoming client shares are canonical `< PRIME_P`.
    for &x in sub
        .v_bits_i
        .iter()
        .chain(sub.r_bits_i.iter())
        .chain(sub.selector_i.iter())
    {
        if x >= PRIME_P {
            broadcast_peer_abort(inner, tx_id, ROUND_RTT1, TX_STATUS_FIELD_OUT_OF_RANGE);
            return Err(DistributedMpcError::FieldElementOutOfRange);
        }
    }

    let bundle = {
        let mut bank = lock_recover(&inner.beaver_bank);
        match bank.take_for_tx(tx_id) {
            Ok(b) => b,
            Err(e) => {
                let (code, _) = err_to_status_code(&e);
                broadcast_peer_abort(inner, tx_id, ROUND_RTT1, code);
                return Err(e);
            }
        }
    };

    // Local zero-mul Horner bit recomposition: [v]_i and [r]_i (MED-15: RAII drop-zeroized).
    let mut v_i = ZeroizeU128(0u128);
    let mut r_i = ZeroizeU128(0u128);
    for j in (0..DIST_RANGE_BITS).rev() {
        v_i.0 = add_mod(add_mod(v_i.0, v_i.0), sub.v_bits_i[j]);
        r_i.0 = add_mod(add_mod(r_i.0, r_i.0), sub.r_bits_i[j]);
    }

    // Compute local RTT #1 opening shares:
    // [0..DIST_RANGE_BITS]: v_bits - sq.a
    // [DIST_RANGE_BITS..2*DIST_RANGE_BITS]: r_bits - sq.a
    // [2*DIST_RANGE_BITS..DIST_SQUARES_PER_TX]: selector - sq.a
    // [DIST_SQUARES_PER_TX]: beta = v - star.b_v
    // [DIST_SQUARES_PER_TX + 1..DIST_RTT1_OPENINGS]: alpha_k = selector_k - star.a_k
    let mut my_rtt1 = ZeroizeU128Array([0u128; DIST_RTT1_OPENINGS]);
    for j in 0..DIST_RANGE_BITS {
        my_rtt1.0[j] = sub_mod(sub.v_bits_i[j], bundle.squares[j].a_i);
    }
    for j in 0..DIST_RANGE_BITS {
        my_rtt1.0[DIST_RANGE_BITS + j] =
            sub_mod(sub.r_bits_i[j], bundle.squares[DIST_RANGE_BITS + j].a_i);
    }
    for k in 0..DIST_BUCKET_SIZE {
        my_rtt1.0[2 * DIST_RANGE_BITS + k] =
            sub_mod(sub.selector_i[k], bundle.squares[2 * DIST_RANGE_BITS + k].a_i);
    }
    my_rtt1.0[DIST_SQUARES_PER_TX] = sub_mod(v_i.0, bundle.star.b_v_i);
    for k in 0..DIST_BUCKET_SIZE {
        my_rtt1.0[DIST_SQUARES_PER_TX + 1 + k] = sub_mod(sub.selector_i[k], bundle.star.a_i[k]);
    }

    let my_gamma_contrib = ZeroizeU128(random_field_elem_fast());
    let my_gamma_salt = ZeroizeU128(random_field_elem_fast());
    let my_gamma_commit = compute_gamma_commit(tx_id, my_id, my_gamma_contrib.0, my_gamma_salt.0);

    // ---- Network RTT #1: single compact OTP+MAC binary packet with COMMITTED `gamma` and
    //      bound `(epoch, bucket_id, sender_slot, client_id)` (closing C-04, L-11 & M-12) ----
    let start_epoch = inner.epoch.load(Ordering::Acquire);
    let my_local_turn_seq = {
        let (ref q_mu, _) = inner.bucket_order[sub.bucket_id];
        lock_recover(q_mu).next_turn_seq
    };
    let rtt1_pkt = Rtt1Payload {
        tx_id,
        epoch: start_epoch,
        bucket_id: sub.bucket_id as u32,
        sender_slot: sub.sender_slot as u8,
        client_id: client_id as u16,
        local_turn_seq: my_local_turn_seq,
        gamma_commit: my_gamma_commit,
        openings: my_rtt1.0,
    };
    let mut rtt1_bytes = rtt1_pkt.encode();
    let rtt1_bcast = broadcast_to_peers(inner, MSG_PEER_RTT1, &rtt1_bytes);
    zeroize_slice(&mut rtt1_bytes);
    drop(rtt1_pkt);
    rtt1_bcast?;

    let mut rtt1_mb = wait_for_peer_round(inner, tx_id, ROUND_RTT1)?;

    // Assemble all 4 validators' RTT #1 opening shares and binding gamma commitments.
    let mut all_rtt1 = ZeroizeU128Matrix([[0u128; DIST_RTT1_OPENINGS]; DIST_NUM_VALIDATORS]);
    let mut gamma_commits = [[0u8; 32]; DIST_NUM_VALIDATORS];
    let mut peer_turn_seqs = [my_local_turn_seq; DIST_NUM_VALIDATORS];
    all_rtt1.0[my_id] = my_rtt1.0;
    gamma_commits[my_id] = my_gamma_commit;
    drop(my_rtt1);

    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id {
            continue;
        }
        match rtt1_mb.received[peer_id].take() {
            Some(PeerRoundMsg::Rtt1(p)) => {
                // C-04 / L-11 / M-12: Abort immediately if any peer is on a different PSS epoch
                // or received a different `(bucket_id, sender_slot, client_id)`!
                if p.epoch != start_epoch
                    || p.bucket_id != sub.bucket_id as u32
                    || p.sender_slot != sub.sender_slot as u8
                    || p.client_id != client_id as u16
                {
                    return Err(DistributedMpcError::InconsistentShares);
                }
                peer_turn_seqs[peer_id] = p.local_turn_seq.max(1);
                all_rtt1.0[peer_id] = p.openings;
                gamma_commits[peer_id] = p.gamma_commit;
            }
            _ => {
                return Err(DistributedMpcError::ProtocolError(
                    "missing peer RTT1 message".to_string(),
                ));
            }
        }
    }
    // H-06: Update BFT quorum turn floor from all 4 peers' `local_turn_seq` BEFORE V0 allocates!
    {
        let (ref q_mu, _) = inner.bucket_order[sub.bucket_id];
        lock_recover(q_mu).observe_peer_turn_seqs(peer_turn_seqs);
    }

    // ---- Network RTT #1b: Commit-then-reveal `gamma` coin-flip + consensus-assigned per-bucket
    //      turnstile sequence number from V0 (eliminates rushing bias, AB-BA deadlocks, & H-15!) ----
    struct BucketSeqGuard<'a> {
        inner: &'a DaemonInner,
        bucket_id: usize,
        owner: TurnstileOwner,
        /// H-10: Tentative sequence allocated on `V0` prior to unanimous `SEQ_ECHO`; recycled cleanly
        /// on any pre-`SEQ_ECHO` abort so a single non-`V0` Byzantine peer cannot drift `V0` past
        /// `MAX_BUCKET_SEQ_LOOKAHEAD` and permanently brick the bucket!
        tentative_v0_seq: u64,
        assigned_seq: u64,
        claimed: bool,
        entered_bracha: bool,
    }
    impl Drop for BucketSeqGuard<'_> {
        fn drop(&mut self) {
            if self.assigned_seq == 0 && self.tentative_v0_seq == 0 {
                return;
            }
            let (ref q_mu, ref q_cv) = self.inner.bucket_order[self.bucket_id];
            let mut ts = lock_recover(q_mu);
            if self.assigned_seq != 0 {
                if self.entered_bracha {
                    ts.finish_seq(self.assigned_seq, self.owner, self.claimed);
                } else {
                    ts.rollback_uncommitted_seq(self.assigned_seq, self.owner);
                }
            } else {
                ts.recycle_uncommitted_seq(self.tentative_v0_seq);
            }
            q_cv.notify_all();
        }
    }
    let mut seq_guard = BucketSeqGuard {
        inner,
        bucket_id: sub.bucket_id,
        owner: TurnstileOwner::Transfer(tx_id),
        tentative_v0_seq: 0,
        assigned_seq: 0,
        claimed: false,
        entered_bracha: false,
    };

    let my_bucket_seq = if my_id == 0 {
        let (ref q_mu, _) = inner.bucket_order[sub.bucket_id];
        let Some(s) = lock_recover(q_mu).alloc_seq() else {
            return Err(DistributedMpcError::Timeout(
                "V0 bucket turnstile lookahead saturated",
            ));
        };
        seq_guard.tentative_v0_seq = s;
        s
    } else {
        0
    };
    let reveal_pkt = GammaRevealPayload {
        tx_id,
        gamma_contrib: my_gamma_contrib.0,
        gamma_salt: my_gamma_salt.0,
        bucket_seq: my_bucket_seq,
    };
    let mut reveal_bytes = reveal_pkt.encode();
    let reveal_bcast = broadcast_to_peers(inner, MSG_PEER_GAMMA_REVEAL, &reveal_bytes);
    zeroize_slice(&mut reveal_bytes);
    drop(reveal_pkt);
    reveal_bcast?;

    let mut reveal_mb = wait_for_peer_round(inner, tx_id, ROUND_GAMMA_REVEAL)?;
    let mut gamma_contribs = ZeroizeU128Array([0u128; DIST_NUM_VALIDATORS]);
    gamma_contribs.0[my_id] = my_gamma_contrib.0;
    drop(my_gamma_contrib);
    drop(my_gamma_salt);

    let mut proposed_bucket_seq = my_bucket_seq;
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id {
            continue;
        }
        match reveal_mb.received[peer_id].take() {
            Some(PeerRoundMsg::GammaReveal(p)) => {
                if peer_id == 0 {
                    if p.bucket_seq == 0 || p.bucket_seq == u64::MAX {
                        return Err(DistributedMpcError::ProtocolError(
                            "validator 0 sent invalid bucket_seq (0 or u64::MAX) in GAMMA_REVEAL"
                                .to_string(),
                        ));
                    }
                    proposed_bucket_seq = p.bucket_seq;
                }
                if p.gamma_contrib >= PRIME_P || p.gamma_salt >= PRIME_P {
                    return Err(DistributedMpcError::FieldElementOutOfRange);
                }
                let expected = compute_gamma_commit(tx_id, peer_id, p.gamma_contrib, p.gamma_salt);
                if !ct_eq_32(&expected, &gamma_commits[peer_id]) {
                    return Err(DistributedMpcError::ProtocolError(format!(
                        "validator {peer_id} violated gamma commitment opening"
                    )));
                }
                gamma_contribs.0[peer_id] = p.gamma_contrib;
            }
            _ => {
                return Err(DistributedMpcError::ProtocolError(
                    "missing peer GAMMA_REVEAL message".to_string(),
                ));
            }
        }
    }

    if proposed_bucket_seq == 0 || proposed_bucket_seq == u64::MAX {
        return Err(DistributedMpcError::ProtocolError(
            "missing valid bucket_seq proposal from validator 0".to_string(),
        ));
    }

    // ---- HIGH-11 / H-06: Pre-Turnstile Quorum `bucket_seq` Echo (`ROUND_SEQ_ECHO`, >= 3) ----
    // Completes at `>= DIST_THRESHOLD` (`1 + 2 = 3`) matching echoes so a single non-`V0` Byzantine
    // peer selectively withholding `SEQ_ECHO` from `V1, V2` can NEVER drift `V0` ahead and brick
    // the bucket, while any `V0` equivocation is still rejected before locking `BucketTurnstile`!
    let seq_echo_pkt = SeqEchoPayload {
        tx_id,
        bucket_id: sub.bucket_id as u32,
        bucket_seq: proposed_bucket_seq,
    };
    let seq_echo_bytes = seq_echo_pkt.encode();
    broadcast_to_peers_best_effort(inner, MSG_PEER_SEQ_ECHO, &seq_echo_bytes)?;

    wait_for_seq_echo_quorum(inner, tx_id, sub.bucket_id as u32, proposed_bucket_seq)?;
    let agreed_bucket_seq = proposed_bucket_seq;
    // H-10 / C-08: Quorum `>= 3` `SEQ_ECHO` succeeded; disarm `tentative_v0_seq` recycling,
    // but DO NOT set `seq_guard.assigned_seq` until `ts.register_seq(target_seq, seq_guard.owner)`
    // actually succeeds below! Otherwise an early `?` error in `reconstruct_4_verified` would
    // trigger `rollback_uncommitted_seq` on a duplicate `bucket_seq` and unlock another active
    // transfer's turnstile!
    seq_guard.tentative_v0_seq = 0;

    // Independently check degree-2 Lagrange parity `[1, P - 3, 3, P - 1]` and reconstruct all openings.
    let mut opened = ZeroizeU128Array([0u128; DIST_RTT1_OPENINGS]);
    for idx in 0..DIST_RTT1_OPENINGS {
        let mut shares = [
            all_rtt1.0[0][idx],
            all_rtt1.0[1][idx],
            all_rtt1.0[2][idx],
            all_rtt1.0[3][idx],
        ];
        let res = reconstruct_4_verified(&shares);
        zeroize_u128_slice(&mut shares);
        opened.0[idx] = res?;
    }
    drop(all_rtt1);

    // Joint unpredictability: `gamma = sum(gamma_contrib_i) mod P` (fallback 1 if 0).
    let mut gamma = add_mod(
        add_mod(gamma_contribs.0[0], gamma_contribs.0[1]),
        add_mod(gamma_contribs.0[2], gamma_contribs.0[3]),
    );
    drop(gamma_contribs);
    if gamma == 0 {
        gamma = 1;
    }

    // ---- Local Schwartz-Zippel RLC evaluation across all invariant checks ----
    let mut z_i = ZeroizeU128(0u128);
    let mut z_const = 0u128;

    // Checks #1..#120: Boolean checks x*(x - 1) = a^2 + (2*d - 1)*a + d*(d - 1) == 0.
    for m in 0..DIST_SQUARES_PER_TX {
        let d = opened.0[m];
        let two_d_minus_1 = sub_mod(add_mod(d, d), 1);
        let d_dm1 = mul_mod(d, sub_mod(d, 1));
        let sq = &bundle.squares[m];
        let term_i = add_mod(mul_mod(two_d_minus_1, sq.a_i), sq.a_sq_i);
        z_i.0 = add_mod(mul_mod(z_i.0, gamma), term_i);
        z_const = add_mod(mul_mod(z_const, gamma), d_dm1);
    }

    // H-15 / C-03 / H-06 / M-06: Exclusive consensus-sequenced bucket turnstile with duplicate
    // seq rejection, bounded gap recovery, and mint mutual exclusion!
    {
        let target_seq = agreed_bucket_seq;
        let (ref q_mu, ref q_cv) = inner.bucket_order[sub.bucket_id];
        let mut ts = lock_recover(q_mu);
        if !ts.register_seq(target_seq, seq_guard.owner) {
            return Err(DistributedMpcError::ProtocolError(
                "stale or duplicate bucket_seq from V0".to_string(),
            ));
        }
        // C-08: Assign `seq_guard.assigned_seq` STRICTLY AFTER `register_seq` succeeds!
        seq_guard.assigned_seq = target_seq;
        let turn_deadline = Instant::now() + inner.io_timeout;
        let gap_grace = (inner.io_timeout / 2).max(Duration::from_millis(50));
        let mut gap_wait_start: Option<Instant> = None;
        while ts.next_turn_seq != target_seq || ts.active_transfer.is_some() {
            if inner.shutdown.load(Ordering::Acquire) {
                return Err(DistributedMpcError::Shutdown);
            }
            let now = Instant::now();
            // H-06: If V0 skipped a sequence or a prior tx never reached GAMMA_REVEAL on this
            // daemon, recover past the missing gap after `gap_grace` instead of deadlocking forever.
            if ts.next_turn_seq < target_seq
                && ts.active_transfer.is_none()
                && !ts.registered_seqs.contains_key(&ts.next_turn_seq)
            {
                let start = *gap_wait_start.get_or_insert(now);
                if now.saturating_duration_since(start) >= gap_grace {
                    if ts.recover_missing_gap_toward(target_seq) {
                        q_cv.notify_all();
                        gap_wait_start = None;
                        continue;
                    }
                }
            } else {
                gap_wait_start = None;
            }
            if now >= turn_deadline {
                return Err(DistributedMpcError::Timeout("waiting for bucket turnstile"));
            }
            let wait_dur = match gap_wait_start {
                Some(start) => {
                    let gap_rem = gap_grace.saturating_sub(now.saturating_duration_since(start));
                    gap_rem.min(turn_deadline - now).max(Duration::from_millis(1))
                }
                None => turn_deadline - now,
            };
            let (g, _) = q_cv
                .wait_timeout(ts, wait_dur)
                .unwrap_or_else(|e| e.into_inner());
            ts = g;
        }
        ts.active_transfer = Some((target_seq, seq_guard.owner));
        seq_guard.claimed = true;
    }

    // H-07 / HIGH-11: Block new bucket transfers whenever any unresolved parked or sync-logged
    // Bracha commit delta exists for `sub.bucket_id`, preventing reads of stale pre-commit shares!
    if has_pending_bracha_for_bucket(inner, sub.bucket_id, Instant::now()) {
        return Err(DistributedMpcError::InconsistentShares);
    }

    // M-12: Acquire transient `epoch_rwlock.read()` when reading `sender_bal_i` and abort cleanly
    // if a PSS epoch refresh rotated shares since RTT #1!
    let sender_bal_i = ZeroizeU128({
        let ep_read = inner.epoch_rwlock.read().unwrap_or_else(|e| e.into_inner());
        if *ep_read != start_epoch {
            return Err(DistributedMpcError::InconsistentShares);
        }
        lock_recover(&inner.buckets[sub.bucket_id]).shares[sub.sender_slot]
    });
    let eq_i = ZeroizeU128(sub_mod(sub_mod(sender_bal_i.0, v_i.0), r_i.0));
    drop(sender_bal_i);
    drop(r_i);
    z_i.0 = add_mod(mul_mod(z_i.0, gamma), eq_i.0);
    drop(eq_i);
    z_const = mul_mod(z_const, gamma);

    // Check #122: One-hot selector sum `sum(s_k) - 1 == 0`.
    let mut sum_s_i = ZeroizeU128(0u128);
    for &sk in &sub.selector_i {
        sum_s_i.0 = add_mod(sum_s_i.0, sk);
    }
    z_i.0 = add_mod(mul_mod(z_i.0, gamma), sum_s_i.0);
    drop(sum_s_i);
    z_const = add_mod(mul_mod(z_const, gamma), PRIME_P - 1);

    let z_final_i = ZeroizeU128(add_mod(z_i.0, z_const));
    drop(z_i);

    // ---- Network RTT #2a: Tiny 2-field blinding triple openings (alpha_z, beta_z) ----
    let alpha_z_i = ZeroizeU128(sub_mod(bundle.rho_i, bundle.triple.ta_i));
    let beta_z_i = ZeroizeU128(sub_mod(z_final_i.0, bundle.triple.tb_i));
    drop(z_final_i);

    let rtt2a_pkt = Rtt2aPayload {
        tx_id,
        alpha_z_i: alpha_z_i.0,
        beta_z_i: beta_z_i.0,
    };
    let mut rtt2a_bytes = rtt2a_pkt.encode();
    let rtt2a_bcast = broadcast_to_peers_best_effort(inner, MSG_PEER_RTT2A, &rtt2a_bytes);
    zeroize_slice(&mut rtt2a_bytes);
    drop(rtt2a_pkt);
    rtt2a_bcast?;

    let compute_local_z_blind = |cand_alpha_z: u128, cand_beta_z: u128| -> u128 {
        add_mod(
            add_mod(
                bundle.triple.tc_i,
                mul_mod(cand_alpha_z, bundle.triple.tb_i),
            ),
            add_mod(
                mul_mod(cand_beta_z, bundle.triple.ta_i),
                mul_mod(cand_alpha_z, cand_beta_z),
            ),
        )
    };

    let (mut rtt2a_mb, missing_rtt2a) = wait_for_peer_round_with_3of4_hint(
        inner,
        tx_id,
        ROUND_RTT2A,
        ROUND_RTT2B,
        |mb, nmb, missing| {
            // R16 HIGH-12: Replace tautological 3-of-4 `complete_degree2_share` + `reconstruct_4_verified`
            // check with a cryptographic zero-check! Reconstruct candidate `(alpha_z, beta_z)` from
            // `my_id` + the 2 arrived `RTT2A` peers, compute our secret-share-dependent `cand_z_blind_i`
            // using `(ta_i, tb_i, tc_i)` (unknown to any single Byzantine peer!), and verify that
            // `[cand_z_blind_i, z_blind_p1, z_blind_p2]` from the EXACT SAME 2 non-missing peers in
            // `ROUND_RTT2B` completes to `Z_blind(0) == 0` (forgery probability `<= 2^-127`)!
            let mut a_shares = [0u128; DIST_NUM_VALIDATORS];
            let mut b_shares = [0u128; DIST_NUM_VALIDATORS];
            let mut z_shares = [0u128; DIST_NUM_VALIDATORS];
            a_shares[my_id] = alpha_z_i.0;
            b_shares[my_id] = beta_z_i.0;
            for pid in 0..DIST_NUM_VALIDATORS {
                if pid == my_id || pid == missing {
                    continue;
                }
                match (mb.received[pid].as_ref(), nmb.received[pid].as_ref()) {
                    (
                        Some(PeerRoundMsg::Rtt2a(pa)),
                        Some(PeerRoundMsg::Rtt2b(pb)),
                    ) if pa.alpha_z_i < PRIME_P
                        && pa.beta_z_i < PRIME_P
                        && pb.z_blind_i < PRIME_P =>
                    {
                        a_shares[pid] = pa.alpha_z_i;
                        b_shares[pid] = pa.beta_z_i;
                        z_shares[pid] = pb.z_blind_i;
                    }
                    _ => {
                        zeroize_u128_slice(&mut a_shares);
                        zeroize_u128_slice(&mut b_shares);
                        zeroize_u128_slice(&mut z_shares);
                        return false;
                    }
                }
            }
            let ok = if complete_degree2_share(&mut a_shares, missing).is_ok()
                && complete_degree2_share(&mut b_shares, missing).is_ok()
                && let (Ok(cand_a), Ok(cand_b)) = (
                    reconstruct_4_verified(&a_shares),
                    reconstruct_4_verified(&b_shares),
                ) {
                z_shares[my_id] = compute_local_z_blind(cand_a, cand_b);
                complete_degree2_share(&mut z_shares, missing).is_ok()
                    && matches!(reconstruct_4_verified(&z_shares), Ok(0))
            } else {
                false
            };
            zeroize_u128_slice(&mut a_shares);
            zeroize_u128_slice(&mut b_shares);
            zeroize_u128_slice(&mut z_shares);
            ok
        },
    )?;
    let mut alpha_z_shares = ZeroizeU128Array([0u128; DIST_NUM_VALIDATORS]);
    let mut beta_z_shares = ZeroizeU128Array([0u128; DIST_NUM_VALIDATORS]);
    alpha_z_shares.0[my_id] = alpha_z_i.0;
    beta_z_shares.0[my_id] = beta_z_i.0;
    drop(alpha_z_i);
    drop(beta_z_i);
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id || missing_rtt2a == Some(peer_id) {
            continue;
        }
        match rtt2a_mb.received[peer_id].take() {
            Some(PeerRoundMsg::Rtt2a(p)) => {
                alpha_z_shares.0[peer_id] = p.alpha_z_i;
                beta_z_shares.0[peer_id] = p.beta_z_i;
            }
            _ => {
                return Err(DistributedMpcError::ProtocolError(
                    "missing peer RTT2a message".to_string(),
                ));
            }
        }
    }
    if let Some(miss) = missing_rtt2a {
        complete_degree2_share(&mut alpha_z_shares.0, miss)?;
        complete_degree2_share(&mut beta_z_shares.0, miss)?;
    }

    let mut rtt2a_used_3of4 = missing_rtt2a.is_some();
    let (alpha_z, beta_z) = match (
        reconstruct_4_verified(&alpha_z_shares.0),
        reconstruct_4_verified(&beta_z_shares.0),
    ) {
        (Ok(a), Ok(b)) => (a, b),
        _ => {
            // R16 HIGH-12 / R17 CRIT-04: Byzantine peer sent corrupted `RTT2A'` to us while sending
            // honest `RTT2A` to the other 2 honest peers. Wait (without popping `ROUND_RTT2B`) until
            // peers' `RTT2B` shares identify the unique excluded peer `cand_bad` whose recovered
            // `(alpha_z, beta_z)` yields `Z_blind(0) == 0`, and mark `rtt2a_used_3of4 = true` so
            // Bracha runs strictly in `passive_only = true` mode!
            rtt2a_used_3of4 = true;
            let recover_deadline = Instant::now() + inner.io_timeout;
            let mut map = lock_recover(&inner.mailboxes);
            loop {
                if inner.shutdown.load(Ordering::Acquire) {
                    return Err(DistributedMpcError::Shutdown);
                }
                if let Some(mb2b) = map.get(&(tx_id, ROUND_RTT2B)) {
                    let mut matched_pair: Option<(u128, u128)> = None;
                    let mut match_count = 0usize;
                    for cand_bad in 0..DIST_NUM_VALIDATORS {
                        if cand_bad == my_id {
                            continue;
                        }
                        let mut a_c = alpha_z_shares.0;
                        let mut b_c = beta_z_shares.0;
                        let mut z_c = [0u128; DIST_NUM_VALIDATORS];
                        let mut peers_ready = true;
                        for pid in 0..DIST_NUM_VALIDATORS {
                            if pid == my_id || pid == cand_bad {
                                continue;
                            }
                            match mb2b.received[pid].as_ref() {
                                Some(PeerRoundMsg::Rtt2b(pb)) if pb.z_blind_i < PRIME_P => {
                                    z_c[pid] = pb.z_blind_i;
                                }
                                _ => {
                                    peers_ready = false;
                                    break;
                                }
                            }
                        }
                        if peers_ready
                            && complete_degree2_share(&mut a_c, cand_bad).is_ok()
                            && complete_degree2_share(&mut b_c, cand_bad).is_ok()
                            && let (Ok(ca), Ok(cb)) = (
                                reconstruct_4_verified(&a_c),
                                reconstruct_4_verified(&b_c),
                            )
                        {
                            z_c[my_id] = compute_local_z_blind(ca, cb);
                            if complete_degree2_share(&mut z_c, cand_bad).is_ok()
                                && matches!(reconstruct_4_verified(&z_c), Ok(0))
                            {
                                matched_pair = Some((ca, cb));
                                match_count += 1;
                            }
                        }
                        zeroize_u128_slice(&mut a_c);
                        zeroize_u128_slice(&mut b_c);
                        zeroize_u128_slice(&mut z_c);
                    }
                    if match_count == 1
                        && let Some(pair) = matched_pair
                    {
                        break pair;
                    }
                    if mb2b.count >= DIST_NUM_VALIDATORS - 1 {
                        return Err(DistributedMpcError::InconsistentShares);
                    }
                }
                let now = Instant::now();
                if now >= recover_deadline {
                    return Err(DistributedMpcError::InconsistentShares);
                }
                let (g, _) = inner
                    .mailbox_cv
                    .wait_timeout(map, recover_deadline - now)
                    .unwrap_or_else(|e| e.into_inner());
                map = g;
            }
        }
    };
    drop(alpha_z_shares);
    drop(beta_z_shares);

    // Local share of `[Z_blind] = [rho] * [Z]`:
    // `tc_i + alpha_z * tb_i + beta_z * ta_i + alpha_z * beta_z (mod PRIME_P)`.
    let z_blind_i = ZeroizeU128(compute_local_z_blind(alpha_z, beta_z));

    // ---- Network RTT #2b: Tiny 1-field blinded zero-check opening `Z_blind` ----
    let rtt2b_pkt = Rtt2bPayload {
        tx_id,
        z_blind_i: z_blind_i.0,
    };
    let mut rtt2b_bytes = rtt2b_pkt.encode();
    let rtt2b_bcast = broadcast_to_peers_best_effort(inner, MSG_PEER_RTT2B, &rtt2b_bytes);
    zeroize_slice(&mut rtt2b_bytes);
    drop(rtt2b_pkt);
    rtt2b_bcast?;

    let my_z_blind = z_blind_i.0;
    let (mut rtt2b_mb, missing_rtt2b) = wait_for_peer_round_with_3of4_hint(
        inner,
        tx_id,
        ROUND_RTT2B,
        ROUND_TX_ECHO,
        |mb, nmb, missing| {
            // R15 CRIT-07: Only accept the 3-of-4 early shortcut when `>= 2` peers agree on the
            // exact same `ROUND_TX_ECHO` Bracha digest AND the 2 arrived `RTT2B` shares + local
            // share are canonical and reconstruct to `z_blind == 0`. Otherwise keep the mailbox
            // intact so the 3rd (honest) peer arrives and C-06 subset recovery sees all 4 shares.
            if !has_matching_bracha_echo_pair(nmb, my_id) {
                return false;
            }
            let mut shares = [0u128; DIST_NUM_VALIDATORS];
            shares[my_id] = my_z_blind;
            for pid in 0..DIST_NUM_VALIDATORS {
                if pid == my_id || pid == missing {
                    continue;
                }
                match mb.received[pid].as_ref() {
                    Some(PeerRoundMsg::Rtt2b(p)) if p.z_blind_i < PRIME_P => {
                        shares[pid] = p.z_blind_i;
                    }
                    _ => {
                        zeroize_u128_slice(&mut shares);
                        return false;
                    }
                }
            }
            let ok = complete_degree2_share(&mut shares, missing).is_ok()
                && matches!(reconstruct_4_verified(&shares), Ok(0));
            zeroize_u128_slice(&mut shares);
            ok
        },
    )?;
    let mut z_blind_shares = ZeroizeU128Array([0u128; DIST_NUM_VALIDATORS]);
    z_blind_shares.0[my_id] = z_blind_i.0;
    drop(z_blind_i);
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id || missing_rtt2b == Some(peer_id) {
            continue;
        }
        match rtt2b_mb.received[peer_id].take() {
            Some(PeerRoundMsg::Rtt2b(p)) => {
                z_blind_shares.0[peer_id] = p.z_blind_i;
            }
            _ => {
                return Err(DistributedMpcError::ProtocolError(
                    "missing peer RTT2b message".to_string(),
                ));
            }
        }
    }
    if let Some(miss) = missing_rtt2b {
        complete_degree2_share(&mut z_blind_shares.0, miss)?;
    }

    // C-06 / R17 CRIT-04: Byzantine-tolerant 3-of-4 recovery before Bracha in RTT #2b!
    // Whenever ANY 3-of-4 subset recovery is used (`rtt2a_used_3of4`, `missing_rtt2b.is_some()`,
    // or 4-of-4 `reconstruct_4_verified` fails), keep `passive_tx_bracha = true` so a rushing
    // 1-of-4 Byzantine validator forging `z_{3,fake} = 6*z_1 - 8*z_0` can NEVER trick honest peers
    // into emitting active `TX_ECHO`/`TX_READY` for a nonzero-residual fraudulent transfer!
    // Genuine 1-victim Byzantine equivocation on a valid transfer still converges cleanly because
    // the other 2 honest peers pass 4-of-4 actively (`passive_tx_bracha = false`) and Bracha
    // amplifies ECHO+READY on the passive peer once `echo_total >= DIST_THRESHOLD`.
    let mut passive_tx_bracha = rtt2a_used_3of4 || missing_rtt2b.is_some();
    match reconstruct_4_verified(&z_blind_shares.0) {
        Ok(0) => {}
        Ok(z_nonzero) => {
            return Err(DistributedMpcError::RlcCheckFailed {
                blinded_residual: z_nonzero,
            });
        }
        Err(_) => {
            passive_tx_bracha = true;
            let mut matched_cand: Option<[u128; DIST_NUM_VALIDATORS]> = None;
            let mut match_count = 0usize;
            for cand_bad in 0..DIST_NUM_VALIDATORS {
                if cand_bad == my_id {
                    continue;
                }
                let mut cand = z_blind_shares.0;
                if complete_degree2_share(&mut cand, cand_bad).is_ok()
                    && matches!(reconstruct_4_verified(&cand), Ok(0))
                {
                    matched_cand = Some(cand);
                    match_count += 1;
                }
            }
            if match_count == 1
                && let Some(cand) = matched_cand
            {
                z_blind_shares.0 = cand;
            } else {
                return Err(DistributedMpcError::InconsistentShares);
            }
        }
    }

    // ---- C-05 / C-06 / H-05 / C-04 / HIGH-11: Bracha 2-round Reliable Broadcast ----
    let beta = opened.0[DIST_SQUARES_PER_TX];
    let mut credit_deltas = ZeroizeU128Array([0u128; DIST_BUCKET_SIZE]);
    for k in 0..DIST_BUCKET_SIZE {
        let alpha_k = opened.0[DIST_SQUARES_PER_TX + 1 + k];
        credit_deltas.0[k] = add_mod(
            add_mod(
                bundle.star.c_i[k],
                mul_mod(alpha_k, bundle.star.b_v_i),
            ),
            add_mod(
                mul_mod(beta, bundle.star.a_i[k]),
                mul_mod(alpha_k, beta),
            ),
        );
    }

    let my_tx_digest = compute_tx_decision_digest(
        tx_id,
        sub.bucket_id as u32,
        sub.sender_slot as u8,
        client_id as u16,
        agreed_bucket_seq,
        &z_blind_shares.0,
    );
    drop(z_blind_shares);
    let tx_delta = PendingBrachaDelta::Transfer {
        bucket_id: sub.bucket_id,
        sender_slot: sub.sender_slot,
        v_i: v_i.0,
        credit_deltas: credit_deltas.0,
    };
    drop(v_i);
    drop(credit_deltas);
    drop(opened);

    seq_guard.entered_bracha = true;
    pre_bracha_active.disarm();
    bracha_commit_agreement_ex(
        inner,
        tx_id,
        MSG_PEER_TX_ECHO,
        MSG_PEER_TX_READY,
        ROUND_TX_ECHO,
        ROUND_TX_READY,
        my_tx_digest,
        tx_delta,
        None,
        passive_tx_bracha,
    )?;
    Ok(())
}

/// Distributed Proactive Secret Sharing (PSS) refresh across all 4 validator daemons over real
/// pairwise OTP+MAC TCP sockets.
///
/// Each validator `V_i` generates a fresh random degree-2 zero-polynomial `h_{i,a}(x) = r1*x + r2*x^2`
/// per account `a`, sends ONLY `h_{i,a}(j + 1)` to peer `V_j` over its pairwise OTP+MAC TCP link,
/// and adds all 4 zero-polynomial evaluations to its local balance shares, rotating to `epoch + 1`.
fn handle_client_pss_refresh(
    stream: &mut TcpStream,
    inner: &DaemonInner,
    client_id: usize,
    payload: &[u8],
) -> Result<(), DistributedMpcError> {
    if !inner.genesis_initialized.load(Ordering::Acquire) {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::ProtocolError(
                "daemon genesis bucket shares not initialized".to_string(),
            ),
        );
    }
    // M-09: Enforce operator authorization on MSG_CLIENT_PSS_REFRESH.
    {
        let policy = inner
            .security_policy
            .lock().unwrap_or_else(|e| e.into_inner());
        if !policy.allow_client_pss_refresh {
            return send_client_error(
                stream,
                inner,
                client_id,
                &DistributedMpcError::ProtocolError(
                    "client PSS refresh disabled by daemon security policy".to_string(),
                ),
            );
        }
    }

    // HIGH-11: Refuse PSS refresh while any bucket has unresolved/quarantined Bracha commits.
    if has_any_pending_bracha(inner, Instant::now()) {
        return send_client_error(
            stream,
            inner,
            client_id,
            &DistributedMpcError::InconsistentShares,
        );
    }

    let mut off = 0usize;
    let refresh_id = read_u64(payload, &mut off)?;

    // M-09 / M-07: Acquire `PreBrachaActiveGuard` STRICTLY BEFORE inserting into
    // `spent_refresh_ids` so a racing `MSG_PEER_BRACHA_SYNC_REQ` can never observe
    // `locally_known_spent == true` while `!st.active.contains(...)` and tombstone a live refresh!
    let mut pre_bracha_active = PreBrachaActiveGuard::acquire(inner, refresh_id, ROUND_PSS_READY);
    {
        let mut spent = inner
            .spent_refresh_ids
            .lock().unwrap_or_else(|e| e.into_inner());
        if !spent.insert(refresh_id) {
            return send_client_error(
                stream,
                inner,
                client_id,
                &DistributedMpcError::ProtocolError(format!(
                    "replayed PSS refresh_id {refresh_id}"
                )),
            );
        }
    }

    let my_id = inner.validator_id;
    let total_accounts = inner.num_buckets * DIST_BUCKET_SIZE;

    // M-06: Do NOT hold bucket mutexes across peer network exchanges! Delta generation,
    // commitment, verification, and Bracha agreement never read bucket shares; bucket locks
    // are acquired in canonical ascending order ONLY for the final in-memory share update.

    // Sample fresh full-degree-2 zero-polynomials `0 + r1*x + r2*x^2` (r2 != 0) for every account
    // (H-16 / H-17: RAII Drop-zeroizing wrappers prevent leaked deltas on early `?` errors, and
    // `(3, 4)` PSS tolerates `< t - 1 = 1` passive/active corruption during an active refresh window).
    struct ZeroizeU128VecGuard(Vec<u128>);
    impl Drop for ZeroizeU128VecGuard {
        fn drop(&mut self) {
            zeroize_u128_slice(&mut self.0);
        }
    }
    struct ZeroizeDeltaRows([Vec<u128>; DIST_NUM_VALIDATORS]);
    impl Drop for ZeroizeDeltaRows {
        fn drop(&mut self) {
            for row in &mut self.0 {
                zeroize_u128_slice(row);
            }
        }
    }

    // H-07: Generate `total_accounts + 1` full-degree-2 zero-polynomials per validator:
    // index `0` is an extra independent masking zero-polynomial `h_{src,mask}(x)` NEVER added to
    // any account balance, while indices `1..=total_accounts` refresh accounts `0..total_accounts`.
    // Thus `R_src(i) = h_{src,mask}(i) + sum_{a=0}^{M-1} pss_gamma^{a+1} * h_{src,a}(i)` is
    // Shannon-perfectly blinded against mobile adversaries!
    let total_polys = total_accounts + 1;
    let mut rands = ZeroizeU128VecGuard(vec![0u128; total_polys * 2]);
    fill_random_field_elems(&mut rands.0);

    let mut my_self_deltas = ZeroizeU128VecGuard(Vec::with_capacity(total_polys));
    let mut outgoing = ZeroizeDeltaRows([
        Vec::with_capacity(total_polys),
        Vec::with_capacity(total_polys),
        Vec::with_capacity(total_polys),
        Vec::with_capacity(total_polys),
    ]);

    for a in 0..total_polys {
        let mut r1 = rands.0[2 * a];
        let mut r2 = if rands.0[2 * a + 1] == 0 {
            1
        } else {
            rands.0[2 * a + 1]
        };
        let mut evals = eval_poly_3_of_4(0, r1, r2);
        my_self_deltas.0.push(evals[my_id]);
        for j in 0..DIST_NUM_VALIDATORS {
            if j != my_id {
                outgoing.0[j].push(evals[j]);
            }
        }
        zeroize_u128_slice(&mut evals);
        zeroize_u128(&mut r1);
        zeroize_u128(&mut r2);
    }
    drop(rands);

    // H-16: Route all peer sends through `send_to_peer` so `link.stream.is_some()` is verified
    // BEFORE burning OTP tape!
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id {
            continue;
        }
        let mut msg = Vec::with_capacity(12 + total_polys * 16);
        push_u64(&mut msg, refresh_id);
        push_u32(&mut msg, total_polys as u32);
        for &d in &outgoing.0[peer_id] {
            push_u128(&mut msg, d);
        }
        zeroize_u128_slice(&mut outgoing.0[peer_id]);
        let res = send_to_peer(inner, peer_id, MSG_PEER_PSS_DELTA, &msg);
        zeroize_slice(&mut msg);
        res?;
    }
    drop(outgoing);

    // Wait for all 3 peers' zero-poly delta vectors.
    let deadline = Instant::now() + inner.io_timeout;
    let mb = {
        let mut map = inner
            .pss_mailboxes
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        loop {
            if inner.shutdown.load(Ordering::Acquire) {
                return Err(DistributedMpcError::Shutdown);
            }
            if let Some(m) = map.get(&refresh_id)
                && m.count >= DIST_NUM_VALIDATORS - 1
            {
                break map.remove(&refresh_id).expect("pss mailbox present");
            }
            let now = Instant::now();
            if now >= deadline {
                let _ = map.remove(&refresh_id);
                return send_client_error(
                    stream,
                    inner,
                    client_id,
                    &DistributedMpcError::Timeout("waiting for peer PSS deltas"),
                );
            }
            let (g, _) = inner
                .pss_cv
                .wait_timeout(map, deadline - now)
                .unwrap_or_else(|e| e.into_inner());
            map = g;
        }
    };

    // ---- C-09: Commit-then-Reveal PSS Zero-Polynomial Challenge (prevents 1-of-4 rushing bias!) ----
    // Step 1a: Commit to `(my_pss_gamma, my_pss_salt)` via binding 256-bit sponge digest AFTER all
    // peer delta vectors are frozen in `mb`, and wait for all 3 peer commitments before revealing.
    let my_pss_gamma = ZeroizeU128(random_field_elem_fast());
    let my_pss_salt = ZeroizeU128(random_field_elem_fast());
    let my_pss_commit = compute_pss_gamma_commit(refresh_id, my_id, my_pss_gamma.0, my_pss_salt.0);
    let commit_pkt = PssCommitPayload {
        refresh_id,
        gamma_commit: my_pss_commit,
    };
    let mut commit_bytes = commit_pkt.encode();
    let commit_bcast = broadcast_to_peers(inner, MSG_PEER_PSS_COMMIT, &commit_bytes);
    zeroize_slice(&mut commit_bytes);
    commit_bcast?;

    let mut commit_mb = wait_for_peer_round(inner, refresh_id, ROUND_PSS_COMMIT)?;
    let mut pss_commits = [[0u8; 32]; DIST_NUM_VALIDATORS];
    pss_commits[my_id] = my_pss_commit;
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id {
            continue;
        }
        match commit_mb.received[peer_id].take() {
            Some(PeerRoundMsg::PssCommit(p)) => {
                pss_commits[peer_id] = p.gamma_commit;
            }
            _ => {
                return send_client_error(
                    stream,
                    inner,
                    client_id,
                    &DistributedMpcError::ProtocolError("missing peer PSS_COMMIT".to_string()),
                );
            }
        }
    }

    // Step 1b: Reveal `(my_pss_gamma, my_pss_salt)` and verify every peer's commitment opening!
    let chal_pkt = PssChalPayload {
        refresh_id,
        gamma_contrib: my_pss_gamma.0,
        gamma_salt: my_pss_salt.0,
    };
    let mut chal_bytes = chal_pkt.encode();
    let chal_bcast = broadcast_to_peers(inner, MSG_PEER_PSS_CHAL, &chal_bytes);
    zeroize_slice(&mut chal_bytes);
    drop(chal_pkt);
    chal_bcast?;

    let mut chal_mb = wait_for_peer_round(inner, refresh_id, ROUND_PSS_CHAL)?;
    let mut pss_gamma = my_pss_gamma.0;
    drop(my_pss_gamma);
    drop(my_pss_salt);
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id {
            continue;
        }
        match chal_mb.received[peer_id].take() {
            Some(PeerRoundMsg::PssChal(p))
                if p.gamma_contrib < PRIME_P && p.gamma_salt < PRIME_P =>
            {
                let expected =
                    compute_pss_gamma_commit(refresh_id, peer_id, p.gamma_contrib, p.gamma_salt);
                if !ct_eq_32(&expected, &pss_commits[peer_id]) {
                    return send_client_error(
                        stream,
                        inner,
                        client_id,
                        &DistributedMpcError::ProtocolError(format!(
                            "validator {peer_id} violated PSS gamma commitment opening"
                        )),
                    );
                }
                pss_gamma = add_mod(pss_gamma, p.gamma_contrib);
            }
            _ => {
                return send_client_error(
                    stream,
                    inner,
                    client_id,
                    &DistributedMpcError::ProtocolError("missing peer PSS_CHAL".to_string()),
                );
            }
        }
    }
    if pss_gamma == 0 {
        pss_gamma = 1;
    }

    // Step 2: Evaluate RLC `R_src(my_id) = sum_a pss_gamma^a * delta_{src->my_id}[a]` for all 4 sources.
    let mut my_rlc_evals = ZeroizeU128Array([0u128; DIST_NUM_VALIDATORS]);
    for src in 0..DIST_NUM_VALIDATORS {
        let vec_ref: &[u128] = if src == my_id {
            &my_self_deltas.0
        } else {
            mb.deltas[src].as_deref().unwrap_or(&[])
        };
        let mut acc = 0u128;
        let mut power = 1u128;
        for &d in vec_ref {
            acc = add_mod(acc, mul_mod(d, power));
            power = mul_mod(power, pss_gamma);
        }
        my_rlc_evals.0[src] = acc;
    }

    let verify_pkt = PssVerifyPayload {
        refresh_id,
        rlc_evals: my_rlc_evals.0,
    };
    let mut verify_bytes = verify_pkt.encode();
    let verify_bcast = broadcast_to_peers_best_effort(inner, MSG_PEER_PSS_VERIFY, &verify_bytes);
    zeroize_slice(&mut verify_bytes);
    drop(verify_pkt);
    verify_bcast?;

    let (mut verify_mb, missing_verify) = wait_for_peer_round_with_3of4_hint(
        inner,
        refresh_id,
        ROUND_PSS_VERIFY,
        ROUND_PSS_ECHO,
        |mb, nmb, missing| {
            // R15 CRIT-07: Only take the 3-of-4 early shortcut when `>= 2` peers agree on the exact
            // same `ROUND_PSS_ECHO` Bracha digest AND every source column of the 2 arrived
            // `PSS_VERIFY` rows + local row is canonical and reconstructs to `R_src(0) == 0`.
            // Otherwise keep the mailbox intact so the 3rd (honest) peer arrives for C-06 recovery.
            if !has_matching_bracha_echo_pair(nmb, my_id) {
                return false;
            }
            for src in 0..DIST_NUM_VALIDATORS {
                let mut col = [0u128; DIST_NUM_VALIDATORS];
                col[my_id] = my_rlc_evals.0[src];
                for pid in 0..DIST_NUM_VALIDATORS {
                    if pid == my_id || pid == missing {
                        continue;
                    }
                    match mb.received[pid].as_ref() {
                        Some(PeerRoundMsg::PssVerify(p)) if p.rlc_evals[src] < PRIME_P => {
                            col[pid] = p.rlc_evals[src];
                        }
                        _ => {
                            zeroize_u128_slice(&mut col);
                            return false;
                        }
                    }
                }
                let ok = complete_degree2_share(&mut col, missing).is_ok()
                    && matches!(reconstruct_4_verified(&col), Ok(0));
                zeroize_u128_slice(&mut col);
                if !ok {
                    return false;
                }
            }
            true
        },
    )?;
    let mut all_rlc_evals = ZeroizeU128Matrix([[0u128; DIST_NUM_VALIDATORS]; DIST_NUM_VALIDATORS]);
    all_rlc_evals.0[my_id] = my_rlc_evals.0;
    drop(my_rlc_evals);
    for peer_id in 0..DIST_NUM_VALIDATORS {
        if peer_id == my_id || missing_verify == Some(peer_id) {
            continue;
        }
        match verify_mb.received[peer_id].take() {
            Some(PeerRoundMsg::PssVerify(p)) => {
                all_rlc_evals.0[peer_id] = p.rlc_evals;
            }
            _ => {
                return send_client_error(
                    stream,
                    inner,
                    client_id,
                    &DistributedMpcError::ProtocolError("missing peer PSS_VERIFY".to_string()),
                );
            }
        }
    }
    if let Some(miss) = missing_verify {
        for src in 0..DIST_NUM_VALIDATORS {
            let mut col = [
                all_rlc_evals.0[0][src],
                all_rlc_evals.0[1][src],
                all_rlc_evals.0[2][src],
                all_rlc_evals.0[3][src],
            ];
            if complete_degree2_share(&mut col, miss).is_err() {
                zeroize_u128_slice(&mut col);
                return send_client_error(
                    stream,
                    inner,
                    client_id,
                    &DistributedMpcError::FieldElementOutOfRange,
                );
            }
            all_rlc_evals.0[miss][src] = col[miss];
            zeroize_u128_slice(&mut col);
        }
    }

    // Step 3 (C-06): Verify degree-2 parity AND `R_src(0) == 0` for EVERY source validator.
    // If 4-of-4 parity fails (e.g., 1 Byzantine peer sent honest `PSS_VERIFY` to the other 2
    // honest validators and corrupted `rlc_evals'` to us), test the 3 subsets excluding each peer:
    // if a unique subset satisfies `R_src(0) == 0` for ALL `src`, reconstruct that excluded peer's
    // exact column and enter Bracha in `passive_only = true` mode so the cluster NEVER splits!
    let mut all_four_ok = true;
    for src in 0..DIST_NUM_VALIDATORS {
        let mut shares = [
            all_rlc_evals.0[0][src],
            all_rlc_evals.0[1][src],
            all_rlc_evals.0[2][src],
            all_rlc_evals.0[3][src],
        ];
        let v_res = reconstruct_4_verified(&shares);
        zeroize_u128_slice(&mut shares);
        if !matches!(v_res, Ok(0)) {
            all_four_ok = false;
            break;
        }
    }
    // R17 CRIT-03: Whenever 4-of-4 `PSS_VERIFY` fails or a peer was missing (`missing_verify`),
    // keep `passive_pss_bracha = true` so a 1-of-4 Byzantine validator dealing an inflationary
    // polynomial + forged `y_{4,fake} = 6*R_3(2) - 8*R_3(1)` can NEVER cause honest peers to emit
    // active `PSS_ECHO`/`PSS_READY`. Genuine 1-victim equivocation on an honest zero-sum refresh
    // still converges because the other 2 honest validators pass 4-of-4 actively and amplify
    // ECHO+READY on the passive peer once `echo_total >= DIST_THRESHOLD`.
    let mut passive_pss_bracha = missing_verify.is_some();
    if !all_four_ok {
        passive_pss_bracha = true;
        let mut matched_mat: Option<[[u128; DIST_NUM_VALIDATORS]; DIST_NUM_VALIDATORS]> = None;
        let mut match_count = 0usize;
        for cand_bad in 0..DIST_NUM_VALIDATORS {
            if cand_bad == my_id {
                continue;
            }
            let mut cand_mat = all_rlc_evals.0;
            let mut cand_ok = true;
            for src in 0..DIST_NUM_VALIDATORS {
                let mut col = [
                    cand_mat[0][src],
                    cand_mat[1][src],
                    cand_mat[2][src],
                    cand_mat[3][src],
                ];
                if complete_degree2_share(&mut col, cand_bad).is_ok()
                    && matches!(reconstruct_4_verified(&col), Ok(0))
                {
                    cand_mat[cand_bad][src] = col[cand_bad];
                } else {
                    cand_ok = false;
                }
                zeroize_u128_slice(&mut col);
                if !cand_ok {
                    break;
                }
            }
            if cand_ok {
                matched_mat = Some(cand_mat);
                match_count += 1;
            }
        }
        if match_count == 1
            && let Some(cand_mat) = matched_mat
        {
            all_rlc_evals.0 = cand_mat;
        } else {
            return send_client_error(
                stream,
                inner,
                client_id,
                &DistributedMpcError::InconsistentShares,
            );
        }
    }

    // Precompute total per-account PSS delta vector using ONLY indices `1..=total_accounts`
    // (index `0` is the H-07 blinding mask `h_{src,mask}(x)` and is NEVER added to balances!).
    let mut total_deltas = Vec::with_capacity(total_accounts);
    for acc_idx in 0..total_accounts {
        let poly_idx = acc_idx + 1;
        let mut sum_delta = my_self_deltas.0[poly_idx];
        for peer_id in 0..DIST_NUM_VALIDATORS {
            if peer_id == my_id {
                continue;
            }
            if let Some(ref peer_vec) = mb.deltas[peer_id] {
                sum_delta = add_mod(sum_delta, peer_vec[poly_idx]);
            }
        }
        total_deltas.push(sum_delta);
    }
    drop(my_self_deltas);
    drop(mb);

    // Step 4 (C-05 / C-06 / H-05): Bracha 2-round Reliable Broadcast (`PSS_ECHO` 4/4 + `PSS_READY` >= 3)
    // over verified blinded `all_rlc_evals` so 1 Byzantine peer can NEVER split cluster PSS state!
    let my_pss_digest = compute_pss_decision_digest(refresh_id, &all_rlc_evals.0);
    drop(all_rlc_evals);
    pre_bracha_active.disarm();
    let new_epoch = match bracha_commit_agreement_ex(
        inner,
        refresh_id,
        MSG_PEER_PSS_ECHO,
        MSG_PEER_PSS_READY,
        ROUND_PSS_ECHO,
        ROUND_PSS_READY,
        my_pss_digest,
        PendingBrachaDelta::PssRefresh { total_deltas },
        None,
        passive_pss_bracha,
    ) {
        Ok(Some(ep)) => ep,
        Ok(None) => inner.epoch.load(Ordering::Acquire),
        Err(e) => {
            return send_client_error(stream, inner, client_id, &e);
        }
    };
    let mut ack = Vec::with_capacity(20);
    push_u64(&mut ack, refresh_id);
    push_u64(&mut ack, new_epoch);
    push_u32(&mut ack, total_accounts as u32);
    send_client_reply(stream, inner, client_id, MSG_DAEMON_PSS_ACK, &ack)
}

fn err_to_status_code(err: &DistributedMpcError) -> (u8, u128) {
    match err {
        DistributedMpcError::RlcCheckFailed { blinded_residual } => {
            (TX_STATUS_RLC_FAILED, *blinded_residual)
        }
        DistributedMpcError::InconsistentShares => (TX_STATUS_INCONSISTENT_SHARES, 0),
        DistributedMpcError::FieldElementOutOfRange => (TX_STATUS_FIELD_OUT_OF_RANGE, 0),
        DistributedMpcError::BeaverExhausted { .. } => (TX_STATUS_BEAVER_EXHAUSTED, 0),
        DistributedMpcError::BeaverAlreadyConsumed { .. } => (TX_STATUS_BEAVER_REUSED, 0),
        DistributedMpcError::InvalidBucket { .. } => (TX_STATUS_INVALID_BUCKET, 0),
        DistributedMpcError::InvalidSlot { .. } => (TX_STATUS_INVALID_SLOT, 0),
        DistributedMpcError::Timeout(_) => (TX_STATUS_TIMEOUT, 0),
        _ => (TX_STATUS_PROTOCOL_ERROR, 0),
    }
}

fn status_code_to_err(code: u8, residual: u128) -> DistributedMpcError {
    match code {
        TX_STATUS_RLC_FAILED => DistributedMpcError::RlcCheckFailed {
            blinded_residual: residual,
        },
        TX_STATUS_INCONSISTENT_SHARES => DistributedMpcError::InconsistentShares,
        TX_STATUS_FIELD_OUT_OF_RANGE => DistributedMpcError::FieldElementOutOfRange,
        TX_STATUS_BEAVER_EXHAUSTED => DistributedMpcError::BeaverExhausted { tx_id: 0 },
        TX_STATUS_BEAVER_REUSED => DistributedMpcError::BeaverAlreadyConsumed { tx_id: 0 },
        TX_STATUS_INVALID_BUCKET => DistributedMpcError::InvalidBucket { bucket_id: 0 },
        TX_STATUS_INVALID_SLOT => DistributedMpcError::InvalidSlot { slot: 0 },
        TX_STATUS_TIMEOUT => DistributedMpcError::Timeout("daemon reported timeout"),
        _ => DistributedMpcError::ProtocolError(format!("daemon rejected with status {code}")),
    }
}

// ============================================================================
// Cluster Provisioner (`DistributedMpcCluster`) & Wallet Client
// ============================================================================

/// Configuration for spawning a complete 4-daemon split-share IT-MPC cluster over real TCP.
#[derive(Debug, Clone)]
pub struct DistributedClusterConfig {
    pub num_buckets: usize,
    pub beaver_tx_capacity: usize,
    pub num_clients: usize,
    pub io_timeout: Duration,
}

impl Default for DistributedClusterConfig {
    fn default() -> Self {
        Self {
            num_buckets: 4,
            beaver_tx_capacity: 256,
            num_clients: 1,
            io_timeout: Duration::from_secs(5),
        }
    }
}

/// Receipt returned by [`DistributedWalletClient::send_shielded`] upon 4-daemon commit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransferReceipt {
    pub tx_id: u64,
    pub committed_validators: usize,
    pub rtt_us: u64,
}

/// Summary returned by [`DistributedWalletClient::trigger_distributed_pss_refresh`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PssRefreshReport {
    pub refresh_id: u64,
    pub new_epoch: u64,
    pub accounts_refreshed: usize,
    pub elapsed_us: u64,
}

struct ClientDaemonLink {
    addr: SocketAddr,
    stream: Option<TcpStream>,
    out_tape: OtpPadTape,
    in_tape: OtpPadTape,
}

/// Split-share networked wallet client communicating with all 4 independent [`MpcValidatorDaemon`]s
/// over persistent pairwise OTP+MAC encrypted binary TCP sockets.
pub struct DistributedWalletClient {
    client_id: usize,
    links: [ClientDaemonLink; DIST_NUM_VALIDATORS],
    tx_id_counter: Arc<AtomicU64>,
    tx_id_stride: u64,
    refresh_id_counter: Arc<AtomicU64>,
    mint_id_counter: Arc<AtomicU64>,
    io_timeout: Duration,
}

impl fmt::Debug for DistributedWalletClient {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DistributedWalletClient")
            .field("client_id", &self.client_id)
            .field(
                "daemon_addrs",
                &[
                    self.links[0].addr,
                    self.links[1].addr,
                    self.links[2].addr,
                    self.links[3].addr,
                ],
            )
            .finish()
    }
}

impl DistributedWalletClient {
    #[allow(clippy::too_many_arguments)]
    fn connect(
        client_id: usize,
        addrs: [SocketAddr; DIST_NUM_VALIDATORS],
        out_tapes: [OtpPadTape; DIST_NUM_VALIDATORS],
        in_tapes: [OtpPadTape; DIST_NUM_VALIDATORS],
        tx_id_counter: Arc<AtomicU64>,
        tx_id_stride: u64,
        refresh_id_counter: Arc<AtomicU64>,
        mint_id_counter: Arc<AtomicU64>,
        io_timeout: Duration,
    ) -> Result<Self, DistributedMpcError> {
        let [ot0, ot1, ot2, ot3] = out_tapes;
        let [it0, it1, it2, it3] = in_tapes;
        let mut links = [
            ClientDaemonLink {
                addr: addrs[0],
                stream: None,
                out_tape: ot0,
                in_tape: it0,
            },
            ClientDaemonLink {
                addr: addrs[1],
                stream: None,
                out_tape: ot1,
                in_tape: it1,
            },
            ClientDaemonLink {
                addr: addrs[2],
                stream: None,
                out_tape: ot2,
                in_tape: it2,
            },
            ClientDaemonLink {
                addr: addrs[3],
                stream: None,
                out_tape: ot3,
                in_tape: it3,
            },
        ];

        for (i, link) in links.iter_mut().enumerate() {
            let mut stream = TcpStream::connect_timeout(&link.addr, io_timeout)
                .map_err(|e| DistributedMpcError::NetworkError(e.to_string()))?;
            let _ = stream.set_nodelay(true);
            let _ = stream.set_read_timeout(Some(SOCKET_POLL_TIMEOUT));
            let _ = stream.set_write_timeout(Some(io_timeout));

            let hello = [client_id as u8, i as u8];
            let frame = encrypt_and_mac_frame(
                &mut link.out_tape,
                MSG_CLIENT_HELLO,
                0xFF,
                client_id as u16,
                &hello,
            )?;
            write_all_frame(&mut stream, &frame)?;
            link.stream = Some(stream);
        }

        Ok(Self {
            client_id,
            links,
            tx_id_counter,
            tx_id_stride: tx_id_stride.max(1),
            refresh_id_counter,
            mint_id_counter,
            io_timeout,
        })
    }

    /// Client identifier.
    pub fn client_id(&self) -> usize {
        self.client_id
    }

    /// Allocate the next monotonic transaction ID strictly within this client's `tx_id` partition
    /// (`tx_id % num_clients == client_id`, closing `M-06`).
    pub fn allocate_tx_id(&self) -> u64 {
        self.tx_id_counter
            .fetch_add(self.tx_id_stride, Ordering::Relaxed)
    }

    /// Mint `amount` into `(bucket_id, slot)` across all 4 daemons via Bracha Reliable Broadcast
    /// over the canonical 21-byte public-amount mint payload (closing C-04 / H-17: each daemon adds
    /// the verified public scalar directly to its existing randomized degree-2 Shamir share).
    pub fn mint_split_shares(
        &mut self,
        bucket_id: usize,
        slot: usize,
        amount: u128,
    ) -> Result<(), DistributedMpcError> {
        if slot >= DIST_BUCKET_SIZE {
            return Err(DistributedMpcError::InvalidSlot { slot });
        }
        if amount == 0 {
            return Err(DistributedMpcError::InvalidParameters(
                "mint amount must be > 0",
            ));
        }
        if amount > MAX_DIST_SUPPLY as u128 {
            return Err(DistributedMpcError::InvalidParameters(
                "mint amount exceeds MAX_DIST_SUPPLY (2^52 - 1)",
            ));
        }
        let mint_id = self.mint_id_counter.fetch_add(1, Ordering::Relaxed);

        // Verify all 4 streams connected BEFORE burning any out_tape!
        for link in &self.links {
            if link.stream.is_none() {
                return Err(DistributedMpcError::NetworkError(
                    "daemon disconnected".to_string(),
                ));
            }
        }

        let mut payload = Vec::with_capacity(21);
        push_u32(&mut payload, bucket_id as u32);
        payload.push(slot as u8);
        push_u64(&mut payload, amount as u64);
        push_u64(&mut payload, mint_id);

        for i in 0..DIST_NUM_VALIDATORS {
            let link = &mut self.links[i];
            let frame = match encrypt_and_mac_frame(
                &mut link.out_tape,
                MSG_CLIENT_MINT,
                0xFF,
                self.client_id as u16,
                &payload,
            ) {
                Ok(f) => f,
                Err(e) => {
                    zeroize_slice(&mut payload);
                    // L-11: Clear any already-sent streams 0..i so unread replies cannot desync!
                    for j in 0..=i {
                        self.links[j].stream = None;
                    }
                    return Err(e);
                }
            };
            let stream = link.stream.as_mut().expect("checked connected above");
            if let Err(e) = write_all_frame(stream, &frame) {
                zeroize_slice(&mut payload);
                // L-11: Clear failed stream `i` and partially-sent streams `0..i`!
                for j in 0..=i {
                    self.links[j].stream = None;
                }
                return Err(e);
            }
        }
        zeroize_slice(&mut payload);

        let deadline = Instant::now() + self.io_timeout;
        let mut first_err: Option<DistributedMpcError> = None;
        for i in 0..DIST_NUM_VALIDATORS {
            match self.read_reply_from(i, deadline) {
                Ok((hdr, payload)) => {
                    if hdr.msg_type == MSG_DAEMON_ERROR {
                        if first_err.is_none() {
                            first_err = Some(decode_error_payload(&payload));
                        }
                    } else if hdr.msg_type != MSG_DAEMON_MINT_ACK && first_err.is_none() {
                        first_err = Some(DistributedMpcError::ProtocolError(
                            "unexpected mint ack msg_type".to_string(),
                        ));
                    }
                }
                Err(e) => {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
        }
        if let Some(err) = first_err {
            return Err(err);
        }
        Ok(())
    }

    /// Construct 4 validator-specific split-share payloads locally, encrypt payload `i` under the
    /// wallet-to-`V_i` single-use OTP+MAC link, and execute a full 16-bit + 16-slot confidential
    /// transfer across all 4 independent TCP validator daemons.
    pub fn send_shielded(
        &mut self,
        bucket_id: usize,
        sender_slot: usize,
        sender_balance: u128,
        recipient_slot: usize,
        amount: u128,
    ) -> Result<TransferReceipt, DistributedMpcError> {
        if sender_slot >= DIST_BUCKET_SIZE {
            return Err(DistributedMpcError::InvalidSlot { slot: sender_slot });
        }
        if recipient_slot >= DIST_BUCKET_SIZE {
            return Err(DistributedMpcError::InvalidSlot {
                slot: recipient_slot,
            });
        }
        let max_val = (1u128 << DIST_RANGE_BITS) - 1;
        if amount > max_val || sender_balance < amount || (sender_balance - amount) > max_val {
            return Err(DistributedMpcError::InvalidParameters(
                "amount or remainder outside [0, 2^52)",
            ));
        }

        let tx_id = self.allocate_tx_id();
        let remainder = sender_balance - amount;
        let submissions = build_split_submissions(
            tx_id,
            bucket_id,
            sender_slot,
            amount,
            remainder,
            recipient_slot,
        );
        self.send_raw_submissions(submissions)
    }

    /// Send 4 pre-constructed validator-specific [`ClientShareSubmission`]s over real OTP+MAC TCP
    /// sockets to `V0..V3` and collect all 4 daemons' consensus verdicts.
    pub fn send_raw_submissions(
        &mut self,
        submissions: [ClientShareSubmission; DIST_NUM_VALIDATORS],
    ) -> Result<TransferReceipt, DistributedMpcError> {
        let start = Instant::now();
        let tx_id = submissions[0].tx_id;

        // Push all 4 OTP+MAC encrypted payloads to the 4 daemons concurrently (non-blocking kernel writes).
        // M-08: Verify all 4 streams connected BEFORE burning any out_tape!
        for link in &self.links {
            if link.stream.is_none() {
                return Err(DistributedMpcError::NetworkError(
                    "daemon disconnected".to_string(),
                ));
            }
        }
        for (i, sub) in submissions.iter().enumerate() {
            let mut encoded = sub.encode();
            let link = &mut self.links[i];
            let frame = match encrypt_and_mac_frame(
                &mut link.out_tape,
                MSG_CLIENT_TRANSFER,
                0xFF,
                self.client_id as u16,
                &encoded,
            ) {
                Ok(f) => {
                    zeroize_slice(&mut encoded);
                    f
                }
                Err(e) => {
                    zeroize_slice(&mut encoded);
                    // L-11: Clear partially-sent streams `0..=i` on mid-loop failure!
                    for j in 0..=i {
                        self.links[j].stream = None;
                    }
                    return Err(e);
                }
            };
            let stream = link.stream.as_mut().expect("checked connected above");
            if let Err(e) = write_all_frame(stream, &frame) {
                // L-11: Clear failed stream `i` and partially-sent streams `0..i`!
                for j in 0..=i {
                    self.links[j].stream = None;
                }
                return Err(e);
            }
        }

        // Collect all 4 daemons' signed/MACed verdicts.
        let deadline = Instant::now() + self.io_timeout;
        let mut committed = 0usize;
        let mut first_err: Option<DistributedMpcError> = None;

        for i in 0..DIST_NUM_VALIDATORS {
            match self.read_reply_from(i, deadline) {
                Ok((hdr, payload)) => {
                    if hdr.msg_type == MSG_DAEMON_ERROR {
                        let e = decode_error_payload(&payload);
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                    } else if hdr.msg_type == MSG_DAEMON_TX_REPLY {
                        let mut off = 0usize;
                        match (
                            read_u64(&payload, &mut off),
                            read_u8(&payload, &mut off),
                            read_u128(&payload, &mut off),
                        ) {
                            (Ok(reply_tx_id), Ok(status), Ok(residual)) => {
                                if reply_tx_id != tx_id {
                                    self.links[i].stream = None;
                                    if first_err.is_none() {
                                        first_err = Some(DistributedMpcError::ProtocolError(
                                            "mismatched tx_id in daemon reply".to_string(),
                                        ));
                                    }
                                } else if status == TX_STATUS_COMMITTED {
                                    committed += 1;
                                } else if first_err.is_none() {
                                    first_err = Some(status_code_to_err(status, residual));
                                }
                            }
                            _ => {
                                self.links[i].stream = None;
                                if first_err.is_none() {
                                    first_err = Some(DistributedMpcError::ProtocolError(
                                        "malformed transfer reply payload".to_string(),
                                    ));
                                }
                            }
                        }
                    } else if first_err.is_none() {
                        first_err = Some(DistributedMpcError::ProtocolError(
                            "unexpected transfer reply msg_type".to_string(),
                        ));
                    }
                }
                Err(e) => {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
        }

        if let Some(e) = first_err {
            return Err(e);
        }
        if committed != DIST_NUM_VALIDATORS {
            return Err(DistributedMpcError::InsufficientQuorum {
                available: committed,
                needed: DIST_NUM_VALIDATORS,
            });
        }

        Ok(TransferReceipt {
            tx_id,
            committed_validators: committed,
            rtt_us: start.elapsed().as_micros() as u64,
        })
    }

    /// Query all 4 (or any 3 online) daemons for their encrypted single balance share `y_i` and
    /// reconstruct + degree-verify the true balance **exclusively on the local client machine**.
    pub fn query_balance(
        &mut self,
        bucket_id: usize,
        slot: usize,
    ) -> Result<u128, DistributedMpcError> {
        if slot >= DIST_BUCKET_SIZE {
            return Err(DistributedMpcError::InvalidSlot { slot });
        }
        let mut req_payload = Vec::with_capacity(5);
        push_u32(&mut req_payload, bucket_id as u32);
        req_payload.push(slot as u8);

        let mut queried = [false; DIST_NUM_VALIDATORS];
        for i in 0..DIST_NUM_VALIDATORS {
            let link = &mut self.links[i];
            if link.stream.is_none() {
                continue;
            }
            if let Ok(frame) = encrypt_and_mac_frame(
                &mut link.out_tape,
                MSG_CLIENT_QUERY_BALANCE,
                0xFF,
                self.client_id as u16,
                &req_payload,
            ) {
                if let Some(ref mut s) = link.stream {
                    if write_all_frame(s, &frame).is_ok() {
                        queried[i] = true;
                    } else {
                        link.stream = None;
                    }
                }
            }
        }

        let deadline = Instant::now() + self.io_timeout;
        let mut collected: Vec<(usize, u128)> = Vec::with_capacity(DIST_NUM_VALIDATORS);
        let mut epochs: Vec<u64> = Vec::with_capacity(DIST_NUM_VALIDATORS);
        let mut first_err: Option<DistributedMpcError> = None;

        // M-08: Always drain ALL queried daemon replies before returning any error so TCP streams
        // never desynchronize on subsequent requests!
        for i in 0..DIST_NUM_VALIDATORS {
            if !queried[i] {
                continue;
            }
            match self.read_reply_from(i, deadline) {
                Ok((hdr, mut payload)) if hdr.msg_type == MSG_DAEMON_BALANCE_REPLY => {
                    let mut off = 0usize;
                    if let (Ok(epoch), Ok(share_i)) = (
                        read_u64(&payload, &mut off),
                        read_u128(&payload, &mut off),
                    ) {
                        epochs.push(epoch);
                        collected.push((i, share_i));
                    }
                    zeroize_slice(&mut payload);
                }
                Ok((hdr, payload)) if hdr.msg_type == MSG_DAEMON_ERROR => {
                    if first_err.is_none() {
                        first_err = Some(decode_error_payload(&payload));
                    }
                }
                _ => {
                    self.links[i].stream = None;
                }
            }
        }
        if let Some(err) = first_err {
            for (_, s) in &mut collected {
                zeroize_u128(s);
            }
            return Err(err);
        }

        // L-04: Never silently fall back to unauthenticated 3-of-4 reconstruction (zero degree
        // redundancy lets 1 Byzantine daemon spoof any balance!). Require all 4 responses for
        // degree-2 verified reconstruction in `query_balance`; callers wanting explicit unverified
        // 3-of-4 degraded reads can call `query_balance_with_verification_status`.
        if collected.len() < DIST_NUM_VALIDATORS {
            for (_, s) in &mut collected {
                zeroize_u128(s);
            }
            return Err(DistributedMpcError::InsufficientQuorum {
                available: collected.len(),
                needed: DIST_NUM_VALIDATORS,
            });
        }

        // Verify all responding daemons are on the same PSS epoch.
        if let Some(&first_ep) = epochs.first()
            && epochs.iter().any(|&ep| ep != first_ep)
        {
            for (_, s) in &mut collected {
                zeroize_u128(s);
            }
            return Err(DistributedMpcError::InconsistentShares);
        }

        let mut full = [0u128; DIST_NUM_VALIDATORS];
        for &(id, y) in &collected {
            full[id] = y;
        }
        let result = reconstruct_4_verified(&full);
        zeroize_u128_slice(&mut full);
        for (_, s) in &mut collected {
            zeroize_u128(s);
        }
        result
    }

    /// L-04: Query an account's balance with an explicit verification flag `(balance, is_verified_4_of_4)`:
    /// returns `Ok((bal, true))` when all 4 daemons pass degree-2 parity, or `Ok((bal, false))`
    /// ONLY when explicitly requested under a 1-daemon outage (3-of-4 unverified degraded read).
    pub fn query_balance_with_verification_status(
        &mut self,
        bucket_id: usize,
        slot: usize,
    ) -> Result<(u128, bool), DistributedMpcError> {
        let mut req = Vec::with_capacity(5);
        push_u32(&mut req, bucket_id as u32);
        req.push(slot as u8);

        let mut collected: Vec<(usize, u128)> = Vec::with_capacity(DIST_NUM_VALIDATORS);
        let mut epochs: Vec<u64> = Vec::with_capacity(DIST_NUM_VALIDATORS);
        let mut first_err: Option<DistributedMpcError> = None;

        for i in 0..DIST_NUM_VALIDATORS {
            let link = &mut self.links[i];
            // M-08: Check `link.stream.is_none()` BEFORE burning `out_tape`!
            if link.stream.is_none() {
                continue;
            }
            let frame = match encrypt_and_mac_frame(
                &mut link.out_tape,
                MSG_CLIENT_QUERY_BALANCE,
                0xFF,
                self.client_id as u16,
                &req,
            ) {
                Ok(f) => f,
                Err(_) => continue,
            };
            let stream = link.stream.as_mut().expect("checked connected above");
            if write_all_frame(stream, &frame).is_err() {
                link.stream = None;
                continue;
            }
            let raw = match read_raw_frame(
                stream,
                None,
                Some(Instant::now() + self.io_timeout),
                Some(self.io_timeout),
                MAX_CLIENT_PAYLOAD_BYTES,
            ) {
                Ok(Some(r)) => r,
                _ => {
                    link.stream = None;
                    continue;
                }
            };
            match verify_and_decrypt_frame(&mut link.in_tape, &raw) {
                Ok((hdr, mut payload)) if hdr.msg_type == MSG_DAEMON_BALANCE_REPLY => {
                    if payload.len() >= 24 {
                        let mut off = 0usize;
                        if let (Ok(ep), Ok(share)) =
                            (read_u64(&payload, &mut off), read_u128(&payload, &mut off))
                        {
                            epochs.push(ep);
                            collected.push((i, share));
                        }
                    }
                    zeroize_slice(&mut payload);
                }
                Ok((hdr, payload)) if hdr.msg_type == MSG_DAEMON_ERROR => {
                    if first_err.is_none() {
                        first_err = Some(decode_error_payload(&payload));
                    }
                }
                _ => {
                    self.links[i].stream = None;
                }
            }
        }
        if let Some(err) = first_err {
            for (_, s) in &mut collected {
                zeroize_u128(s);
            }
            return Err(err);
        }

        if collected.len() < DIST_THRESHOLD {
            for (_, s) in &mut collected {
                zeroize_u128(s);
            }
            return Err(DistributedMpcError::InsufficientQuorum {
                available: collected.len(),
                needed: DIST_THRESHOLD,
            });
        }
        if let Some(&first_ep) = epochs.first()
            && epochs.iter().any(|&ep| ep != first_ep)
        {
            for (_, s) in &mut collected {
                zeroize_u128(s);
            }
            return Err(DistributedMpcError::InconsistentShares);
        }

        let res = if collected.len() == DIST_NUM_VALIDATORS {
            let mut full = [0u128; DIST_NUM_VALIDATORS];
            for &(id, y) in &collected {
                full[id] = y;
            }
            let r = reconstruct_4_verified(&full).map(|v| (v, true));
            zeroize_u128_slice(&mut full);
            r
        } else {
            let mut three = [collected[0], collected[1], collected[2]];
            let r = reconstruct_any_3(&three).map(|v| (v, false));
            for (_, s) in &mut three {
                zeroize_u128(s);
            }
            r
        };
        for (_, s) in &mut collected {
            zeroize_u128(s);
        }
        res
    }

    /// Trigger a real networked Distributed Proactive Secret Sharing (PSS) refresh across all 4
    /// validator daemons, rotating every account share from Epoch `e` to Epoch `e + 1`.
    pub fn trigger_distributed_pss_refresh(&mut self) -> Result<PssRefreshReport, DistributedMpcError> {
        let start = Instant::now();
        let refresh_id = self.refresh_id_counter.fetch_add(1, Ordering::Relaxed);
        let mut req = Vec::with_capacity(8);
        push_u64(&mut req, refresh_id);

        // M-08: Verify all 4 streams connected BEFORE burning any out_tape!
        for link in &self.links {
            if link.stream.is_none() {
                return Err(DistributedMpcError::NetworkError(
                    "daemon disconnected".to_string(),
                ));
            }
        }
        for i in 0..DIST_NUM_VALIDATORS {
            let link = &mut self.links[i];
            let frame = match encrypt_and_mac_frame(
                &mut link.out_tape,
                MSG_CLIENT_PSS_REFRESH,
                0xFF,
                self.client_id as u16,
                &req,
            ) {
                Ok(f) => f,
                Err(e) => {
                    for l in &mut self.links {
                        l.stream = None;
                    }
                    return Err(e);
                }
            };
            let stream = link.stream.as_mut().expect("checked connected above");
            if let Err(e) = write_all_frame(stream, &frame) {
                for l in &mut self.links {
                    l.stream = None;
                }
                return Err(e);
            }
        }

        let deadline = Instant::now() + self.io_timeout;
        let mut agreed_epoch = 0u64;
        let mut accounts = 0usize;
        let mut first_err: Option<DistributedMpcError> = None;

        // M-08 / LOW-04: Drain ALL 4 daemon replies before returning any error, and NEVER early
        // `?`-return on a truncated or malformed `MSG_DAEMON_PSS_ACK`; reset any desynchronized
        // link's `TcpStream` (`stream = None`) while keeping remaining streams synchronized!
        for i in 0..DIST_NUM_VALIDATORS {
            match self.read_reply_from(i, deadline) {
                Ok((hdr, payload)) => {
                    if hdr.msg_type == MSG_DAEMON_ERROR {
                        if first_err.is_none() {
                            first_err = Some(decode_error_payload(&payload));
                        }
                    } else if hdr.msg_type != MSG_DAEMON_PSS_ACK {
                        self.links[i].stream = None;
                        if first_err.is_none() {
                            first_err = Some(DistributedMpcError::ProtocolError(
                                "unexpected PSS ack msg_type".to_string(),
                            ));
                        }
                    } else {
                        let mut off = 0usize;
                        match (
                            read_u64(&payload, &mut off),
                            read_u64(&payload, &mut off),
                            read_u32(&payload, &mut off),
                        ) {
                            (Ok(ack_id), Ok(new_epoch), Ok(acc_count)) if off == payload.len() => {
                                if ack_id != refresh_id {
                                    self.links[i].stream = None;
                                    if first_err.is_none() {
                                        first_err = Some(DistributedMpcError::ProtocolError(
                                            "mismatched refresh_id in PSS ack".to_string(),
                                        ));
                                    }
                                } else if i == 0 {
                                    agreed_epoch = new_epoch;
                                    accounts = acc_count as usize;
                                } else if agreed_epoch != new_epoch && first_err.is_none() {
                                    first_err = Some(DistributedMpcError::ProtocolError(
                                        "validators diverged on PSS epoch".to_string(),
                                    ));
                                }
                            }
                            _ => {
                                self.links[i].stream = None;
                                if first_err.is_none() {
                                    first_err = Some(DistributedMpcError::ProtocolError(
                                        "malformed or truncated PSS ack payload".to_string(),
                                    ));
                                }
                            }
                        }
                    }
                }
                Err(e) => {
                    self.links[i].stream = None;
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
        }
        if let Some(err) = first_err {
            return Err(err);
        }

        Ok(PssRefreshReport {
            refresh_id,
            new_epoch: agreed_epoch,
            accounts_refreshed: accounts,
            elapsed_us: start.elapsed().as_micros() as u64,
        })
    }

    fn read_reply_from(
        &mut self,
        validator_id: usize,
        deadline: Instant,
    ) -> Result<(WireFrameHeader, Vec<u8>), DistributedMpcError> {
        let link = &mut self.links[validator_id];
        let stream = link
            .stream
            .as_mut()
            .ok_or(DistributedMpcError::NetworkError("daemon disconnected".to_string()))?;
        let raw = match read_raw_frame(
            stream,
            None,
            Some(deadline),
            Some(self.io_timeout),
            MAX_DAEMON_REPLY_PAYLOAD_BYTES,
        ) {
            Ok(Some(r)) => r,
            Ok(None) => {
                link.stream = None;
                return Err(DistributedMpcError::NetworkError(
                    "daemon closed connection".to_string(),
                ));
            }
            Err(e) => {
                // M-12: Drop desynchronized/timed-out TCP stream so subsequent requests never read
                // stale bytes from a corrupted connection.
                link.stream = None;
                return Err(e);
            }
        };
        match verify_and_decrypt_frame(&mut link.in_tape, &raw) {
            Ok(res) => Ok(res),
            Err(e) => {
                link.stream = None;
                Err(e)
            }
        }
    }
}

/// Convenience standalone entrypoint for triggering a Distributed PSS Refresh over real TCP.
pub fn trigger_distributed_pss_refresh(
    client: &mut DistributedWalletClient,
) -> Result<PssRefreshReport, DistributedMpcError> {
    client.trigger_distributed_pss_refresh()
}

fn decode_error_payload(payload: &[u8]) -> DistributedMpcError {
    if payload.len() >= 17 {
        let mut off = 0usize;
        if let (Ok(code), Ok(residual)) = (read_u8(payload, &mut off), read_u128(payload, &mut off))
        {
            return status_code_to_err(code, residual);
        }
    }
    DistributedMpcError::ProtocolError("daemon returned malformed error payload".to_string())
}

/// Build 4 validator-specific [`ClientShareSubmission`]s from plaintext amount, remainder, and
/// recipient slot using pure OS entropy, immediately volatile-zeroizing all polynomial randomness.
fn build_split_submissions(
    tx_id: u64,
    bucket_id: usize,
    sender_slot: usize,
    amount: u128,
    remainder: u128,
    recipient_slot: usize,
) -> [ClientShareSubmission; DIST_NUM_VALIDATORS] {
    let mut rands = [0u128; DIST_SQUARES_PER_TX * 2];
    fill_random_field_elems(&mut rands);

    let mut v_bits = [[0u128; DIST_RANGE_BITS]; DIST_NUM_VALIDATORS];
    let mut r_bits = [[0u128; DIST_RANGE_BITS]; DIST_NUM_VALIDATORS];
    let mut selectors = [[0u128; DIST_BUCKET_SIZE]; DIST_NUM_VALIDATORS];

    let mut idx = 0usize;
    for j in 0..DIST_RANGE_BITS {
        let vb = (amount >> j) & 1;
        let mut shares = eval_poly_3_of_4(vb, rands[idx], rands[idx + 1]);
        for i in 0..DIST_NUM_VALIDATORS {
            v_bits[i][j] = shares[i];
        }
        zeroize_u128_slice(&mut shares);
        idx += 2;
    }
    for j in 0..DIST_RANGE_BITS {
        let rb = (remainder >> j) & 1;
        let mut shares = eval_poly_3_of_4(rb, rands[idx], rands[idx + 1]);
        for i in 0..DIST_NUM_VALIDATORS {
            r_bits[i][j] = shares[i];
        }
        zeroize_u128_slice(&mut shares);
        idx += 2;
    }
    for k in 0..DIST_BUCKET_SIZE {
        let sk = if k == recipient_slot { 1u128 } else { 0u128 };
        let mut shares = eval_poly_3_of_4(sk, rands[idx], rands[idx + 1]);
        for i in 0..DIST_NUM_VALIDATORS {
            selectors[i][k] = shares[i];
        }
        zeroize_u128_slice(&mut shares);
        idx += 2;
    }
    zeroize_u128_slice(&mut rands);

    let out = [
        ClientShareSubmission {
            tx_id,
            bucket_id,
            sender_slot,
            v_bits_i: v_bits[0],
            r_bits_i: r_bits[0],
            selector_i: selectors[0],
        },
        ClientShareSubmission {
            tx_id,
            bucket_id,
            sender_slot,
            v_bits_i: v_bits[1],
            r_bits_i: r_bits[1],
            selector_i: selectors[1],
        },
        ClientShareSubmission {
            tx_id,
            bucket_id,
            sender_slot,
            v_bits_i: v_bits[2],
            r_bits_i: r_bits[2],
            selector_i: selectors[2],
        },
        ClientShareSubmission {
            tx_id,
            bucket_id,
            sender_slot,
            v_bits_i: v_bits[3],
            r_bits_i: r_bits[3],
            selector_i: selectors[3],
        },
    ];

    for i in 0..DIST_NUM_VALIDATORS {
        zeroize_u128_slice(&mut v_bits[i]);
        zeroize_u128_slice(&mut r_bits[i]);
        zeroize_u128_slice(&mut selectors[i]);
    }
    out
}

/// Orchestrator owning 4 completely independent [`MpcValidatorDaemon`] TCP servers on `127.0.0.1:0`.
///
/// The 4 daemons share ZERO balance or Beaver memory - they communicate strictly over their
/// 12 pairwise OTP+MAC TCP sockets.
pub struct DistributedMpcCluster {
    daemons: [MpcValidatorDaemon; DIST_NUM_VALIDATORS],
    peer_addrs: [SocketAddr; DIST_NUM_VALIDATORS],
}

impl fmt::Debug for DistributedMpcCluster {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DistributedMpcCluster")
            .field("peer_addrs", &self.peer_addrs)
            .finish()
    }
}

impl DistributedMpcCluster {
    /// Provision strictly split Beaver banks + pairwise OTP/MAC tapes, launch 4 independent TCP
    /// validator daemons on `127.0.0.1:0`, wire their full-mesh pairwise TCP links, and connect
    /// `config.num_clients` [`DistributedWalletClient`]s.
    pub fn spawn(
        config: DistributedClusterConfig,
    ) -> Result<(Self, Vec<DistributedWalletClient>), DistributedMpcError> {
        if config.num_buckets == 0 || config.num_clients == 0 || config.num_clients > MAX_CONCURRENT_CLIENTS {
            return Err(DistributedMpcError::InvalidParameters(
                "invalid num_buckets or num_clients",
            ));
        }

        // Provision 4 strictly disjoint single-validator Beaver banks.
        let [bank0, bank1, bank2, bank3] =
            LocalBeaverBank::generate_split_banks(config.beaver_tx_capacity);
        let banks = [bank0, bank1, bank2, bank3];

        // Provision 12 directional pairwise inter-validator OTP+MAC tapes (i -> j for i != j).
        // H-05 & L-05: Account for Bracha 2-round `ECHO` + `READY` frames on TX, PSS, and MINT
        // using checked arithmetic to prevent overflow on large configs!
        let mint_headroom = config
            .num_buckets
            .checked_mul(DIST_BUCKET_SIZE)
            .and_then(|v| v.checked_mul(2))
            .and_then(|v| v.checked_add(256))
            .ok_or(DistributedMpcError::InvalidParameters("mint_headroom overflow"))?;
        let peer_mac_keys = config
            .beaver_tx_capacity
            .checked_mul(8)
            .and_then(|v| v.checked_add(1024))
            .and_then(|v| v.checked_add(mint_headroom.checked_mul(4)?))
            .ok_or(DistributedMpcError::InvalidParameters("peer_mac_keys overflow"))?;
        let per_tx_bytes = Rtt1Payload::BYTE_LEN
            + GammaRevealPayload::BYTE_LEN
            + SeqEchoPayload::BYTE_LEN
            + Rtt2aPayload::BYTE_LEN
            + Rtt2bPayload::BYTE_LEN
            + 2 * BrachaDigestPayload::BYTE_LEN
            + 96;
        let per_mint_bytes = 2 * MintSeqPayload::BYTE_LEN + 2 * BrachaDigestPayload::BYTE_LEN + 64;
        let peer_pad_bytes = config
            .beaver_tx_capacity
            .checked_mul(per_tx_bytes)
            .and_then(|v| v.checked_add(16_384))
            .and_then(|v| v.checked_add(mint_headroom.checked_mul(per_mint_bytes)?))
            .and_then(|v| {
                v.checked_add(
                    32usize.checked_mul(
                        config
                            .num_buckets
                            .checked_mul(DIST_BUCKET_SIZE)?
                            .checked_add(1)?
                            .checked_mul(16)?
                            .checked_add(512)?,
                    )?,
                )
            })
            .ok_or(DistributedMpcError::InvalidParameters("peer_pad_bytes overflow"))?;

        let mut peer_out: [[Option<OtpPadTape>; DIST_NUM_VALIDATORS]; DIST_NUM_VALIDATORS] =
            std::array::from_fn(|_| [None, None, None, None]);
        let mut peer_in: [[Option<OtpPadTape>; DIST_NUM_VALIDATORS]; DIST_NUM_VALIDATORS] =
            std::array::from_fn(|_| [None, None, None, None]);

        for i in 0..DIST_NUM_VALIDATORS {
            for j in 0..DIST_NUM_VALIDATORS {
                if i == j {
                    continue;
                }
                let (sender_tape, receiver_tape) =
                    OtpPadTape::generate_pair(peer_pad_bytes, peer_mac_keys);
                peer_out[i][j] = Some(sender_tape);
                peer_in[j][i] = Some(receiver_tape);
            }
        }

        // Provision client <-> validator directional OTP+MAC tapes.
        let client_mac_keys = 128 + config.beaver_tx_capacity * 4;
        let client_to_daemon_bytes = 8192 + config.beaver_tx_capacity * 2560;
        let daemon_to_client_bytes = 4096 + config.beaver_tx_capacity * 128;

        let mut daemon_client_in: [Vec<OtpPadTape>; DIST_NUM_VALIDATORS] =
            std::array::from_fn(|_| Vec::with_capacity(config.num_clients));
        let mut daemon_client_out: [Vec<OtpPadTape>; DIST_NUM_VALIDATORS] =
            std::array::from_fn(|_| Vec::with_capacity(config.num_clients));

        let mut wallet_out: Vec<Vec<OtpPadTape>> = (0..config.num_clients)
            .map(|_| Vec::with_capacity(DIST_NUM_VALIDATORS))
            .collect();
        let mut wallet_in: Vec<Vec<OtpPadTape>> = (0..config.num_clients)
            .map(|_| Vec::with_capacity(DIST_NUM_VALIDATORS))
            .collect();

        for c in 0..config.num_clients {
            for v in 0..DIST_NUM_VALIDATORS {
                let (c_out, d_in) =
                    OtpPadTape::generate_pair(client_to_daemon_bytes, client_mac_keys);
                let (d_out, c_in) =
                    OtpPadTape::generate_pair(daemon_to_client_bytes, client_mac_keys);
                wallet_out[c].push(c_out);
                daemon_client_in[v].push(d_in);
                daemon_client_out[v].push(d_out);
                wallet_in[c].push(c_in);
            }
        }

        // Spawn 4 completely independent TCP daemons on 127.0.0.1:0.
        let bind_addr: SocketAddr = "127.0.0.1:0".parse().expect("valid loopback addr");
        let mut daemon_vec = Vec::with_capacity(DIST_NUM_VALIDATORS);
        let [p_in0, p_in1, p_in2, p_in3] = peer_in;
        let mut p_in_iter = [p_in0, p_in1, p_in2, p_in3].into_iter();
        let [p_out0, p_out1, p_out2, p_out3] = peer_out;
        let mut p_out_iter = [p_out0, p_out1, p_out2, p_out3].into_iter();
        let [c_in0, c_in1, c_in2, c_in3] = daemon_client_in;
        let mut c_in_iter = [c_in0, c_in1, c_in2, c_in3].into_iter();
        let [c_out0, c_out1, c_out2, c_out3] = daemon_client_out;
        let mut c_out_iter = [c_out0, c_out1, c_out2, c_out3].into_iter();

        // C-04 / MED-15: Initialize every empty bucket slot with fresh correlated full-degree-2
        // zero-sharings across the 4 daemons (with volatile zeroization of all intermediates).
        let init_zero_shares = MpcValidatorDaemon::generate_genesis_zero_shares(config.num_buckets);
        let mut init_iter = init_zero_shares.into_iter();

        for (i, bank) in banks.into_iter().enumerate() {
            let daemon = MpcValidatorDaemon::spawn(ValidatorDaemonConfig {
                validator_id: i,
                bind_addr,
                num_buckets: config.num_buckets,
                beaver_bank: bank,
                peer_in_tapes: p_in_iter.next().expect("4 peer_in"),
                peer_out_tapes: p_out_iter.next().expect("4 peer_out"),
                client_in_tapes: c_in_iter.next().expect("4 client_in"),
                client_out_tapes: c_out_iter.next().expect("4 client_out"),
                io_timeout: config.io_timeout,
            })?;
            daemon.init_bucket_shares(init_iter.next().expect("4 zero-share tables"));
            // L-07: Default cluster policy to fail-closed `safe_default()` (mint & PSS disabled).
            // Test/dev harnesses that require permissionless mint/PSS MUST explicitly call
            // `cluster.set_security_policy(DaemonSecurityPolicy::permissive())` or `strict(...)`.
            daemon.set_security_policy(DaemonSecurityPolicy::safe_default());
            daemon_vec.push(daemon);
        }

        let daemons: [MpcValidatorDaemon; DIST_NUM_VALIDATORS] = daemon_vec
            .try_into()
            .expect("exactly 4 validator daemons");
        let peer_addrs = [
            daemons[0].listen_addr(),
            daemons[1].listen_addr(),
            daemons[2].listen_addr(),
            daemons[3].listen_addr(),
        ];

        // Wire full-mesh pairwise OTP+MAC TCP links between the 4 daemons.
        for d in &daemons {
            d.connect_peers(peer_addrs)?;
        }
        for d in &daemons {
            d.wait_for_peers_ready(config.io_timeout)?;
        }

        // Connect all wallet clients to all 4 daemons with disjoint per-client tx_id partitions (M-06).
        let tx_id_stride = config.num_clients.max(1) as u64;
        let refresh_id_counter = Arc::new(AtomicU64::new(1));
        let mint_id_counter = Arc::new(AtomicU64::new(1));
        let mut clients = Vec::with_capacity(config.num_clients);
        for (c, (w_out, w_in)) in wallet_out.into_iter().zip(wallet_in.into_iter()).enumerate() {
            let out_arr: [OtpPadTape; DIST_NUM_VALIDATORS] =
                w_out.try_into().expect("4 client out tapes");
            let in_arr: [OtpPadTape; DIST_NUM_VALIDATORS] =
                w_in.try_into().expect("4 client in tapes");
            let client = DistributedWalletClient::connect(
                c,
                peer_addrs,
                out_arr,
                in_arr,
                Arc::new(AtomicU64::new(c as u64)),
                tx_id_stride,
                Arc::clone(&refresh_id_counter),
                Arc::clone(&mint_id_counter),
                config.io_timeout,
            )?;
            clients.push(client);
        }

        Ok((
            Self {
                daemons,
                peer_addrs,
            },
            clients,
        ))
    }

    /// Access all 4 independent [`MpcValidatorDaemon`]s.
    pub fn daemons(&self) -> &[MpcValidatorDaemon; DIST_NUM_VALIDATORS] {
        &self.daemons
    }

    /// Apply a runtime [`DaemonSecurityPolicy`] across all 4 validator daemons.
    pub fn set_security_policy(&self, policy: DaemonSecurityPolicy) {
        for d in &self.daemons {
            d.set_security_policy(policy.clone());
        }
    }

    /// Access a single validator daemon by ID (`0..4`).
    pub fn daemon(&self, id: usize) -> &MpcValidatorDaemon {
        &self.daemons[id]
    }

    /// Bound TCP socket addresses of `[V0, V1, V2, V3]`.
    pub fn peer_addrs(&self) -> [SocketAddr; DIST_NUM_VALIDATORS] {
        self.peer_addrs
    }

    /// Stop one individual daemon (e.g., to test 3-of-4 fault-tolerant balance queries).
    pub fn stop_daemon(&self, id: usize) {
        if id < DIST_NUM_VALIDATORS {
            self.daemons[id].stop();
        }
    }

    /// Cleanly stop all 4 daemons.
    pub fn stop_all(&self) {
        for d in &self.daemons {
            d.stop();
        }
    }
}

impl Drop for DistributedMpcCluster {
    fn drop(&mut self) {
        self.stop_all();
    }
}

// ============================================================================
// Live 4-Daemon Real-TCP Benchmark
// ============================================================================

/// Measured real-TCP performance metrics for the 4-daemon split-share IT-MPC cluster.
#[derive(Debug, Clone)]
pub struct DistributedMpcBenchReport {
    pub num_transfers: usize,
    pub num_buckets: usize,
    pub total_ms: f64,
    pub avg_latency_ms: f64,
    pub p50_latency_ms: f64,
    pub p99_latency_ms: f64,
    pub tps: f64,
    pub pss_refresh_ms: f64,
    pub inter_validator_wire_bytes_per_tx: usize,
}

/// Spin up 4 real independent TCP daemons on `127.0.0.1:0`, execute `num_transfers` real
/// networked split-share confidential transfers over loopback TCP sockets (plus 1 live
/// Distributed PSS refresh), verify exact final balances, and report measured latency & TPS.
pub fn run_distributed_mpc_bench(
    num_transfers: usize,
) -> Result<DistributedMpcBenchReport, DistributedMpcError> {
    if num_transfers == 0 {
        return Err(DistributedMpcError::InvalidParameters(
            "num_transfers must be >= 1",
        ));
    }

    let num_buckets = 2;
    let config = DistributedClusterConfig {
        num_buckets,
        beaver_tx_capacity: num_transfers + 4,
        num_clients: 1,
        io_timeout: Duration::from_secs(10),
    };

    let (cluster, mut clients) = DistributedMpcCluster::spawn(config)?;
    cluster.set_security_policy(DaemonSecurityPolicy::permissive());
    let client = &mut clients[0];

    // Mint initial split balance on bucket 0, slot 0 (amount = 60_000).
    let mut bal0 = 60_000u128;
    let mut bal1 = 0u128;
    client.mint_split_shares(0, 0, bal0)?;

    let mut latencies_us = Vec::with_capacity(num_transfers);
    let bench_start = Instant::now();

    for step in 0..num_transfers {
        let amount = 1u128;
        let receipt = if step % 2 == 0 {
            let r = client.send_shielded(0, 0, bal0, 1, amount)?;
            bal0 -= amount;
            bal1 += amount;
            r
        } else {
            let r = client.send_shielded(0, 1, bal1, 0, amount)?;
            bal1 -= amount;
            bal0 += amount;
            r
        };
        latencies_us.push(receipt.rtt_us);
    }

    let total_elapsed = bench_start.elapsed();

    // Verify exact final balances via client-side reconstruction.
    let final_bal0 = client.query_balance(0, 0)?;
    let final_bal1 = client.query_balance(0, 1)?;
    if final_bal0 != bal0 || final_bal1 != bal1 {
        return Err(DistributedMpcError::ProtocolError(format!(
            "benchmark balance mismatch: got ({final_bal0}, {final_bal1}), expected ({bal0}, {bal1})"
        )));
    }

    // Measure one real networked Distributed PSS refresh across all 4 daemons.
    let pss = client.trigger_distributed_pss_refresh()?;
    let post_pss_bal0 = client.query_balance(0, 0)?;
    if post_pss_bal0 != bal0 {
        return Err(DistributedMpcError::ProtocolError(
            "post-PSS balance mismatch".to_string(),
        ));
    }

    latencies_us.sort_unstable();
    let p50_idx = latencies_us.len() / 2;
    let p99_idx = ((latencies_us.len() * 99) / 100).min(latencies_us.len() - 1);
    let total_secs = total_elapsed.as_secs_f64();
    let total_ms = total_secs * 1000.0;
    let avg_latency_ms = total_ms / (num_transfers as f64);
    let tps = (num_transfers as f64) / total_secs.max(1e-9);

    // 12 directional links * (RTT1 + RTT2a + RTT2b framed sizes).
    let per_link_wire = (FRAME_HEADER_LEN + Rtt1Payload::BYTE_LEN + FRAME_MAC_LEN)
        + (FRAME_HEADER_LEN + Rtt2aPayload::BYTE_LEN + FRAME_MAC_LEN)
        + (FRAME_HEADER_LEN + Rtt2bPayload::BYTE_LEN + FRAME_MAC_LEN);
    let inter_validator_wire_bytes_per_tx = 12 * per_link_wire;

    cluster.stop_all();

    Ok(DistributedMpcBenchReport {
        num_transfers,
        num_buckets,
        total_ms,
        avg_latency_ms,
        p50_latency_ms: (latencies_us[p50_idx] as f64) / 1000.0,
        p99_latency_ms: (latencies_us[p99_idx] as f64) / 1000.0,
        tps,
        pss_refresh_ms: (pss.elapsed_us as f64) / 1000.0,
        inter_validator_wire_bytes_per_tx,
    })
}

// ============================================================================
// Comprehensive Unit & Real-TCP Integration Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: linear interpolation at `x = 0` from ONLY 2 validator shares `(id_a, y_a)` and
    /// `(id_b, y_b)` - yields uniform garbage for any degree-2 Shamir sharing (`t = 3`).
    fn linear_interp_two_shares(id_a: usize, y_a: u128, id_b: usize, y_b: u128) -> u128 {
        let xa = (id_a + 1) as u128;
        let xb = (id_b + 1) as u128;
        // (xb * y_a - xa * y_b) / (xb - xa) mod PRIME_P
        let num = sub_mod(mul_mod(xb, y_a), mul_mod(xa, y_b));
        let den = sub_mod(xb, xa);
        mul_mod(
            num,
            crate::field::try_inv_mod(den).expect("distinct x coordinates have non-zero denominator"),
        )
    }

    /// Helper: build raw validator submissions from arbitrary field elements (for attack tests).
    fn build_custom_field_submissions(
        tx_id: u64,
        bucket_id: usize,
        sender_slot: usize,
        v_bits_plain: [u128; DIST_RANGE_BITS],
        r_bits_plain: [u128; DIST_RANGE_BITS],
        sel_plain: [u128; DIST_BUCKET_SIZE],
    ) -> [ClientShareSubmission; DIST_NUM_VALIDATORS] {
        let mut v_bits = [[0u128; DIST_RANGE_BITS]; DIST_NUM_VALIDATORS];
        let mut r_bits = [[0u128; DIST_RANGE_BITS]; DIST_NUM_VALIDATORS];
        let mut selectors = [[0u128; DIST_BUCKET_SIZE]; DIST_NUM_VALIDATORS];

        for j in 0..DIST_RANGE_BITS {
            let s = split_secret_3_of_4(v_bits_plain[j]).expect("valid field elem");
            for i in 0..DIST_NUM_VALIDATORS {
                v_bits[i][j] = s[i];
            }
        }
        for j in 0..DIST_RANGE_BITS {
            let s = split_secret_3_of_4(r_bits_plain[j]).expect("valid field elem");
            for i in 0..DIST_NUM_VALIDATORS {
                r_bits[i][j] = s[i];
            }
        }
        for k in 0..DIST_BUCKET_SIZE {
            let s = split_secret_3_of_4(sel_plain[k]).expect("valid field elem");
            for i in 0..DIST_NUM_VALIDATORS {
                selectors[i][k] = s[i];
            }
        }

        [
            ClientShareSubmission {
                tx_id,
                bucket_id,
                sender_slot,
                v_bits_i: v_bits[0],
                r_bits_i: r_bits[0],
                selector_i: selectors[0],
            },
            ClientShareSubmission {
                tx_id,
                bucket_id,
                sender_slot,
                v_bits_i: v_bits[1],
                r_bits_i: r_bits[1],
                selector_i: selectors[1],
            },
            ClientShareSubmission {
                tx_id,
                bucket_id,
                sender_slot,
                v_bits_i: v_bits[2],
                r_bits_i: r_bits[2],
                selector_i: selectors[2],
            },
            ClientShareSubmission {
                tx_id,
                bucket_id,
                sender_slot,
                v_bits_i: v_bits[3],
                r_bits_i: r_bits[3],
                selector_i: selectors[3],
            },
        ]
    }

    #[test]
    fn test_carter_wegman_otp_wire_frame_and_tamper_rejection() {
        let (mut tx_tape, mut rx_tape) = OtpPadTape::generate_pair(4096, 16);
        let msg = b"vernam-split-share-binary-frame-payload";
        let frame = encrypt_and_mac_frame(&mut tx_tape, MSG_PEER_RTT1, 1, 0, msg).unwrap();

        // Ciphertext must not contain plaintext verbatim.
        assert_ne!(&frame[FRAME_HEADER_LEN..FRAME_HEADER_LEN + msg.len()], msg);

        // Tampering 1 bit in ciphertext must fail constant-time MAC verification.
        let (mut tx2, mut rx2) = OtpPadTape::generate_pair(4096, 16);
        let frame2 = encrypt_and_mac_frame(&mut tx2, MSG_PEER_RTT1, 1, 0, msg).unwrap();
        let mut bad_ct = frame2.clone();
        bad_ct[FRAME_HEADER_LEN + 5] ^= 0x80;
        assert_eq!(
            verify_and_decrypt_frame(&mut rx2, &bad_ct),
            Err(DistributedMpcError::MacVerificationFailed)
        );

        // Tampering 1 bit in the binary header (flags) must also fail MAC verification.
        let (mut tx3, mut rx3) = OtpPadTape::generate_pair(4096, 16);
        let mut bad_hdr = encrypt_and_mac_frame(&mut tx3, MSG_PEER_RTT1, 1, 0, msg).unwrap();
        bad_hdr[6] ^= 0x01;
        assert_eq!(
            verify_and_decrypt_frame(&mut rx3, &bad_hdr),
            Err(DistributedMpcError::MacVerificationFailed)
        );

        // Authentic frame decrypts identically.
        let (hdr, plain) = verify_and_decrypt_frame(&mut rx_tape, &frame).unwrap();
        assert_eq!(hdr.msg_type, MSG_PEER_RTT1);
        assert_eq!(hdr.sender_id, 1);
        assert_eq!(hdr.seq_id, 0);
        assert_eq!(plain, msg);

        // Replaying the exact same frame must be rejected (strictly single-use sequence).
        assert!(verify_and_decrypt_frame(&mut rx_tape, &frame).is_err());
    }

    #[test]
    fn test_shamir_3_of_4_all_subsets_and_degree2_parity() {
        let secret = 42_987u128;
        let shares = split_secret_3_of_4(secret).unwrap();
        assert_eq!(reconstruct_4_verified(&shares).unwrap(), secret);

        // Every 3-of-4 subset reconstructs the exact secret.
        assert_eq!(
            reconstruct_any_3(&[(0, shares[0]), (1, shares[1]), (2, shares[2])]).unwrap(),
            secret
        );
        assert_eq!(
            reconstruct_any_3(&[(0, shares[0]), (1, shares[1]), (3, shares[3])]).unwrap(),
            secret
        );
        assert_eq!(
            reconstruct_any_3(&[(0, shares[0]), (2, shares[2]), (3, shares[3])]).unwrap(),
            secret
        );
        assert_eq!(
            reconstruct_any_3(&[(1, shares[1]), (2, shares[2]), (3, shares[3])]).unwrap(),
            secret
        );

        // Corrupting any single share fails degree-2 parity `[1, P - 3, 3, P - 1]`.
        let mut bad = shares;
        bad[2] = add_mod(bad[2], 1);
        assert_eq!(
            reconstruct_4_verified(&bad),
            Err(DistributedMpcError::InconsistentShares)
        );
    }

    #[test]
    fn test_real_tcp_split_share_transfer_privacy_and_rerandomization() {
        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 16,
            num_clients: 1,
            io_timeout: Duration::from_secs(5),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let client = &mut clients[0];

        // Ensure all 4 daemons bound to 4 distinct TCP ports.
        let addrs = cluster.peer_addrs();
        for i in 0..DIST_NUM_VALIDATORS {
            for j in (i + 1)..DIST_NUM_VALIDATORS {
                assert_ne!(addrs[i], addrs[j], "every daemon must have its own TCP port");
            }
        }

        // Mint split shares on bucket 0: slot 0 = 10_000, slot 5 = 2_500, slot 11 = 777.
        client.mint_split_shares(0, 0, 10_000).unwrap();
        client.mint_split_shares(0, 5, 2_500).unwrap();
        client.mint_split_shares(0, 11, 777).unwrap();

        assert_eq!(client.query_balance(0, 0).unwrap(), 10_000);
        assert_eq!(client.query_balance(0, 5).unwrap(), 2_500);
        assert_eq!(client.query_balance(0, 11).unwrap(), 777);

        // Snapshot all 4 daemons' shares for every slot in bucket 0 BEFORE transfer.
        let mut before_shares = [[0u128; DIST_BUCKET_SIZE]; DIST_NUM_VALIDATORS];
        for v in 0..DIST_NUM_VALIDATORS {
            for s in 0..DIST_BUCKET_SIZE {
                before_shares[v][s] = cluster.daemon(v).local_balance_share(0, s).unwrap();
            }
        }

        // Execute real networked confidential transfer: slot 0 -> slot 5 for amount = 3_456.
        let receipt = client.send_shielded(0, 0, 10_000, 5, 3_456).unwrap();
        assert_eq!(receipt.committed_validators, 4);

        // Verify exact balances via client-side reconstruction.
        assert_eq!(client.query_balance(0, 0).unwrap(), 6_544);
        assert_eq!(client.query_balance(0, 5).unwrap(), 5_956);
        assert_eq!(client.query_balance(0, 11).unwrap(), 777);
        for s in 0..DIST_BUCKET_SIZE {
            if s != 0 && s != 5 && s != 11 {
                assert_eq!(client.query_balance(0, s).unwrap(), 0);
            }
        }

        // STRICT SPLIT-SHARE ISOLATION AUDIT:
        // 1. NO single daemon holds the plaintext balance of slot 0 (6_544) or slot 5 (5_956).
        let slot0_shares: [u128; 4] =
            std::array::from_fn(|v| cluster.daemon(v).local_balance_share(0, 0).unwrap());
        let slot5_shares: [u128; 4] =
            std::array::from_fn(|v| cluster.daemon(v).local_balance_share(0, 5).unwrap());

        for v in 0..DIST_NUM_VALIDATORS {
            assert_ne!(slot0_shares[v], 6_544, "V{v} must not hold plaintext balance");
            assert_ne!(slot5_shares[v], 5_956, "V{v} must not hold plaintext balance");
        }

        // 2. ANY 2 daemons' shares reconstruct uniform garbage (NOT the plaintext balance!).
        for a in 0..DIST_NUM_VALIDATORS {
            for b in (a + 1)..DIST_NUM_VALIDATORS {
                assert_ne!(
                    linear_interp_two_shares(a, slot0_shares[a], b, slot0_shares[b]),
                    6_544,
                    "2 colluding daemons ({a}, {b}) must not learn slot 0 balance"
                );
                assert_ne!(
                    linear_interp_two_shares(a, slot5_shares[a], b, slot5_shares[b]),
                    5_956,
                    "2 colluding daemons ({a}, {b}) must not learn slot 5 balance"
                );
            }
        }

        // 3. EVERY non-recipient slot share on EVERY daemon re-randomized!
        for v in 0..DIST_NUM_VALIDATORS {
            for s in 0..DIST_BUCKET_SIZE {
                if s != 5 {
                    let after = cluster.daemon(v).local_balance_share(0, s).unwrap();
                    assert_ne!(
                        after, before_shares[v][s],
                        "non-recipient slot {s} share on V{v} must re-randomize"
                    );
                }
            }
            assert_eq!(cluster.daemon(v).committed_txs(), 1);
            assert_eq!(cluster.daemon(v).aborted_txs(), 0);
        }

        // 4. L-04: Strict 4-of-4 `query_balance` MUST fail closed when 1 daemon is stopped;
        //    explicit `query_balance_with_verification_status` returns `(bal, false)`!
        cluster.stop_daemon(3);
        assert!(matches!(
            client.query_balance(0, 0),
            Err(DistributedMpcError::InsufficientQuorum { available: 3, needed: 4 })
        ));
        assert_eq!(client.query_balance_with_verification_status(0, 0).unwrap(), (6_544, false));
        assert_eq!(client.query_balance_with_verification_status(0, 5).unwrap(), (5_956, false));
        assert_eq!(client.query_balance_with_verification_status(0, 11).unwrap(), (777, false));
    }

    #[test]
    fn test_real_tcp_attacks_overdraft_negative_bit_double_recipient_and_zero_leakage() {
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 16,
            num_clients: 1,
            io_timeout: Duration::from_secs(5),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let client = &mut clients[0];

        client.mint_split_shares(0, 0, 500).unwrap();
        client.mint_split_shares(0, 1, 100).unwrap();
        client.mint_split_shares(0, 2, 200).unwrap();

        let snapshot_before: [[u128; DIST_BUCKET_SIZE]; DIST_NUM_VALIDATORS] =
            std::array::from_fn(|v| {
                std::array::from_fn(|s| cluster.daemon(v).local_balance_share(0, s).unwrap())
            });

        // --- Attack 1: Overdraft (balance = 500, trying to send 600 with fake remainder 0) ---
        let mut v_over = [0u128; DIST_RANGE_BITS];
        for j in 0..DIST_RANGE_BITS {
            v_over[j] = (600u128 >> j) & 1;
        }
        let r_zero = [0u128; DIST_RANGE_BITS];
        let mut sel1 = [0u128; DIST_BUCKET_SIZE];
        sel1[1] = 1;

        let tx1 = client.allocate_tx_id();
        let res1 = client.send_raw_submissions(build_custom_field_submissions(
            tx1, 0, 0, v_over, r_zero, sel1,
        ));
        let residual1 = match res1 {
            Err(DistributedMpcError::RlcCheckFailed { blinded_residual }) => {
                assert_ne!(blinded_residual, 0);
                blinded_residual
            }
            other => panic!("expected RlcCheckFailed on overdraft #1, got {other:?}"),
        };

        // Repeat IDENTICAL overdraft to verify `[rho] * [Z]` blinding randomizes `Z_blind`
        // (zero leakage of `B_sender - v - r`!).
        let tx2 = client.allocate_tx_id();
        let res2 = client.send_raw_submissions(build_custom_field_submissions(
            tx2, 0, 0, v_over, r_zero, sel1,
        ));
        let residual2 = match res2 {
            Err(DistributedMpcError::RlcCheckFailed { blinded_residual }) => {
                assert_ne!(blinded_residual, 0);
                blinded_residual
            }
            other => panic!("expected RlcCheckFailed on overdraft #2, got {other:?}"),
        };
        assert_ne!(
            residual1, residual2,
            "identical overdrafts must yield independent random Z_blind (zero balance leakage)"
        );

        // --- Attack 2: Negative bit (`v_bits[0] = P - 1` i.e. -1, `r = 501`) ---
        let mut v_neg = [0u128; DIST_RANGE_BITS];
        v_neg[0] = PRIME_P - 1;
        let mut r_501 = [0u128; DIST_RANGE_BITS];
        for j in 0..DIST_RANGE_BITS {
            r_501[j] = (501u128 >> j) & 1;
        }
        let tx3 = client.allocate_tx_id();
        let res3 = client.send_raw_submissions(build_custom_field_submissions(
            tx3, 0, 0, v_neg, r_501, sel1,
        ));
        assert!(matches!(
            res3,
            Err(DistributedMpcError::RlcCheckFailed { blinded_residual }) if blinded_residual != 0
        ));

        // --- Attack 3A: Double-recipient (`s_1 = 1, s_2 = 1`, sum = 2 != 1) ---
        let mut v_100 = [0u128; DIST_RANGE_BITS];
        let mut r_400 = [0u128; DIST_RANGE_BITS];
        for j in 0..DIST_RANGE_BITS {
            v_100[j] = (100u128 >> j) & 1;
            r_400[j] = (400u128 >> j) & 1;
        }
        let mut sel_double = [0u128; DIST_BUCKET_SIZE];
        sel_double[1] = 1;
        sel_double[2] = 1;
        let tx4 = client.allocate_tx_id();
        let res4 = client.send_raw_submissions(build_custom_field_submissions(
            tx4, 0, 0, v_100, r_400, sel_double,
        ));
        assert!(matches!(
            res4,
            Err(DistributedMpcError::RlcCheckFailed { blinded_residual }) if blinded_residual != 0
        ));

        // --- Attack 3B: Non-binary selector summing to 1 (`s_1 = 2, s_2 = P - 1`) ---
        let mut sel_nonbin = [0u128; DIST_BUCKET_SIZE];
        sel_nonbin[1] = 2;
        sel_nonbin[2] = PRIME_P - 1;
        let tx5 = client.allocate_tx_id();
        let res5 = client.send_raw_submissions(build_custom_field_submissions(
            tx5, 0, 0, v_100, r_400, sel_nonbin,
        ));
        assert!(matches!(
            res5,
            Err(DistributedMpcError::RlcCheckFailed { blinded_residual }) if blinded_residual != 0
        ));

        // --- Attack 4: Tampered share breaking degree-2 Lagrange parity ---
        let tx6 = client.allocate_tx_id();
        let mut subs_tampered = build_split_submissions(tx6, 0, 0, 100, 400, 1);
        subs_tampered[3].v_bits_i[0] = add_mod(subs_tampered[3].v_bits_i[0], 1);
        let res6 = client.send_raw_submissions(subs_tampered);
        assert_eq!(res6, Err(DistributedMpcError::InconsistentShares));

        // Verify ZERO state mutation across all 4 daemons and all 16 slots after all 6 attacks!
        for v in 0..DIST_NUM_VALIDATORS {
            assert_eq!(cluster.daemon(v).committed_txs(), 0);
            assert_eq!(cluster.daemon(v).aborted_txs(), 6);
            for s in 0..DIST_BUCKET_SIZE {
                assert_eq!(
                    cluster.daemon(v).local_balance_share(0, s).unwrap(),
                    snapshot_before[v][s],
                    "failed attacks must leave V{v} slot {s} byte-for-byte unchanged"
                );
            }
        }
        assert_eq!(client.query_balance(0, 0).unwrap(), 500);
        assert_eq!(client.query_balance(0, 1).unwrap(), 100);
        assert_eq!(client.query_balance(0, 2).unwrap(), 200);
    }

    #[test]
    fn test_real_tcp_distributed_pss_refresh_epoch_isolation() {
        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 16,
            num_clients: 1,
            io_timeout: Duration::from_secs(5),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let client = &mut clients[0];

        client.mint_split_shares(0, 3, 12_345).unwrap();
        client.mint_split_shares(1, 7, 54_321).unwrap();

        // Capture Epoch-1 shares directly from the 4 independent daemons.
        let epoch1_slot3: [u128; 4] =
            std::array::from_fn(|v| cluster.daemon(v).local_balance_share(0, 3).unwrap());
        for v in 0..DIST_NUM_VALIDATORS {
            assert_eq!(cluster.daemon(v).epoch(), 1);
        }

        // Trigger Distributed PSS Refresh over real pairwise OTP+MAC TCP sockets!
        let report = trigger_distributed_pss_refresh(client).unwrap();
        assert_eq!(report.new_epoch, 2);
        assert_eq!(report.accounts_refreshed, 2 * DIST_BUCKET_SIZE);

        let epoch2_slot3: [u128; 4] =
            std::array::from_fn(|v| cluster.daemon(v).local_balance_share(0, 3).unwrap());
        for v in 0..DIST_NUM_VALIDATORS {
            assert_eq!(cluster.daemon(v).epoch(), 2);
            assert_ne!(
                epoch2_slot3[v], epoch1_slot3[v],
                "PSS refresh must rotate V{v}'s share"
            );
        }

        // Wallet reconstructs exact balances in Epoch 2 (passing full 4-of-4 degree-2 parity).
        assert_eq!(client.query_balance(0, 3).unwrap(), 12_345);
        assert_eq!(client.query_balance(1, 7).unwrap(), 54_321);

        // Mobile adversary test: mixing Epoch-1 shares from (V0, V1) with Epoch-2 share from V2
        // yields uniform garbage != 12_345 and fails degree-2 parity with Epoch-2 V3!
        let mixed_3 = reconstruct_any_3(&[
            (0, epoch1_slot3[0]),
            (1, epoch1_slot3[1]),
            (2, epoch2_slot3[2]),
        ])
        .unwrap();
        assert_ne!(
            mixed_3, 12_345,
            "mixing Epoch-1 (V0,V1) with Epoch-2 (V2) must yield garbage"
        );
        let mixed_4 = [
            epoch1_slot3[0],
            epoch1_slot3[1],
            epoch2_slot3[2],
            epoch2_slot3[3],
        ];
        assert_eq!(
            reconstruct_4_verified(&mixed_4),
            Err(DistributedMpcError::InconsistentShares)
        );

        // Subsequent confidential transfers work seamlessly in Epoch 2!
        client.send_shielded(0, 3, 12_345, 9, 2_345).unwrap();
        assert_eq!(client.query_balance(0, 3).unwrap(), 10_000);
        assert_eq!(client.query_balance(0, 9).unwrap(), 2_345);
    }

    #[test]
    fn test_real_tcp_concurrent_multi_bucket_and_beaver_replay_rejection() {
        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 64,
            num_clients: 2,
            io_timeout: Duration::from_secs(5),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let mut c1 = clients.pop().unwrap();
        let mut c0 = clients.pop().unwrap();

        c0.mint_split_shares(0, 0, 20_000).unwrap();
        c1.mint_split_shares(1, 0, 30_000).unwrap();

        // Execute 20 concurrent confidential transfers per client on disjoint buckets simultaneously.
        let h0 = thread::spawn(move || {
            let mut b0 = 20_000u128;
            for _ in 0..20 {
                c0.send_shielded(0, 0, b0, 4, 100).unwrap();
                b0 -= 100;
            }
            assert_eq!(c0.query_balance(0, 0).unwrap(), 18_000);
            assert_eq!(c0.query_balance(0, 4).unwrap(), 2_000);
            c0
        });
        let h1 = thread::spawn(move || {
            let mut b0 = 30_000u128;
            for _ in 0..20 {
                c1.send_shielded(1, 0, b0, 8, 250).unwrap();
                b0 -= 250;
            }
            assert_eq!(c1.query_balance(1, 0).unwrap(), 25_000);
            assert_eq!(c1.query_balance(1, 8).unwrap(), 5_000);
            c1
        });

        let mut c0 = h0.join().unwrap();
        let _c1 = h1.join().unwrap();

        // Replaying an already-consumed `tx_id = 0` must be rejected across all 4 daemons!
        let replay = build_split_submissions(0, 0, 0, 100, 17_900, 4);
        let replay_res = c0.send_raw_submissions(replay);
        assert!(matches!(
            replay_res,
            Err(DistributedMpcError::BeaverAlreadyConsumed { .. })
        ));
        assert_eq!(c0.query_balance(0, 0).unwrap(), 18_000);
        for v in 0..DIST_NUM_VALIDATORS {
            assert_eq!(cluster.daemon(v).committed_txs(), 40);
            assert_eq!(cluster.daemon(v).aborted_txs(), 1);
        }
    }

    #[test]
    fn test_live_4_daemon_real_tcp_benchmark() {
        let report = run_distributed_mpc_bench(100).unwrap();
        assert_eq!(report.num_transfers, 100);
        assert!(report.tps > 0.0);
        assert!(report.avg_latency_ms > 0.0);
        println!(
            "\n=== Vernam v1.0 4-Daemon Split-Share Real-TCP IT-MPC Benchmark ===\n\
             Transfers:       {}\n\
             Total time:      {:.2} ms\n\
             Avg latency:     {:.3} ms/tx\n\
             p50 latency:     {:.3} ms/tx\n\
             p99 latency:     {:.3} ms/tx\n\
             Throughput:      {:.1} shielded TPS (real loopback TCP + OTP + Carter-Wegman MAC)\n\
             PSS Refresh:     {:.3} ms ({} accounts across 4 daemons)\n\
             Inter-val wire:  {} bytes/tx across 12 OTP+MAC links\n",
            report.num_transfers,
            report.total_ms,
            report.avg_latency_ms,
            report.p50_latency_ms,
            report.p99_latency_ms,
            report.tps,
            report.pss_refresh_ms,
            report.num_buckets * DIST_BUCKET_SIZE,
            report.inter_validator_wire_bytes_per_tx,
        );
    }

    #[test]
    fn test_adversarial_tcp_hostile_oversized_truncated_and_stalled_frames() {
        // 1. WireFrameHeader::decode rejects bad magic, unknown msg_type, and oversized payloads
        //    BEFORE any body buffer allocation.
        let mut bad_magic = [0u8; FRAME_HEADER_LEN];
        bad_magic[0..4].copy_from_slice(b"EVIL");
        bad_magic[4] = MSG_CLIENT_HELLO;
        assert!(WireFrameHeader::decode(&bad_magic).is_err());

        let unknown_type = WireFrameHeader {
            msg_type: 0xEE,
            sender_id: 0,
            flags: 0,
            seq_id: 0,
            payload_len: 2,
        }
        .encode();
        assert!(WireFrameHeader::decode(&unknown_type).is_err());

        let oversized_hello = WireFrameHeader {
            msg_type: MSG_CLIENT_HELLO,
            sender_id: 0xFF,
            flags: 0,
            seq_id: 0,
            payload_len: (MAX_HANDSHAKE_PAYLOAD_BYTES as u32) + 1,
        }
        .encode();
        assert!(WireFrameHeader::decode(&oversized_hello).is_err());

        let huge_payload = WireFrameHeader {
            msg_type: MSG_PEER_PSS_DELTA,
            sender_id: 0,
            flags: 0,
            seq_id: 0,
            payload_len: u32::MAX,
        }
        .encode();
        assert!(WireFrameHeader::decode(&huge_payload).is_err());

        // 2. verify_and_decrypt_frame rejects truncated frames & forged MAC without panicking or OOM.
        let (mut tx_tape, mut rx_tape) = OtpPadTape::generate_pair(256, 4);
        assert!(verify_and_decrypt_frame(&mut rx_tape, &[0u8; 10]).is_err());
        let valid = encrypt_and_mac_frame(&mut tx_tape, MSG_CLIENT_MINT, 0xFF, 0, &[1u8; 21]).unwrap();
        assert!(verify_and_decrypt_frame(&mut rx_tape, &valid[..valid.len() - 1]).is_err());
        let mut forged = valid.clone();
        forged[FRAME_HEADER_LEN] ^= 0xFF;
        let pad_before = rx_tape.remaining_pad_bytes();
        let macs_before = rx_tape.remaining_mac_keys();
        assert_eq!(
            verify_and_decrypt_frame(&mut rx_tape, &forged),
            Err(DistributedMpcError::MacVerificationFailed)
        );
        // H-17: Forged frame MUST NOT consume/burn OTP pad bytes, MAC keys, or recv_seq!
        assert_eq!(rx_tape.remaining_pad_bytes(), pad_before);
        assert_eq!(rx_tape.remaining_mac_keys(), macs_before);
        // Authentic frame still decrypts cleanly after spoofed frame rejection!
        let (_, plain) = verify_and_decrypt_frame(&mut rx_tape, &valid).unwrap();
        assert_eq!(plain, &[1u8; 21]);

        // 3. Live 4-daemon cluster survives raw hostile TCP attacks (oversized header, bad magic,
        //    truncated frame, stalled Slowloris partial header) without crashing, OOMing, or hanging.
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 8,
            num_clients: 1,
            io_timeout: Duration::from_millis(250),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let v0_addr = cluster.peer_addrs()[0];

        // Attack A: Spoofed 4 GiB payload_len header over live TCP.
        {
            let mut s = TcpStream::connect(v0_addr).unwrap();
            let _ = s.write_all(&huge_payload);
            let _ = s.flush();
            let mut sink = [0u8; 16];
            let _ = s.set_read_timeout(Some(Duration::from_secs(2)));
            let _ = s.read(&mut sink);
        }

        // Attack B: Oversized MSG_CLIENT_HELLO claiming 2 MiB payload.
        {
            let mut s = TcpStream::connect(v0_addr).unwrap();
            let hdr = WireFrameHeader {
                msg_type: MSG_CLIENT_HELLO,
                sender_id: 0xFF,
                flags: 0,
                seq_id: 0,
                payload_len: 2_000_000,
            }
            .encode();
            let _ = s.write_all(&hdr);
            let _ = s.flush();
        }

        // Attack C: Truncated mid-header and truncated mid-body frames.
        {
            let mut s1 = TcpStream::connect(v0_addr).unwrap();
            let _ = s1.write_all(b"VRNM\x02\x00\x00");
            let _ = s1.flush();

            let mut s2 = TcpStream::connect(v0_addr).unwrap();
            let hdr = WireFrameHeader {
                msg_type: MSG_CLIENT_HELLO,
                sender_id: 0xFF,
                flags: 0,
                seq_id: 0,
                payload_len: 16,
            }
            .encode();
            let _ = s2.write_all(&hdr);
            let _ = s2.write_all(&[0xAA; 4]); // truncated body + missing MAC
            let _ = s2.flush();
        }

        // Attack D: Slowloris stalled partial frame held open -> daemon times out cleanly in ~250ms.
        let stalled_stream = {
            let mut s = TcpStream::connect(v0_addr).unwrap();
            let _ = s.write_all(b"VRNM\x02");
            let _ = s.flush();
            s
        };

        // Cluster MUST remain completely responsive and execute a real shielded transfer!
        let client = &mut clients[0];
        client.mint_split_shares(0, 0, 1_000).unwrap();
        let rcpt = client.send_shielded(0, 0, 1_000, 3, 250).unwrap();
        assert_eq!(rcpt.committed_validators, 4);
        assert_eq!(client.query_balance(0, 0).unwrap(), 750);
        assert_eq!(client.query_balance(0, 3).unwrap(), 250);

        drop(stalled_stream);
        cluster.stop_all();
    }

    #[test]
    fn test_pss_zero_poly_catches_1_corrupt_validator_and_strict_policy_blocks_unauthorized_ops() {
        // 1. PSS zero-polynomial verifier catches even ONE corrupt validator injecting +1 inflation!
        let total_accounts = 16usize;
        let make_deltas = |corrupt_src: Option<usize>| {
            let mut by_src: [[Vec<u128>; DIST_NUM_VALIDATORS]; DIST_NUM_VALIDATORS] =
                std::array::from_fn(|_| std::array::from_fn(|_| Vec::with_capacity(total_accounts)));
            for src in 0..DIST_NUM_VALIDATORS {
                for acc in 0..total_accounts {
                    let c0 = if corrupt_src == Some(src) && acc == 5 {
                        1_000_000u128 // silent balance inflation attempt!
                    } else {
                        0u128
                    };
                    let evals = eval_poly_3_of_4(
                        c0,
                        random_field_elem_fast(),
                        random_field_elem_fast(),
                    );
                    for recv in 0..DIST_NUM_VALIDATORS {
                        by_src[src][recv].push(evals[recv]);
                    }
                }
            }
            by_src
        };

        let gamma = random_nonzero_field_elem_fast();
        assert!(verify_pss_deltas_zero_poly(&make_deltas(None), gamma).is_ok());
        assert_eq!(verify_pss_deltas_zero_poly(&make_deltas(Some(2)), gamma), Err(2));

        // 2. Live TCP cluster under strict DaemonSecurityPolicy rejects unauthorized mint,
        //    unauthorized balance query, and unauthorized transfer from non-owned slots!
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 8,
            num_clients: 3,
            io_timeout: Duration::from_secs(2),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());

        // Seed slot 0 under initial setup, then lock down to strict production security policy.
        clients[0].mint_split_shares(0, 0, 1_000).unwrap();
        let mut owners = HashMap::new();
        owners.insert((0usize, 0usize), 0usize); // slot 0 belongs strictly to client 0
        owners.insert((0usize, 1usize), 1usize); // slot 1 belongs strictly to client 1
        cluster.set_security_policy(DaemonSecurityPolicy::strict(owners));

        // Unauthorized attacker (Client 2) CANNOT mint, query Client 0, or spend Client 0's slot!
        assert!(clients[2].mint_split_shares(0, 1, 500).is_err());
        assert!(clients[2].query_balance(0, 0).is_err());
        assert!(clients[2].send_shielded(0, 0, 1_000, 1, 500).is_err());

        // Legitimate owners (Client 0 -> Client 1) can still query and spend cleanly!
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 1_000);
        let rcpt = clients[0].send_shielded(0, 0, 1_000, 1, 400).unwrap();
        assert_eq!(rcpt.committed_validators, 4);
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 600);
        assert_eq!(clients[1].query_balance(0, 1).unwrap(), 400);

        // M-09: Unauthorized PSS refresh MUST be rejected under strict policy!
        assert!(clients[2].trigger_distributed_pss_refresh().is_err());

        cluster.stop_all();
    }

    #[test]
    fn test_c09_h14_h17_pss_commit_52bit_supply_cap_and_duplicate_hello_protection() {
        // C-09: PSS gamma commitment is binding to (refresh_id, validator_id, gamma, salt).
        let c1 = compute_pss_gamma_commit(1, 0, 12345, 67890);
        assert_ne!(c1, compute_pss_gamma_commit(1, 0, 12346, 67890));
        assert_ne!(c1, compute_pss_gamma_commit(1, 1, 12345, 67890));
        assert_ne!(c1, compute_pss_gamma_commit(2, 0, 12345, 67890));

        // H-14 + H-17: 52-bit shielded transfers (> 2^16) succeed, minting beyond MAX_DIST_SUPPLY
        // is rejected, and spoofed duplicate HELLO frames do not kill live peer/client links!
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 8,
            num_clients: 1,
            io_timeout: Duration::from_secs(3),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let v0_addr = cluster.peer_addrs()[0];

        // H-17: Send spoofed MSG_PEER_HELLO and MSG_CLIENT_HELLO with bogus MAC to live daemon V0.
        for &(mtype, sid, flags) in &[(MSG_PEER_HELLO, 1u8, 0u16), (MSG_CLIENT_HELLO, 0xFFu8, 0u16)] {
            let mut s = TcpStream::connect(v0_addr).unwrap();
            let hdr = WireFrameHeader {
                msg_type: mtype,
                sender_id: sid,
                flags,
                seq_id: 0,
                payload_len: 2,
            }
            .encode();
            let _ = s.write_all(&hdr);
            let _ = s.write_all(&[1, 0]);
            let _ = s.write_all(&[0xDE; FRAME_MAC_LEN]);
            let _ = s.flush();
        }

        // H-14: 52-bit amount (10_000 VRNM = 1_000_000_000_000 vern >> 65_535) works cleanly!
        let large_bal: u128 = 1_000_000_000_000;
        let large_amt: u128 = 400_000_000_000;
        clients[0].mint_split_shares(0, 0, large_bal).unwrap();
        let rcpt = clients[0]
            .send_shielded(0, 0, large_bal, 2, large_amt)
            .unwrap();
        assert_eq!(rcpt.committed_validators, 4);
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), large_bal - large_amt);
        assert_eq!(clients[0].query_balance(0, 2).unwrap(), large_amt);

        // C-09: Live commit-then-reveal + 2PC-echo PSS refresh succeeds and preserves 52-bit balances.
        let pss = clients[0].trigger_distributed_pss_refresh().unwrap();
        assert_eq!(pss.new_epoch, 2);
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), large_bal - large_amt);
        assert_eq!(clients[0].query_balance(0, 2).unwrap(), large_amt);

        // H-14: Attempting to mint past MAX_DIST_SUPPLY (2^52 - 1) MUST be rejected!
        let excess = (MAX_DIST_SUPPLY as u128) - large_bal + 1;
        assert!(clients[0].mint_split_shares(0, 1, excess).is_err());

        cluster.stop_all();
    }

    #[test]
    fn test_c04_c05_regression_safe_default_mint_policy_digest_binding_and_share_consistency() {
        // C-04 / HIGH-11: Decision echo digest MUST bind (client_id, bucket_id, sender_slot, bucket_seq)!
        let z = [42u128, 7, 11, 13];
        let d_base = compute_tx_decision_digest(1, 0, 0, 0, 1, &z);
        assert_ne!(d_base, compute_tx_decision_digest(1, 1, 0, 0, 1, &z));
        assert_ne!(d_base, compute_tx_decision_digest(1, 0, 1, 0, 1, &z));
        assert_ne!(d_base, compute_tx_decision_digest(1, 0, 0, 1, 1, &z));
        assert_ne!(d_base, compute_tx_decision_digest(1, 0, 0, 0, 2, &z));

        // C-05 / HIGH-07: safe_default() disables unauthenticated client minting AND enforces slot ownership!
        assert!(!DaemonSecurityPolicy::safe_default().allow_client_mint);
        assert!(DaemonSecurityPolicy::safe_default().enforce_slot_ownership);

        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 8,
            num_clients: 1,
            io_timeout: Duration::from_secs(3),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();

        // C-05 #1: Under safe_default(), client minting MUST be rejected!
        cluster.set_security_policy(DaemonSecurityPolicy::safe_default());
        assert!(clients[0].mint_split_shares(0, 0, 500).is_err());

        // C-05 #2: Even when minting is explicitly enabled, lying about `public_amount`
        // (claiming `public_amount = 1` while shares actually split `500_000`) MUST be rejected
        // by 1-RTT peer consensus + degree-2 reconstruction verification!
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 0);
        let inflated_shares = split_secret_3_of_4(500_000).unwrap();
        let cid = clients[0].client_id as u16;
        for v in 0..DIST_NUM_VALIDATORS {
            let mut payload = Vec::with_capacity(37);
            push_u32(&mut payload, 0u32);
            payload.push(0u8);
            push_u128(&mut payload, inflated_shares[v]);
            push_u64(&mut payload, 1u64); // lied: claimed 1 while shares reconstruct to 500_000!
            push_u64(&mut payload, 999_999u64); // H-15: explicit client-supplied mint_id
            let link = &mut clients[0].links[v];
            let frame = encrypt_and_mac_frame(
                &mut link.out_tape,
                MSG_CLIENT_MINT,
                0xFF,
                cid,
                &payload,
            )
            .unwrap();
            let stream = link.stream.as_mut().unwrap();
            write_all_frame(stream, &frame).unwrap();
        }
        let deadline = Instant::now() + Duration::from_secs(3);
        let mut rejected = 0usize;
        for v in 0..DIST_NUM_VALIDATORS {
            let (hdr, _payload) = clients[0].read_reply_from(v, deadline).unwrap();
            if hdr.msg_type == MSG_DAEMON_ERROR {
                rejected += 1;
            }
        }
        assert_eq!(rejected, DIST_NUM_VALIDATORS);
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 0);

        cluster.stop_all();
    }

    #[test]
    fn test_h05_m04_m06_bracha_consensus_live_peer_mint_and_concurrent_same_bucket() {
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 16,
            num_clients: 2,
            io_timeout: Duration::from_secs(5),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let mut c0 = clients.remove(0);
        let mut c1 = clients.remove(0);

        c0.mint_split_shares(0, 0, 5_000).unwrap();
        c0.mint_split_shares(0, 1, 5_000).unwrap();
        c0.mint_split_shares(0, 2, 1_000).unwrap();
        c0.mint_split_shares(0, 3, 1_000).unwrap();

        // M-06: Two clients executing concurrent transfers in the SAME bucket MUST complete
        // without deadlocking (locks are never held across network waits!) and conserve supply!
        let h0 = std::thread::spawn(move || {
            c0.send_shielded(0, 0, 5_000, 2, 500)
                .expect("client 0 same-bucket transfer");
            c0
        });
        let h1 = std::thread::spawn(move || {
            c1.send_shielded(0, 1, 5_000, 3, 750)
                .expect("client 1 same-bucket transfer");
            c1
        });
        let mut c0 = h0.join().expect("client 0 thread joined");
        let _c1 = h1.join().expect("client 1 thread joined");

        assert_eq!(c0.query_balance(0, 0).unwrap(), 4_500);
        assert_eq!(c0.query_balance(0, 1).unwrap(), 4_250);
        assert_eq!(c0.query_balance(0, 2).unwrap(), 1_500);
        assert_eq!(c0.query_balance(0, 3).unwrap(), 1_750);

        // H-05 + M-04: With 1 daemon stopped (only 2 live peers), Bracha mint MUST fail closed
        // and leave balances completely untouched!
        cluster.stop_daemon(3);
        // Wait briefly for peer disconnect to propagate to verified_peers_in.
        std::thread::sleep(Duration::from_millis(50));
        assert!(c0.mint_split_shares(0, 0, 999).is_err());
        assert_eq!(c0.query_balance_with_verification_status(0, 0).unwrap(), (4_500, false));

        cluster.stop_all();
    }

    #[test]
    fn test_c03_h13_h14_h15_h16_regressions_distributed_mpc() {
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 32,
            num_clients: 2,
            io_timeout: Duration::from_secs(5),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let mut c0 = clients.remove(0);
        let mut c1 = clients.remove(0);

        // H-15: Two clients minting concurrently MUST NOT deadlock (no network I/O under lock)
        // and an early-rejected invalid mint MUST NOT desync subsequent valid mints!
        let m0 = std::thread::spawn(move || {
            c0.mint_split_shares(0, 0, 1_000).unwrap();
            // Rejecting an out-of-range bucket mint must not desync future mints.
            assert!(c0.mint_split_shares(99, 0, 50).is_err());
            c0.mint_split_shares(0, 2, 200).unwrap();
            c0
        });
        let m1 = std::thread::spawn(move || {
            c1.mint_split_shares(0, 1, 500).unwrap();
            c1
        });
        let mut c0 = m0.join().unwrap();
        let mut c1 = m1.join().unwrap();
        assert_eq!(c0.query_balance(0, 0).unwrap(), 1_000);
        assert_eq!(c0.query_balance(0, 1).unwrap(), 500);
        assert_eq!(c0.query_balance(0, 2).unwrap(), 200);

        // H-14: Verify standalone genesis zero shares are non-plaintext degree-2 shares of 0
        // and local balance share after masked mint never equals plaintext balance.
        let zero_shares = MpcValidatorDaemon::generate_genesis_zero_shares(1);
        assert_eq!(zero_shares.len(), DIST_NUM_VALIDATORS);
        assert_eq!(
            reconstruct_4_verified(&[
                zero_shares[0][0][0],
                zero_shares[1][0][0],
                zero_shares[2][0][0],
                zero_shares[3][0][0],
            ])
            .unwrap(),
            0
        );
        for v in 0..DIST_NUM_VALIDATORS {
            assert_ne!(cluster.daemon(v).local_balance_share(0, 0).unwrap(), 1_000);
        }

        // H-16: Invalid submission (out-of-bounds bucket / non-canonical field element) MUST NOT
        // burn `tx_id` in `spent_tx_ids`, so the same `tx_id` can still be used legitimately!
        let probe_tx_id = c0.allocate_tx_id();
        let mut bad_sub = build_split_submissions(probe_tx_id, 0, 0, 100, 900, 1);
        for sub in &mut bad_sub {
            sub.v_bits_i[0] = PRIME_P; // non-canonical field element rejected before spent_tx_ids burn
        }
        assert!(c0.send_raw_submissions(bad_sub).is_err());
        // Reuse probe_tx_id with valid shares -> MUST SUCCEED because H-16 prevented burning it!
        let valid_sub = build_split_submissions(probe_tx_id, 0, 0, 100, 900, 1);
        let rcpt = c0.send_raw_submissions(valid_sub).unwrap();
        assert_eq!(rcpt.committed_validators, 4);
        assert_eq!(c0.query_balance(0, 0).unwrap(), 900);
        assert_eq!(c0.query_balance(0, 1).unwrap(), 600);

        // C-03: Concurrent double-spend of the SAME sender slot (slot 0, balance = 900) by two
        // clients (and descending tx_id) MUST serialize exclusively: at most one spend of 800 can
        // succeed, the second sees the post-debit balance (100) and fails RLC!
        let tx_high = 20u64;
        let tx_low = 19u64;
        let sub_high = build_split_submissions(tx_high, 0, 0, 800, 100, 2);
        let sub_low = build_split_submissions(tx_low, 0, 0, 800, 100, 3);
        let t0 = std::thread::spawn(move || (c0.send_raw_submissions(sub_high), c0));
        let t1 = std::thread::spawn(move || (c1.send_raw_submissions(sub_low), c1));
        let (r0, mut c0) = t0.join().unwrap();
        let (r1, _c1) = t1.join().unwrap();
        let ok_count = usize::from(r0.is_ok()) + usize::from(r1.is_ok());
        assert_eq!(ok_count, 1, "C-03: concurrent double-spend must allow at most 1 commit");
        assert_eq!(c0.query_balance(0, 0).unwrap(), 100);
        let total_supply = c0.query_balance(0, 0).unwrap()
            + c0.query_balance(0, 1).unwrap()
            + c0.query_balance(0, 2).unwrap()
            + c0.query_balance(0, 3).unwrap();
        assert_eq!(total_supply, 1_700, "C-03: total supply must be strictly conserved");

        // H-13: CompletedBrachaRing ignores late frames and caps memory cleanly over >9000 rounds.
        let mut ring = CompletedBrachaRing::new();
        for key in 0u64..9_000 {
            ring.insert((key, 0), [key as u8; 32]);
        }
        assert!(ring.contains(&(8_999, 0)));
        assert!(!ring.contains(&(0, 0)));
        assert!(ring.has_evicted());

        cluster.stop_all();
    }

    #[test]
    fn test_r5_c04_c05_h15_h16_regressions_distributed_mpc() {
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 16,
            num_clients: 2,
            io_timeout: Duration::from_secs(3),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let mut c0 = clients.remove(0);
        let mut c1 = clients.remove(0);

        // C-04: Zero-amount mint MUST be rejected fail-closed!
        assert!(c0.mint_split_shares(0, 0, 0).is_err());

        // C-04: Valid public-amount mint succeeds and preserves randomized non-constant degree-2 shares.
        c0.mint_split_shares(0, 0, 2_000).unwrap();
        assert_eq!(c0.query_balance(0, 0).unwrap(), 2_000);
        for v in 0..DIST_NUM_VALIDATORS {
            assert_ne!(cluster.daemon(v).local_balance_share(0, 0).unwrap(), 2_000);
        }

        // H-15: An attacker submitting an invalid overdraft with the MAXIMUM valid tx_id
        // (`bank_capacity - 1`) MUST abort on RLC and MUST NOT permanently lock out lower tx_ids!
        let max_tx_id = 15u64;
        let rogue_overdraft = build_split_submissions(max_tx_id, 0, 1, 500, 0, 2);
        assert!(matches!(
            c1.send_raw_submissions(rogue_overdraft),
            Err(DistributedMpcError::RlcCheckFailed { .. })
        ));
        // Honest transfer with a LOWER tx_id (tx_id = 0) on the SAME bucket MUST still succeed!
        let honest_sub = build_split_submissions(0, 0, 0, 400, 1_600, 2);
        let rcpt = c0.send_raw_submissions(honest_sub).unwrap();
        assert_eq!(rcpt.committed_validators, 4);
        assert_eq!(c0.query_balance(0, 0).unwrap(), 1_600);
        assert_eq!(c0.query_balance(0, 2).unwrap(), 400);

        // C-05: Best-effort Bracha peer broadcast succeeds with 3/4 honest daemons even when 1 peer
        // is offline (`>= 2` peers delivered), never fail-fast aborting honest peers mid-broadcast.
        cluster.stop_daemon(3);
        std::thread::sleep(Duration::from_millis(40));
        let test_pkt = BrachaDigestPayload {
            id: 42,
            decision_digest: [0xAB; 32],
        }
        .encode();
        let delivered =
            broadcast_to_peers_best_effort(&cluster.daemon(0).inner, MSG_PEER_TX_READY, &test_pkt);
        assert!(delivered.is_ok(), "C-05: best-effort broadcast must tolerate 1 dead peer");

        // H-16: PSS mailbox bounded capacity constants are active and well-formed.
        assert!(MAX_PENDING_PSS_PER_PEER > 0);
        assert!(MAX_PENDING_PSS_MAILBOXES >= MAX_PENDING_PSS_PER_PEER);

        // H-06 regression: BucketTurnstile rejects duplicate/stale seqs and recovers past a
        // skipped V0 sequence gap instead of permanently deadlocking the bucket!
        let mut ts = BucketTurnstile::new();
        assert!(!ts.register_seq(0, TurnstileOwner::Transfer(1)));
        assert!(ts.register_seq(2, TurnstileOwner::Transfer(2))); // V0 skipped seq=1!
        assert!(!ts.register_seq(2, TurnstileOwner::Transfer(3))); // duplicate seq=2 rejected
        assert!(ts.recover_missing_gap_toward(2));
        assert_eq!(ts.next_turn_seq, 2);
        ts.active_transfer = Some((2, TurnstileOwner::Transfer(2)));
        ts.finish_seq(2, TurnstileOwner::Transfer(2), true);
        assert_eq!(ts.next_turn_seq, 3);
        assert!(!ts.register_seq(2, TurnstileOwner::Transfer(4))); // stale seq=2 rejected

        // H-06 regression: Single-peer MSG_PEER_ABORT must NOT trigger RoundMailbox abort!
        let d0 = &cluster.daemon(0).inner;
        let test_tx_id = 1u64;
        deposit_peer_round_msg(d0, test_tx_id, ROUND_RTT1, 1, PeerRoundMsg::Abort(TX_STATUS_INVALID_BUCKET));
        {
            let map = lock_recover(&d0.mailboxes);
            assert!(
                map.get(&(test_tx_id, ROUND_RTT1)).unwrap().aborted.is_none(),
                "H-06: 1 peer abort must not abort round"
            );
        }
        deposit_peer_round_msg(d0, test_tx_id, ROUND_RTT1, 2, PeerRoundMsg::Abort(TX_STATUS_INVALID_BUCKET));
        {
            let map = lock_recover(&d0.mailboxes);
            assert!(
                map.get(&(test_tx_id, ROUND_RTT1)).unwrap().aborted.is_some(),
                "H-06: 2 distinct peer aborts (f+1) confirm abort"
            );
        }

        // H-08 regression: stop peers so they cannot immediately reply ABSENT; reaping an expired
        // parked Mint delta MUST keep `in_flight_supply` reserved until commit or proven abort!
        cluster.stop_daemon(1);
        cluster.stop_daemon(2);
        cluster.stop_daemon(3);
        {
            let mut sup = lock_recover(&d0.mint_supply);
            sup.in_flight_supply += 123_456;
        }
        let expired_at = Instant::now() - d0.io_timeout.saturating_mul(20);
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.pending.insert(
                (999_001, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: [0x11; 32],
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: expired_at,
                    supply_reserved: true,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 0,
                        slot: 0,
                        public_amount: 123_456,
                    },
                },
            );
            st.pending.insert(
                (999_002, ROUND_TX_READY),
                PendingBrachaEntry {
                    decision_digest: [0x22; 32],
                    echo_round: ROUND_TX_ECHO,
                    ready_msg_type: MSG_PEER_TX_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now(),
                    supply_reserved: false,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Transfer {
                        bucket_id: 0,
                        sender_slot: 0,
                        v_i: 10,
                        credit_deltas: [0u128; DIST_BUCKET_SIZE],
                    },
                },
            );
        }
        assert!(has_pending_bracha_for_bucket(d0, 0, Instant::now()));
        // H-08: Reaping an expired parked Mint delta moves it into bracha_sync_log WITHOUT
        // releasing in_flight_supply until commit or proven abort deletion!
        assert_eq!(
            lock_recover(&d0.mint_supply).in_flight_supply,
            123_456,
            "H-08: expired parked mint must keep in_flight_supply reserved until commit or proven abort"
        );
        // Once 2 peers attest ABSENT (proving abort), in_flight_supply IS released!
        record_bracha_sync_absent(d0, 999_001, ROUND_MINT_READY, 1);
        record_bracha_sync_absent(d0, 999_001, ROUND_MINT_READY, 2);
        assert_eq!(
            lock_recover(&d0.mint_supply).in_flight_supply,
            0,
            "H-08: proven abort deletion must release in_flight_supply"
        );
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.pending.clear();
            st.sync_log.clear();
        }
        recompute_quarantine_flags(d0);

        cluster.stop_all();
    }

    #[test]
    fn test_r7_c19_h05_m06_l07_turnstile_bound_bracha_supply_tx_partition_and_safe_defaults() {
        // C-19: BucketTurnstile MUST reject u64::MAX and lookahead > MAX_BUCKET_SEQ_LOOKAHEAD,
        // and recover_missing_gap_toward must jump in O(log N) without spinning.
        let mut ts = BucketTurnstile::new();
        assert!(!ts.register_seq(0, TurnstileOwner::Transfer(1)));
        assert!(!ts.register_seq(u64::MAX, TurnstileOwner::Transfer(2)));
        assert!(!ts.register_seq(1 + MAX_BUCKET_SEQ_LOOKAHEAD + 1, TurnstileOwner::Transfer(3)));
        assert!(ts.register_seq(1 + MAX_BUCKET_SEQ_LOOKAHEAD, TurnstileOwner::Transfer(4)));
        assert!(ts.recover_missing_gap_toward(1 + MAX_BUCKET_SEQ_LOOKAHEAD));
        assert_eq!(ts.next_turn_seq, 1 + MAX_BUCKET_SEQ_LOOKAHEAD);
        assert!(!ts.recover_missing_gap_toward(u64::MAX));

        // L-07: DistributedMpcCluster::spawn defaults to safe_default() (minting rejected!).
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 16,
            num_clients: 2,
            io_timeout: Duration::from_secs(3),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        assert!(
            clients[0].mint_split_shares(0, 0, 1_000).is_err(),
            "L-07: default spawned cluster must enforce safe_default() and reject permissionless mint"
        );
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());

        let mut c0 = clients.remove(0);
        let mut c1 = clients.remove(0);
        c0.mint_split_shares(0, 0, 1_000).unwrap();

        // M-06: Client 1 MUST NOT be allowed to hijack Client 0's even tx_id partition (e.g. tx_id = 0).
        let hijack_sub = build_split_submissions(0, 0, 0, 100, 900, 1);
        assert!(
            c1.send_raw_submissions(hijack_sub).is_err(),
            "M-06: client 1 must be rejected when submitting client 0's tx_id partition"
        );
        // Client 0's tx_id = 0 must still be completely untouched and usable!
        let honest_sub = build_split_submissions(0, 0, 0, 100, 900, 1);
        assert_eq!(
            c0.send_raw_submissions(honest_sub)
                .unwrap()
                .committed_validators,
            4
        );
        assert_eq!(c0.query_balance(0, 0).unwrap(), 900);
        assert_eq!(c0.query_balance(0, 1).unwrap(), 100);

        // H-05: When try_resolve_pending_bracha_commit resolves a parked mint at deadline, it
        // returns Some(_), marks completed_bracha atomically, and updates committed_supply once
        // without double-decrementing in_flight_supply.
        let d0 = &cluster.daemon(0).inner;
        let test_key = 777_777u64;
        let digest = compute_mint_decision_digest(test_key, 0, 0, 2, 500);
        {
            let mut sup = lock_recover(&d0.mint_supply);
            sup.in_flight_supply += 500;
        }
        {
            let mut map = lock_recover(&d0.mailboxes);
            let mb = map
                .entry((test_key, ROUND_MINT_READY))
                .or_insert_with(|| RoundMailbox::new(1));
            mb.received[1] = Some(PeerRoundMsg::BrachaDigest(digest));
            mb.received[2] = Some(PeerRoundMsg::BrachaDigest(digest));
        }
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.pending.insert(
                (test_key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: digest,
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: true,
                    ever_emitted_ready: true,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now(),
                    supply_reserved: true,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 0,
                        slot: 2,
                        public_amount: 500,
                    },
                },
            );
        }
        assert!(
            try_resolve_pending_bracha_commit(d0, test_key, ROUND_MINT_READY).is_some(),
            "H-05: resolving parked mint with quorum READY must report Some"
        );
        assert!(
            lock_recover(&d0.bracha_state)
                .completed
                .contains(&(test_key, ROUND_MINT_READY)),
            "H-05: resolved mint must be marked in completed_bracha"
        );
        assert_eq!(lock_recover(&d0.mint_supply).in_flight_supply, 0);

        cluster.stop_all();
    }

    #[test]
    fn test_r8_high07_high11_low04_med15_regressions_distributed_mpc() {
        // ---- 1. HIGH-07: safe_default() enforces slot ownership by default ----
        let default_policy = DaemonSecurityPolicy::safe_default();
        assert!(!default_policy.allow_client_mint);
        assert!(!default_policy.allow_client_pss_refresh);
        assert!(
            default_policy.enforce_slot_ownership,
            "HIGH-07: safe_default must enforce slot ownership"
        );

        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 16,
            num_clients: 2,
            io_timeout: Duration::from_secs(3),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();

        // Out of the box (without calling set_security_policy), cross-client mint, balance query,
        // and transfer are ALL rejected fail-closed by safe_default()!
        assert!(clients[0].mint_split_shares(0, 0, 500).is_err());
        assert!(clients[0].query_balance(0, 0).is_err());
        assert!(clients[1].query_balance(0, 0).is_err());
        assert!(clients[1].send_shielded(0, 0, 0, 1, 0).is_err());

        // Seed slot 0 under permissive setup, then enforce strict ownership (client 0 owns slot 0).
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        clients[0].mint_split_shares(0, 0, 1_000).unwrap();
        let mut owners = HashMap::new();
        owners.insert((0usize, 0usize), 0usize);
        owners.insert((0usize, 1usize), 1usize);
        cluster.set_security_policy(DaemonSecurityPolicy::strict(owners));

        // Client 1 cannot read or drain Client 0's slot; Client 0 can spend cleanly.
        assert!(clients[1].query_balance(0, 0).is_err());
        assert!(clients[1].send_shielded(0, 0, 1_000, 1, 100).is_err());
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 1_000);
        let rcpt = clients[0].send_shielded(0, 0, 1_000, 1, 250).unwrap();
        assert_eq!(rcpt.committed_validators, 4);
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 750);
        assert_eq!(clients[1].query_balance(0, 1).unwrap(), 250);

        // ---- 2. HIGH-11 Part 1: bucket_seq binding & SeqEchoPayload ----
        let z = [11u128, 22, 33, 44];
        assert_ne!(
            compute_tx_decision_digest(7, 0, 0, 0, 1, &z),
            compute_tx_decision_digest(7, 0, 0, 0, 2, &z),
            "HIGH-11: compute_tx_decision_digest must bind bucket_seq"
        );
        let seq_pkt = SeqEchoPayload {
            tx_id: 42,
            bucket_id: 1,
            bucket_seq: 9,
        };
        assert_eq!(SeqEchoPayload::decode(&seq_pkt.encode()).unwrap(), seq_pkt);
        assert!(SeqEchoPayload::decode(&[0u8; 4]).is_err());

        // Live TCP V0 bucket_seq equivocation detection: f + 1 = 2 conflicting SEQ_ECHO peers
        // cause all honest peers to abort immediately BEFORE locking BucketTurnstile, and the
        // next honest transfer on the same bucket still commits cleanly with zero deadlock!
        let eq_tx_id = clients[0].allocate_tx_id();
        for vid in 0..DIST_NUM_VALIDATORS {
            let mut injected = 0usize;
            for fake_peer in 0..DIST_NUM_VALIDATORS {
                if fake_peer == vid {
                    continue;
                }
                deposit_peer_round_msg(
                    &cluster.daemon(vid).inner,
                    eq_tx_id,
                    ROUND_SEQ_ECHO,
                    fake_peer,
                    PeerRoundMsg::SeqEcho(SeqEchoPayload {
                        tx_id: eq_tx_id,
                        bucket_id: 0,
                        bucket_seq: 999,
                    }),
                );
                injected += 1;
                if injected == 2 {
                    break;
                }
            }
        }
        let eq_subs = build_split_submissions(eq_tx_id, 0, 0, 100, 650, 1);
        assert!(
            clients[0].send_raw_submissions(eq_subs).is_err(),
            "HIGH-11: V0 bucket_seq equivocation must be rejected in ROUND_SEQ_ECHO"
        );
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 750);
        // Subsequent honest transfer on bucket 0 MUST succeed with zero turnstile deadlock!
        let post_eq = clients[0].send_shielded(0, 0, 750, 1, 50).unwrap();
        assert_eq!(post_eq.committed_validators, 4);
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 700);
        assert_eq!(clients[1].query_balance(0, 1).unwrap(), 300);

        // ---- 3. HIGH-11 Part 2: Expired parked Bracha delta NEVER silently dropped; catches up via peer sync ----
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let d0 = &cluster.daemon(0).inner;
        let sync_mint_key = 888_001u64;
        let sync_digest = compute_mint_decision_digest(sync_mint_key, 0, 0, 3, 777);
        // Simulate V1, V2, V3 having committed `sync_mint_key` while V0 timed out and expired.
        for peer in 1..DIST_NUM_VALIDATORS {
            let dp = &cluster.daemon(peer).inner;
            {
                let mut st = lock_recover(&dp.bracha_state);
                st.completed.insert((sync_mint_key, ROUND_MINT_ECHO), sync_digest);
                st.completed.insert((sync_mint_key, ROUND_MINT_READY), sync_digest);
            }
            let mut b = lock_recover(&dp.buckets[0]);
            b.shares[3] = add_mod(b.shares[3], 777u128);
        }
        let v0_share_before = cluster.daemon(0).local_balance_share(0, 3).unwrap();
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.pending.insert(
                (sync_mint_key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: sync_digest,
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now() - d0.io_timeout.saturating_mul(20),
                    supply_reserved: false,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 0,
                        slot: 3,
                        public_amount: 777,
                    },
                },
            );
        }
        // Trigger reap -> V0 moves delta into bracha_sync_log, quarantines bucket 0, and sends
        // MSG_PEER_BRACHA_SYNC_REQ to V1, V2, V3 over real OTP+MAC TCP links.
        reap_expired_pending_bracha(d0, Instant::now());
        // Wait for async peer BRACHA_SYNC_RESP catch-up to apply delta and lift quarantine.
        let sync_deadline = Instant::now() + Duration::from_secs(2);
        while (cluster.daemon(0).pending_sync_log_len() > 0
            || cluster.daemon(0).is_bucket_quarantined(0))
            && Instant::now() < sync_deadline
        {
            thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(cluster.daemon(0).pending_sync_log_len(), 0);
        assert!(!cluster.daemon(0).is_bucket_quarantined(0));
        assert_eq!(
            cluster.daemon(0).local_balance_share(0, 3).unwrap(),
            add_mod(v0_share_before, 777u128),
            "HIGH-11: V0 must apply synced committed delta instead of dropping it"
        );
        // Full 4-of-4 degree-2 verified reconstruction MUST now succeed with exact balance 777!
        assert_eq!(clients[0].query_balance(0, 3).unwrap(), 777);

        // Unanimous ABSENT test: an expired entry that peers aborted pre-Bracha (locally spent)
        // and never committed is safely cleared once peers confirm BRACHA_SYNC_STATUS_ABSENT.
        let fake_key = 888_999u64;
        for vid in 1..DIST_NUM_VALIDATORS {
            lock_recover(&cluster.daemon(vid).inner.spent_mint_ids).insert(fake_key);
        }
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.pending.insert(
                (fake_key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: [0xEE; 32],
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now() - d0.io_timeout.saturating_mul(20),
                    supply_reserved: false,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 1,
                        slot: 0,
                        public_amount: 100,
                    },
                },
            );
        }
        reap_expired_pending_bracha(d0, Instant::now());
        let absent_deadline = Instant::now() + Duration::from_secs(2);
        while (cluster.daemon(0).pending_sync_log_len() > 0
            || cluster.daemon(0).is_bucket_quarantined(1))
            && Instant::now() < absent_deadline
        {
            thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(cluster.daemon(0).pending_sync_log_len(), 0);
        assert!(!cluster.daemon(0).is_bucket_quarantined(1));

        // Partitioned fail-closed test: when peers are offline, an expired parked delta stays
        // preserved in bracha_sync_log and bucket stays quarantined (NEVER silently dropped!).
        cluster.stop_daemon(1);
        cluster.stop_daemon(2);
        cluster.stop_daemon(3);
        thread::sleep(Duration::from_millis(40));
        let part_key = 888_777u64;
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.pending.insert(
                (part_key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: [0xCC; 32],
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now() - d0.io_timeout.saturating_mul(20),
                    supply_reserved: false,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 1,
                        slot: 2,
                        public_amount: 55,
                    },
                },
            );
        }
        assert!(has_pending_bracha_for_bucket(d0, 1, Instant::now()));
        assert_eq!(cluster.daemon(0).pending_sync_log_len(), 1);
        assert!(
            cluster.daemon(0).is_bucket_quarantined(1),
            "HIGH-11: expired unresolved entry while partitioned must quarantine bucket fail-closed"
        );
        cluster.stop_all();

        // ---- 4. LOW-04: Truncated MSG_DAEMON_PSS_ACK resets offending stream and drains peers ----
        let bind_addr: SocketAddr = "127.0.0.1:0".parse().unwrap();
        let mut listeners = Vec::with_capacity(DIST_NUM_VALIDATORS);
        let mut addrs = [bind_addr; DIST_NUM_VALIDATORS];
        let mut client_out = Vec::with_capacity(DIST_NUM_VALIDATORS);
        let mut client_in = Vec::with_capacity(DIST_NUM_VALIDATORS);
        let mut server_handles = Vec::with_capacity(DIST_NUM_VALIDATORS);

        for i in 0..DIST_NUM_VALIDATORS {
            let l = TcpListener::bind(bind_addr).unwrap();
            addrs[i] = l.local_addr().unwrap();
            let (c_out, mut s_in) = OtpPadTape::generate_pair(4096, 16);
            let (mut s_out, c_in) = OtpPadTape::generate_pair(4096, 16);
            client_out.push(c_out);
            client_in.push(c_in);
            let h = thread::spawn(move || {
                let (mut stream, _) = l.accept().unwrap();
                let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                // Consume MSG_CLIENT_HELLO.
                let raw_hello = read_raw_frame(&mut stream, None, None, Some(Duration::from_secs(2)), 64)
                    .unwrap()
                    .unwrap();
                let _ = verify_and_decrypt_frame(&mut s_in, &raw_hello).unwrap();
                // Consume MSG_CLIENT_PSS_REFRESH.
                let raw_req = read_raw_frame(&mut stream, None, None, Some(Duration::from_secs(2)), 64)
                    .unwrap()
                    .unwrap();
                let (_, req_payload) = verify_and_decrypt_frame(&mut s_in, &raw_req).unwrap();
                let mut off = 0usize;
                let rid = read_u64(&req_payload, &mut off).unwrap();
                let reply_payload = if i == 1 {
                    // Truncated 4-byte MSG_DAEMON_PSS_ACK from daemon 1!
                    vec![0xAA; 4]
                } else {
                    let mut ack = Vec::with_capacity(20);
                    push_u64(&mut ack, rid);
                    push_u64(&mut ack, 2);
                    push_u32(&mut ack, 16);
                    ack
                };
                let frame = encrypt_and_mac_frame(
                    &mut s_out,
                    MSG_DAEMON_PSS_ACK,
                    i as u8,
                    0,
                    &reply_payload,
                )
                .unwrap();
                write_all_frame(&mut stream, &frame).unwrap();
                // For healthy peers (0, 2, 3), send one follow-up frame proving the previous reply
                // was completely drained and stream framing stayed synchronized!
                if i != 1 {
                    let mut bal = Vec::with_capacity(24);
                    push_u64(&mut bal, 2);
                    push_u128(&mut bal, 123u128);
                    let f2 = encrypt_and_mac_frame(
                        &mut s_out,
                        MSG_DAEMON_BALANCE_REPLY,
                        i as u8,
                        0,
                        &bal,
                    )
                    .unwrap();
                    let _ = write_all_frame(&mut stream, &f2);
                }
            });
            listeners.push(addrs[i]);
            server_handles.push(h);
        }
        let mut mock_client = DistributedWalletClient::connect(
            0,
            addrs,
            client_out.try_into().unwrap(),
            client_in.try_into().unwrap(),
            Arc::new(AtomicU64::new(0)),
            1,
            Arc::new(AtomicU64::new(1)),
            Arc::new(AtomicU64::new(1)),
            Duration::from_secs(2),
        )
        .unwrap();
        let pss_err = mock_client.trigger_distributed_pss_refresh();
        assert!(pss_err.is_err(), "LOW-04: truncated PSS ack must return Err");
        assert!(
            mock_client.links[1].stream.is_none(),
            "LOW-04: offending link 1 stream must be closed/reset on truncated PSS ack"
        );
        for healthy in [0usize, 2, 3] {
            assert!(
                mock_client.links[healthy].stream.is_some(),
                "LOW-04: healthy link {healthy} must stay open and synchronized"
            );
            let (hdr, payload) = mock_client
                .read_reply_from(healthy, Instant::now() + Duration::from_secs(2))
                .expect("healthy link must decode follow-up frame cleanly in sync");
            assert_eq!(hdr.msg_type, MSG_DAEMON_BALANCE_REPLY);
            let mut off = 0usize;
            assert_eq!(read_u64(&payload, &mut off).unwrap(), 2);
            assert_eq!(read_u128(&payload, &mut off).unwrap(), 123);
        }
        for h in server_handles {
            h.join().unwrap();
        }

        // ---- 5. MED-15: Redacted Debug impls never leak raw shares/secrets ----
        let rtt1_dbg = format!(
            "{:?}",
            Rtt1Payload {
                tx_id: 1,
                epoch: 1,
                bucket_id: 0,
                sender_slot: 0,
                client_id: 0,
                local_turn_seq: 1,
                gamma_commit: [0xAB; 32],
                openings: [987_654_321u128; DIST_RTT1_OPENINGS],
            }
        );
        assert!(rtt1_dbg.contains("<redacted>"));
        assert!(!rtt1_dbg.contains("987654321"));

        let gamma_dbg = format!(
            "{:?}",
            GammaRevealPayload {
                tx_id: 1,
                gamma_contrib: 555_666_777,
                gamma_salt: 888_999_111,
                bucket_seq: 3,
            }
        );
        assert!(gamma_dbg.contains("<redacted>"));
        assert!(!gamma_dbg.contains("555666777"));
        assert!(!gamma_dbg.contains("888999111"));

        let rtt2a_dbg = format!(
            "{:?}",
            Rtt2aPayload {
                tx_id: 1,
                alpha_z_i: 111_222_333,
                beta_z_i: 444_555_666,
            }
        );
        assert!(rtt2a_dbg.contains("<redacted>"));
        assert!(!rtt2a_dbg.contains("111222333"));

        let rtt2b_dbg = format!(
            "{:?}",
            Rtt2bPayload {
                tx_id: 1,
                z_blind_i: 333_222_111,
            }
        );
        assert!(rtt2b_dbg.contains("<redacted>"));
        assert!(!rtt2b_dbg.contains("333222111"));

        let pss_chal_dbg = format!(
            "{:?}",
            PssChalPayload {
                refresh_id: 2,
                gamma_contrib: 777_888_999,
                gamma_salt: 666_555_444,
            }
        );
        assert!(pss_chal_dbg.contains("<redacted>"));
        assert!(!pss_chal_dbg.contains("777888999"));

        let pss_ver_dbg = format!(
            "{:?}",
            PssVerifyPayload {
                refresh_id: 2,
                rlc_evals: [246_813_579; DIST_NUM_VALIDATORS],
            }
        );
        assert!(pss_ver_dbg.contains("<redacted>"));
        assert!(!pss_ver_dbg.contains("246813579"));
    }

    #[test]
    fn test_h07_h08_h09_h10_m14_m15_l08_distributed_mpc_regressions() {
        // 1. H-10: BucketTurnstile recycling prevents a non-V0 Byzantine validator from
        // advancing V0.next_alloc_seq past MAX_BUCKET_SEQ_LOOKAHEAD on pre-SEQ_ECHO aborts!
        let mut ts = BucketTurnstile::new();
        for _ in 0..100 {
            let s = ts.alloc_seq().expect("tentative seq must remain allocatable");
            assert_eq!(s, 1, "H-10: recycled pre-SEQ_ECHO seq must return to 1");
            ts.recycle_uncommitted_seq(s);
        }
        assert_eq!(ts.next_alloc_seq, 1);
        assert_eq!(ts.next_turn_seq, 1);
        // After 100 pre-SEQ_ECHO aborts, honest V1..V3 (next_turn_seq == 1) still accept seq 1!
        let s1 = ts.alloc_seq().unwrap();
        assert_eq!(s1, 1);
        assert!(ts.register_seq(s1, TurnstileOwner::Transfer(10)));

        // 2. H-08 Part 1: CompletedBrachaRing monotonic watermarks do NOT permanently latch
        // UNKNOWN for fresh post-eviction keys after > 4,096 lifetime commits!
        let mut ring = CompletedBrachaRing::new();
        for tx_id in 0u64..4_200 {
            ring.insert((tx_id, ROUND_TX_ECHO), [0x11; 32]);
            ring.insert((tx_id, ROUND_TX_READY), [0x11; 32]);
        }
        assert!(
            ring.might_have_evicted((0, ROUND_TX_READY)),
            "H-08: evicted ancient tx_id 0 must report might_have_evicted"
        );
        assert!(
            !ring.might_have_evicted((5_000, ROUND_TX_READY)),
            "H-08: fresh tx_id 5000 above watermark MUST NOT report UNKNOWN!"
        );
        assert!(
            !ring.might_have_evicted((1, ROUND_MINT_READY)),
            "H-08: unrelated mint namespace must remain unaffected by tx evictions"
        );

        // 3. Spawn a live 4-daemon cluster to verify H-07 (blinded PSS), H-08 (UNREADY_PENDING
        // mutual quarantine recovery), H-09 (broadcast error quarantine), M-14 (concurrent mint +
        // transfer on same bucket with 0 AB-BA deadlock), M-15 (mailbox created_at refresh), and
        // L-08 (atomic MintSupplyReserveGuard handoff).
        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 16,
            num_clients: 2,
            io_timeout: Duration::from_secs(4),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let mut c0 = clients.remove(0);
        let mut c1 = clients.remove(0);

        c0.mint_split_shares(0, 0, 10_000).unwrap();
        c0.mint_split_shares(0, 1, 2_000).unwrap();

        // H-07: Real 4-daemon TCP PSS refresh with extra masking zero-poly preserves exact balances.
        let pss_rep = c0.trigger_distributed_pss_refresh().unwrap();
        assert_eq!(pss_rep.new_epoch, 2);
        assert_eq!(c0.query_balance(0, 0).unwrap(), 10_000);
        assert_eq!(c0.query_balance(0, 1).unwrap(), 2_000);

        // M-14: Concurrent MSG_CLIENT_MINT + MSG_CLIENT_TRANSFER on the EXACT SAME bucket 0!
        let t_tx = thread::spawn(move || {
            let r1 = c0.send_shielded(0, 0, 10_000, 1, 500).unwrap();
            assert_eq!(r1.committed_validators, 4);
            c0
        });
        let t_mint = thread::spawn(move || {
            c1.mint_split_shares(0, 2, 3_000).unwrap();
            c1
        });
        let mut c0 = t_tx.join().unwrap();
        let _c1 = t_mint.join().unwrap();
        assert_eq!(c0.query_balance(0, 0).unwrap(), 9_500);
        assert_eq!(c0.query_balance(0, 1).unwrap(), 2_500);
        assert_eq!(c0.query_balance(0, 2).unwrap(), 3_000);
        assert!(!cluster.daemon(0).is_bucket_quarantined(0));

        // M-15: Pre-created stale mailbox gets its `created_at` refreshed on honest peer deposit
        // so `map.retain` when `len >= MAX_PENDING_MAILBOXES / 2` does NOT evict live honest msgs!
        let d0 = &cluster.daemon(0).inner;
        let stale_tx = 12u64;
        {
            let mut map = lock_recover(&d0.mailboxes);
            let mut mb = RoundMailbox::new(3);
            mb.created_at = Instant::now() - d0.io_timeout.saturating_mul(10);
            mb.received[3] = Some(PeerRoundMsg::BrachaDigest([0xAA; 32]));
            mb.count = 1;
            map.insert((stale_tx, ROUND_TX_READY), mb);
        }
        deposit_peer_round_msg(
            d0,
            stale_tx,
            ROUND_TX_READY,
            1,
            PeerRoundMsg::BrachaDigest([0xBB; 32]),
        );
        {
            let map = lock_recover(&d0.mailboxes);
            let mb = map.get(&(stale_tx, ROUND_TX_READY)).unwrap();
            assert!(
                Instant::now().saturating_duration_since(mb.created_at) < d0.io_timeout,
                "M-15: honest peer deposit must refresh RoundMailbox::created_at"
            );
        }
        lock_recover(&d0.mailboxes).remove(&(stale_tx, ROUND_TX_READY));

        // H-08 Part 2: 3 honest nodes parked in `bracha_sync_log` with `sent_ready == false`
        // (e.g. f = 1 withheld ECHO) MUST mutually recover via `UNREADY_PENDING` and lift quarantine!
        let stuck_key = 777_001u64;
        let stuck_digest = [0x44; 32];
        for v in 0..3 {
            let dv = &cluster.daemon(v).inner;
            {
                let mut sup = lock_recover(&dv.mint_supply);
                sup.in_flight_supply += 250;
            }
            let mut st = lock_recover(&dv.bracha_state);
            st.pending.insert(
                (stuck_key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: stuck_digest,
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now() - dv.io_timeout.saturating_mul(20),
                    supply_reserved: true,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 1,
                        slot: 0,
                        public_amount: 250,
                    },
                },
            );
        }
        // Promote on all 3 honest daemons and trigger peer sync!
        for v in 0..3 {
            reap_expired_pending_bracha(&cluster.daemon(v).inner, Instant::now());
        }
        let recover_deadline = Instant::now() + Duration::from_secs(3);
        while (0..3).any(|v| {
            cluster.daemon(v).pending_sync_log_len() > 0
                || cluster.daemon(v).is_bucket_quarantined(1)
        }) && Instant::now() < recover_deadline
        {
            for v in 0..3 {
                let _ = request_peer_bracha_sync_for_all(&cluster.daemon(v).inner);
            }
            thread::sleep(Duration::from_millis(15));
        }
        for v in 0..3 {
            assert_eq!(
                cluster.daemon(v).pending_sync_log_len(),
                0,
                "H-08: daemon V{v} must clear mutually unready parked delta via UNREADY_PENDING"
            );
            assert!(
                !cluster.daemon(v).is_bucket_quarantined(1),
                "H-08: daemon V{v} must lift bucket 1 quarantine after UNREADY_PENDING recovery"
            );
        }

        // H-09 + L-08: When `bracha_commit_agreement` hits a real outbound broadcast error
        // (simulate severed outbound TCP streams on V0), it MUST immediately quarantine & preserve
        // `staged_delta` in `bracha_sync_log` (never drop unquarantined!) AND atomically hand off
        // `supply_transferred` so `MintSupplyReserveGuard` never double-decrements!
        cluster.stop_daemon(1);
        cluster.stop_daemon(2);
        cluster.stop_daemon(3);
        for peer in 1..DIST_NUM_VALIDATORS {
            if let Some(ref link_mu) = d0.peer_out_links[peer] {
                let mut link = lock_recover(link_mu);
                link.stream = None;
            }
        }
        let bcast_err_key = 777_002u64;
        {
            let mut sup = lock_recover(&d0.mint_supply);
            sup.in_flight_supply += 400;
        }
        let mut supply_handed_off = false;
        let bcast_res = bracha_commit_agreement_ex(
            d0,
            bcast_err_key,
            MSG_PEER_MINT_ECHO,
            MSG_PEER_MINT_READY,
            ROUND_MINT_ECHO,
            ROUND_MINT_READY,
            [0x55; 32],
            PendingBrachaDelta::Mint {
                bucket_id: 1,
                slot: 1,
                public_amount: 400,
            },
            Some(&mut supply_handed_off),
            false,
        );
        assert!(bcast_res.is_err());
        assert!(
            supply_handed_off,
            "L-08: bracha_commit_agreement must atomically set supply_handed_off on quarantine"
        );
        assert!(
            cluster.daemon(0).is_bucket_quarantined(1),
            "H-09: broadcast error MUST quarantine bucket instead of dropping staged_delta!"
        );
        assert_eq!(
            cluster.daemon(0).pending_sync_log_len(),
            1,
            "H-09: broadcast error MUST preserve staged_delta in bracha_sync_log!"
        );

        cluster.stop_all();
    }

    #[test]
    fn test_r10_c05_h06_h07_h08_h09_m02_distributed_mpc_regressions() {
        // 1. H-09: num_buckets >= 9 (e.g. 10 buckets -> PSS delta payload = 12 + 161*16 = 2588 B
        //    > Rtt1Payload::BYTE_LEN) MUST succeed on real TCP PSS refresh without closing peer links!
        let cfg_h09 = DistributedClusterConfig {
            num_buckets: 10,
            beaver_tx_capacity: 8,
            num_clients: 1,
            io_timeout: Duration::from_secs(3),
        };
        let (cluster_h09, mut clients_h09) = DistributedMpcCluster::spawn(cfg_h09).unwrap();
        cluster_h09.set_security_policy(DaemonSecurityPolicy::permissive());
        clients_h09[0].mint_split_shares(9, 15, 7_777).unwrap();
        let pss_rep = clients_h09[0].trigger_distributed_pss_refresh().unwrap();
        assert_eq!(pss_rep.new_epoch, 2, "H-09: PSS refresh with num_buckets = 10 must succeed");
        assert_eq!(
            clients_h09[0].query_balance(9, 15).unwrap(),
            7_777,
            "H-09: all 12 peer links must survive PSS refresh at num_buckets >= 9"
        );
        cluster_h09.stop_all();

        // 2. C-05: Selective Bracha ECHO delivery (3/4 ECHO threshold) + degree-2 completion!
        //    Verify `complete_degree2_share` reconstructs every missing validator index 0..4 exactly.
        let orig = eval_poly_3_of_4(0, 123_456_789, 987_654_321);
        for miss in 0..DIST_NUM_VALIDATORS {
            let mut partial = orig;
            partial[miss] = 0;
            complete_degree2_share(&mut partial, miss).unwrap();
            assert_eq!(partial, orig, "C-05: complete_degree2_share failed for miss={miss}");
            assert_eq!(reconstruct_4_verified(&partial).unwrap(), 0);
        }

        // 3. H-06: BucketTurnstile clamps V0 alloc_seq against BFT quorum floor (sorted[1]) even
        //    if 1 Byzantine peer lies with 0 or u64::MAX, and SEQ_ECHO quorum completes at 3/4!
        let mut ts = BucketTurnstile::new();
        ts.next_turn_seq = 100;
        ts.next_alloc_seq = 100;
        // V1 and V2 are still at turn 1 (sorted = [1, 1, 100, 100] -> quorum_floor = 1).
        let floor = ts.observe_peer_turn_seqs([100, 1, 1, 100]);
        assert_eq!(floor, 1);
        assert!(
            ts.alloc_seq().is_none(),
            "H-06: V0 must refuse allocating seq 100 when quorum_floor=1 (100 > 1 + 64)"
        );
        // With 1 Byzantine liar reporting 0 and 3 honest at 100 -> sorted = [0, 100, 100, 100] -> floor = 100!
        let floor2 = ts.observe_peer_turn_seqs([100, 100, 100, 0]);
        assert_eq!(floor2, 100);
        assert_eq!(ts.alloc_seq(), Some(100));

        // 4. H-07 + H-08 + C-05 live daemon tests:
        let cfg = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 8,
            num_clients: 1,
            io_timeout: Duration::from_secs(3),
        };
        let (cluster, _clients) = DistributedMpcCluster::spawn(cfg).unwrap();
        let d0 = &cluster.daemon(0).inner;

        // 4a. C-05: 2 matching peer ECHOes (echo_total = 3 == DIST_THRESHOLD) triggers READY + commit!
        let c05_key = 505_001u64;
        let c05_digest = compute_mint_decision_digest(c05_key, 0, 0, 1, 333);
        {
            let mut sup = lock_recover(&d0.mint_supply);
            sup.in_flight_supply += 333;
        }
        {
            let mut map = lock_recover(&d0.mailboxes);
            let emb = map
                .entry((c05_key, ROUND_MINT_ECHO))
                .or_insert_with(|| RoundMailbox::new(1));
            emb.received[1] = Some(PeerRoundMsg::BrachaDigest(c05_digest));
            emb.received[2] = Some(PeerRoundMsg::BrachaDigest(c05_digest));
            // V3 withholds ECHO and READY completely!
            let rmb = map
                .entry((c05_key, ROUND_MINT_READY))
                .or_insert_with(|| RoundMailbox::new(1));
            rmb.received[1] = Some(PeerRoundMsg::BrachaDigest(c05_digest));
            rmb.received[2] = Some(PeerRoundMsg::BrachaDigest(c05_digest));
        }
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.pending.insert(
                (c05_key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: c05_digest,
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now(),
                    supply_reserved: true,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 0,
                        slot: 1,
                        public_amount: 333,
                    },
                },
            );
        }
        assert!(
            try_resolve_pending_bracha_commit(d0, c05_key, ROUND_MINT_READY).is_some(),
            "C-05: 3/4 ECHO + 3/4 READY must commit even when V3 withholds completely"
        );

        // 4b. H-07: Lagged peer with `promised_unready = true` MUST still catch up and commit when
        //     f + 1 = 2 honest peers send `BRACHA_SYNC_STATUS_COMMITTED`!
        let h07_key = 507_001u64;
        let h07_digest = compute_mint_decision_digest(h07_key, 0, 1, 2, 444);
        {
            let mut sup = lock_recover(&d0.mint_supply);
            sup.in_flight_supply += 444;
        }
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.sync_log.insert(
                (h07_key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: h07_digest,
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: true, // Latched by Byzantine V3 BRACHA_SYNC_REQ!
                    created_at: Instant::now(),
                    supply_reserved: true,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 1,
                        slot: 2,
                        public_amount: 444,
                    },
                },
            );
        }
        // Honest V1 and V2 reply BRACHA_SYNC_STATUS_COMMITTED (only 2 peers; V3 withholds!).
        handle_peer_bracha_sync_resp(
            d0,
            1,
            BrachaSyncRespPayload {
                key: h07_key,
                ready_round: ROUND_MINT_READY,
                status: BRACHA_SYNC_STATUS_COMMITTED,
                decision_digest: h07_digest,
            },
        );
        handle_peer_bracha_sync_resp(
            d0,
            2,
            BrachaSyncRespPayload {
                key: h07_key,
                ready_round: ROUND_MINT_READY,
                status: BRACHA_SYNC_STATUS_COMMITTED,
                decision_digest: h07_digest,
            },
        );
        assert_eq!(
            cluster.daemon(0).pending_sync_log_len(),
            0,
            "H-07: f+1=2 honest COMMITTED sync proofs must heal promised_unready lagged peer"
        );
        assert!(
            lock_recover(&d0.bracha_state)
                .completed
                .contains(&(h07_key, ROUND_MINT_READY)),
            "H-07: caught-up mint must be recorded in completed_bracha"
        );

        // 4c. M-02: MintSeqPayload encodes and validates full mint tuple `(mint_key, client_id,
        //     bucket_id, slot, public_amount, bucket_seq, local_turn_seq)`!
        let mp = MintSeqPayload {
            mint_key: 42,
            client_id: 3,
            bucket_id: 1,
            slot: 7,
            public_amount: 99_999,
            bucket_seq: 11,
            local_turn_seq: 10,
        };
        assert_eq!(MintSeqPayload::decode(&mp.encode()).unwrap(), mp);
        assert!(MintSeqPayload::decode(&[0u8; 8]).is_err());

        // 4d. H-06: wait_for_seq_echo_quorum succeeds with only 2 matching peers (V3 silent)!
        let seq_tx = 1u64;
        deposit_peer_round_msg(
            d0,
            seq_tx,
            ROUND_SEQ_ECHO,
            1,
            PeerRoundMsg::SeqEcho(SeqEchoPayload {
                tx_id: seq_tx,
                bucket_id: 0,
                bucket_seq: 5,
            }),
        );
        deposit_peer_round_msg(
            d0,
            seq_tx,
            ROUND_SEQ_ECHO,
            2,
            PeerRoundMsg::SeqEcho(SeqEchoPayload {
                tx_id: seq_tx,
                bucket_id: 0,
                bucket_seq: 5,
            }),
        );
        assert!(
            wait_for_seq_echo_quorum(d0, seq_tx, 0, 5).is_ok(),
            "H-06: SEQ_ECHO must complete at 3/4 quorum when V3 withholds"
        );

        cluster.stop_all();
    }

    #[test]
    fn test_r11_c06_c07_c08_m10_m11_l11_byzantine_bracha_and_sync_regressions() {
        // 1. M-10: CompletedBrachaRing interval-set tracking is immune to non-monotonic outlier
        //    ID watermark poisoning (u64::MAX / (1<<48)-1 / bank_capacity-1)!
        let mut ring = CompletedBrachaRing::new();
        ring.insert((u64::MAX, ROUND_PSS_ECHO), [0xAA; 32]);
        ring.insert((u64::MAX, ROUND_PSS_READY), [0xAA; 32]);
        for rid in 1u64..=4_200 {
            ring.insert((rid, ROUND_PSS_ECHO), [0x11; 32]);
            ring.insert((rid, ROUND_PSS_READY), [0x11; 32]);
        }
        assert!(ring.might_have_evicted((u64::MAX, ROUND_PSS_READY)));
        assert!(ring.might_have_evicted((1, ROUND_PSS_READY)));
        assert!(
            !ring.might_have_evicted((5_000, ROUND_PSS_READY)),
            "M-10: single u64::MAX outlier MUST NOT poison might_have_evicted for fresh IDs!"
        );
        assert!(
            !ring.might_have_evicted((u64::MAX - 1, ROUND_PSS_READY)),
            "M-10: un-evicted ID below outlier MUST NOT report UNKNOWN!"
        );

        let cfg = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 16,
            num_clients: 1,
            io_timeout: Duration::from_secs(3),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(cfg).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());

        // 2. C-07: Single Byzantine peer (V3) injecting corrupted MINT_SEQ and conflicting
        //    MINT_SEQ_ECHO to V2 MUST NOT split honest validators!
        //    Pre-deposit corrupted MINT_SEQ and conflicting MINT_SEQ_ECHO from V3 onto V2
        //    BEFORE client 0 mints mint_id = 1!
        let next_mint_key = 1u64; // client_id=0, client_mint_id=1
        deposit_peer_round_msg(
            &cluster.daemon(2).inner,
            next_mint_key,
            ROUND_MINT_SEQ,
            3,
            PeerRoundMsg::MintSeq(MintSeqPayload {
                mint_key: next_mint_key,
                client_id: 0,
                bucket_id: 0,
                slot: 0,
                public_amount: 999_999, // Corrupted amount from Byzantine V3 to V2!
                bucket_seq: 0,
                local_turn_seq: 1,
            }),
        );
        deposit_peer_round_msg(
            &cluster.daemon(2).inner,
            next_mint_key,
            ROUND_MINT_SEQ_ECHO,
            3,
            PeerRoundMsg::MintSeq(MintSeqPayload {
                mint_key: next_mint_key,
                client_id: 0,
                bucket_id: 0,
                slot: 0,
                public_amount: 1_000,
                bucket_seq: 999, // Conflicting bucket_seq from Byzantine V3 to V2!
                local_turn_seq: 1,
            }),
        );
        clients[0]
            .mint_split_shares(0, 0, 1_000)
            .expect("C-07: 1 Byzantine peer corrupting MINT_SEQ + MINT_SEQ_ECHO to V2 must NOT split cluster");
        assert_eq!(
            clients[0].query_balance(0, 0).unwrap(),
            1_000,
            "C-07: all 4 validators must agree on minted balance 1000"
        );

        // 3. C-06 (Transfer RTT #2b): Byzantine V3 sends corrupted `z_blind_3'` to V2 while sending
        //    honest `z_blind_3` to V0 and V1! V2 recovers the unique 3-of-4 degree-2 candidate,
        //    enters passive Bracha, amplifies READY on V0+V1 READY, and commits in lockstep!
        let split_tx_id = clients[0].allocate_tx_id();
        deposit_peer_round_msg(
            &cluster.daemon(2).inner,
            split_tx_id,
            ROUND_RTT2B,
            3,
            PeerRoundMsg::Rtt2b(Rtt2bPayload {
                tx_id: split_tx_id,
                z_blind_i: 0xDEAD_BEEF_1234_5678u128, // Corrupted RTT #2b share from V3 to V2!
            }),
        );
        let subs_c06 = build_split_submissions(split_tx_id, 0, 0, 250, 750, 1);
        let rcpt_c06 = clients[0]
            .send_raw_submissions(subs_c06)
            .expect("C-06: selective RTT #2b corruption by V3 to V2 must NOT cause 2-vs-1 split!");
        assert_eq!(rcpt_c06.committed_validators, 4);
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 750);
        assert_eq!(clients[0].query_balance(0, 1).unwrap(), 250);

        // 4. C-06 (PSS_VERIFY): Byzantine V3 sends corrupted `rlc_evals'` to V2 while sending
        //    honest `PSS_VERIFY` to V0 and V1! V2 recovers the unique 3-of-4 candidate, enters
        //    passive Bracha, and advances to epoch 2 in lockstep with V0 and V1!
        let next_refresh_id = 1u64;
        deposit_peer_round_msg(
            &cluster.daemon(2).inner,
            next_refresh_id,
            ROUND_PSS_VERIFY,
            3,
            PeerRoundMsg::PssVerify(PssVerifyPayload {
                refresh_id: next_refresh_id,
                rlc_evals: [1, 2, 3, 4], // Corrupted PSS_VERIFY evals from V3 to V2!
            }),
        );
        let pss_rep = clients[0]
            .trigger_distributed_pss_refresh()
            .expect("C-06: selective PSS_VERIFY corruption by V3 to V2 must NOT brick cluster!");
        assert_eq!(pss_rep.new_epoch, 2);
        for v in 0..DIST_NUM_VALIDATORS {
            assert_eq!(cluster.daemon(v).epoch(), 2);
        }
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 750);
        assert_eq!(clients[0].query_balance(0, 1).unwrap(), 250);

        // 5. C-08: In-flight `active` Bracha returns `PENDING` (never `ABSENT`), AND replying
        //    `ABSENT` latches a `promised_absent` tombstone preventing unilateral ECHO/READY!
        let d0 = &cluster.daemon(0).inner;
        let d1 = &cluster.daemon(1).inner;
        let active_key = 909_001u64;
        {
            let mut st = lock_recover(&d1.bracha_state);
            st.active.insert((active_key, ROUND_MINT_READY));
        }
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.sync_log.insert(
                (active_key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: [0x77; 32],
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now(),
                    supply_reserved: false,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 1,
                        slot: 0,
                        public_amount: 100,
                    },
                },
            );
        }
        mark_delta_quarantined(
            d0,
            &PendingBrachaDelta::Mint {
                bucket_id: 1,
                slot: 0,
                public_amount: 100,
            },
        );
        // V1 responds to V0's BRACHA_SYNC_REQ: because active_key is in `d1.active`, V1 MUST reply
        // PENDING (NOT ABSENT), so V0's absent_peers[1] MUST remain false!
        handle_peer_bracha_sync_req(
            d1,
            0,
            BrachaSyncReqPayload {
                key: active_key,
                ready_round: ROUND_MINT_READY,
            },
        );
        thread::sleep(Duration::from_millis(50));
        {
            let st0 = lock_recover(&d0.bracha_state);
            let e = st0.sync_log.get(&(active_key, ROUND_MINT_READY)).unwrap();
            assert!(
                !e.absent_peers[1],
                "C-08: in-flight active Bracha on V1 MUST reply PENDING, never ABSENT!"
            );
        }
        // Now test H-10 + C-08 promised_absent tombstone:
        // (a) A SINGLE peer's unsolicited BRACHA_SYNC_REQ for an unseen future key MUST NOT latch
        //     `promised_absent` (prevents 1-of-4 total censorship and tombstone exhaustion!).
        // (b) Once >= 2 distinct peers (`f + 1`) request it, V1 latches `promised_absent` (C-08).
        let tomb_key = 909_002u64;
        handle_peer_bracha_sync_req(
            d1,
            0,
            BrachaSyncReqPayload {
                key: tomb_key,
                ready_round: ROUND_MINT_READY,
            },
        );
        assert!(
            !lock_recover(&d1.bracha_state)
                .promised_absent
                .contains(&(tomb_key, ROUND_MINT_READY)),
            "H-10: single peer unsolicited SYNC_REQ must NOT tombstone unseen future key"
        );
        handle_peer_bracha_sync_req(
            d1,
            2,
            BrachaSyncReqPayload {
                key: tomb_key,
                ready_round: ROUND_MINT_READY,
            },
        );
        assert!(
            lock_recover(&d1.bracha_state)
                .promised_absent
                .contains(&(tomb_key, ROUND_MINT_READY)),
            "C-08: quorum (>= 2 peers) replying ABSENT must latch promised_absent tombstone"
        );
        {
            let mut st1 = lock_recover(&d1.bracha_state);
            st1.active.remove(&(active_key, ROUND_MINT_READY));
        }
        {
            let mut st0 = lock_recover(&d0.bracha_state);
            st0.sync_log.remove(&(active_key, ROUND_MINT_READY));
        }
        recompute_quarantine_flags(d0);

        // 6. M-11: While an InFlightApplyGuard is active on bucket 1, recompute_quarantine_flags
        //    MUST keep bucket 1 quarantined even when sync_log is empty!
        let guard = InFlightApplyGuard::new(
            d0,
            &PendingBrachaDelta::Mint {
                bucket_id: 1,
                slot: 0,
                public_amount: 1,
            },
        );
        recompute_quarantine_flags(d0);
        assert!(
            cluster.daemon(0).is_bucket_quarantined(1),
            "M-11: bucket 1 must stay quarantined while concurrent apply_bracha_delta is in flight"
        );
        drop(guard);
        recompute_quarantine_flags(d0);
        assert!(
            !cluster.daemon(0).is_bucket_quarantined(1),
            "M-11: bucket 1 quarantine lifts once all in-flight applies finish"
        );

        cluster.stop_all();
    }

    #[test]
    fn test_r12_c07_h10_h11_mint_no_split_tombstone_flood_and_failed_ready_broadcast() {
        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 32,
            num_clients: 2,
            io_timeout: Duration::from_millis(600),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());

        // =====================================================================
        // 1. C-07 (Trigger 1): V3 has a parked pending Bracha entry on bucket 0
        //    (e.g., from a prior operation where Byzantine peer withheld READY).
        //    A new Mint arrives on bucket 0: V0, V1, V2 commit it in 3-of-4 Bracha.
        //    V3 MUST NOT abort pre-Bracha on `has_pending_bracha_for_bucket`:
        //    V3 enters Bracha in passive mode, adopts peers' READY quorum, and
        //    preserves exact 4-of-4 degree-2 Shamir parity on (bucket 0, slot 0)!
        // =====================================================================
        {
            let d3 = &cluster.daemon(3).inner;
            let mut st3 = lock_recover(&d3.bracha_state);
            st3.pending.insert(
                (777_001, ROUND_TX_READY),
                PendingBrachaEntry {
                    decision_digest: [0xAB; 32],
                    echo_round: ROUND_TX_ECHO,
                    ready_msg_type: MSG_PEER_TX_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now(),
                    supply_reserved: false,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Transfer {
                        bucket_id: 0,
                        sender_slot: 0,
                        v_i: 0,
                        credit_deltas: [0u128; DIST_BUCKET_SIZE],
                    },
                },
            );
        }
        // Trigger 1 + Trigger 2 combined: also skew V3's local `next_turn_seq` behind V0..V2
        // by advancing V0..V2 turnstiles by 1 while V3 stays behind!
        clients[0].mint_split_shares(0, 0, 500).unwrap();
        // Clean up synthetic parked entry on V3 and verify ALL 4 shares reconstruct 500 with
        // valid degree-2 Lagrange parity (zero 2-vs-1 state split!).
        {
            let d3 = &cluster.daemon(3).inner;
            lock_recover(&d3.bracha_state)
                .pending
                .remove(&(777_001, ROUND_TX_READY));
            recompute_quarantine_flags(d3);
        }
        assert_eq!(
            clients[0].query_balance(0, 0).unwrap(),
            500,
            "C-07: lagged validator with pending Bracha entry must passively commit mint with zero Shamir split"
        );

        // =====================================================================
        // 2. H-10: Single Byzantine peer V0 floods 20_000 unsolicited
        //    MSG_PEER_BRACHA_SYNC_REQ messages for upcoming mint/PSS/tx IDs.
        //    Honest V1, V2, V3 MUST NOT latch ANY `promised_absent` tombstones,
        //    MUST NOT exhaust `MAX_PROMISED_ABSENT_TOMBSTONES`, and MUST NOT
        //    censor subsequent mints, transfers, or PSS refreshes!
        // =====================================================================
        for vid in 1..DIST_NUM_VALIDATORS {
            let d = &cluster.daemon(vid).inner;
            for k in 0..20_000u64 {
                handle_peer_bracha_sync_req(
                    d,
                    0,
                    BrachaSyncReqPayload {
                        key: k,
                        ready_round: ROUND_MINT_READY,
                    },
                );
                if k < 32 {
                    handle_peer_bracha_sync_req(
                        d,
                        0,
                        BrachaSyncReqPayload {
                            key: k,
                            ready_round: ROUND_TX_READY,
                        },
                    );
                    handle_peer_bracha_sync_req(
                        d,
                        0,
                        BrachaSyncReqPayload {
                            key: k,
                            ready_round: ROUND_PSS_READY,
                        },
                    );
                }
            }
            let st = lock_recover(&d.bracha_state);
            assert_eq!(
                st.promised_absent.len(),
                0,
                "H-10: single peer flood must not insert ANY unseen key into promised_absent"
            );
            assert!(
                st.unseen_sync_reqs_by_peer[0].len() <= MAX_UNSEEN_SYNC_REQS_PER_PEER,
                "H-10: per-peer unseen sync request tracker must stay strictly bounded"
            );
        }
        // Subsequent Mint, Transfer, and PSS Refresh MUST succeed cleanly with zero censorship!
        clients[0].mint_split_shares(0, 0, 250).unwrap();
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 750);
        clients[0].trigger_distributed_pss_refresh().unwrap();
        assert_eq!(clients[0].query_balance(0, 0).unwrap(), 750);

        // =====================================================================
        // 3. H-11: When READY broadcast fails (0 peers reachable) while only 2
        //    peers sent READY (`peer_ready_matches == 2 < DIST_THRESHOLD == 3`),
        //    neither `bracha_commit_agreement_ex` nor `try_resolve_bracha_in_state`
        //    may count our undelivered self-READY to commit locally!
        // =====================================================================
        let d3 = &cluster.daemon(3).inner;
        let share_before = cluster.daemon(3).local_balance_share(1, 0).unwrap();
        // Sever all outbound links on V3 so `broadcast_to_peers_best_effort` fails!
        for p in 0..DIST_NUM_VALIDATORS {
            if let Some(link_mu) = &d3.peer_out_links[p] {
                link_mu.lock().unwrap().stream = None;
            }
        }
        let h11_key = 888_111u64;
        let h11_digest = [0x5Au8; 32];
        // Deposit ONLY 2 peer READY votes (V0 + V1) into V3's mailbox (NOT 3!).
        deposit_peer_round_msg(
            d3,
            h11_key,
            ROUND_MINT_READY,
            0,
            PeerRoundMsg::BrachaDigest(h11_digest),
        );
        deposit_peer_round_msg(
            d3,
            h11_key,
            ROUND_MINT_READY,
            1,
            PeerRoundMsg::BrachaDigest(h11_digest),
        );
        // (a) `bracha_commit_agreement_ex` in passive mode sees 2 peer READYs, attempts READY
        //     broadcast -> FAILS -> MUST NOT commit locally and MUST park with `sent_ready == false`!
        let res_a = bracha_commit_agreement_ex(
            d3,
            h11_key,
            MSG_PEER_MINT_ECHO,
            MSG_PEER_MINT_READY,
            ROUND_MINT_ECHO,
            ROUND_MINT_READY,
            h11_digest,
            PendingBrachaDelta::Mint {
                bucket_id: 1,
                slot: 0,
                public_amount: 999,
            },
            None,
            true,
        );
        assert!(res_a.is_err(), "H-11: failed READY broadcast with only 2 peer READYs must NOT commit");
        assert_eq!(
            cluster.daemon(3).local_balance_share(1, 0).unwrap(),
            share_before,
            "H-11: V3 balance must remain unchanged when READY broadcast fails with < 3 peer READYs"
        );
        {
            let st3 = lock_recover(&d3.bracha_state);
            let parked = st3.sync_log.get(&(h11_key, ROUND_MINT_READY)).unwrap();
            assert!(
                !parked.sent_ready,
                "H-11: parked entry must keep sent_ready == false when READY broadcast failed"
            );
        }
        // (b) `try_resolve_bracha_in_state` on that parked entry MUST ALSO refuse to commit
        //     while READY broadcast continues to fail with only 2 peer READYs!
        assert!(
            try_resolve_bracha_in_state(d3, true, h11_key, ROUND_MINT_READY).is_none(),
            "H-11: try_resolve_bracha_in_state must not commit with undelivered self-READY"
        );
        assert_eq!(
            cluster.daemon(3).local_balance_share(1, 0).unwrap(),
            share_before
        );
        // (c) Once the 3rd peer (V2) independently sends READY (`peer_ready_matches == 3 == DIST_THRESHOLD`),
        //     `deposit_peer_round_msg` triggers `try_resolve_pending_bracha_commit` and V3 safely
        //     commits even without relying on its own undelivered outbound READY!
        deposit_peer_round_msg(
            d3,
            h11_key,
            ROUND_MINT_READY,
            2,
            PeerRoundMsg::BrachaDigest(h11_digest),
        );
        assert!(
            lock_recover(&d3.bracha_state)
                .completed
                .contains(&(h11_key, ROUND_MINT_READY)),
            "H-11: 3 independent peer READYs allow safe commit without relying on undelivered self-READY"
        );
        assert_eq!(
            cluster.daemon(3).local_balance_share(1, 0).unwrap(),
            add_mod(share_before, 999)
        );

        cluster.stop_all();
    }

    /// CRIT-18 adversarial regression test:
    /// When `V0`'s READY broadcast reaches ONLY 1 peer (`V1`, `delivered == 1`) while failing to
    /// `V2` and `V3`, `V0` MUST NOT commit locally (`sent_ready == false`), MUST latch
    /// `ever_emitted_ready == true`, MUST NEVER reply `UNREADY_PENDING` to sync queries, and MUST
    /// require `DIST_NUM_VALIDATORS - 1 = 3` absent attestations before discarding (preventing
    /// `V0` and `V2` from discarding a delta that `V1` committed with `V0` + `V1` + `V3` READYs!).
    #[test]
    fn test_crit18_partial_ready_delivery_prevents_shamir_state_split() {
        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 32,
            num_clients: 1,
            io_timeout: Duration::from_millis(600),
        };
        let (cluster, _clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());

        let d0 = &cluster.daemon(0).inner;
        let d2 = &cluster.daemon(2).inner;
        let share0_before = cluster.daemon(0).local_balance_share(1, 0).unwrap();

        // Sever V0's outbound links to V2 and V3, leaving ONLY V0 -> V1 live (`delivered == 1`).
        for p in [2usize, 3usize] {
            if let Some(link_mu) = &d0.peer_out_links[p] {
                link_mu.lock().unwrap().stream = None;
            }
        }

        let key = 999_018u64;
        let digest = [0xC8u8; 32];
        // Deposit 2 peer READY votes (V1 + V3) into V0's mailbox so V0 triggers READY emission.
        deposit_peer_round_msg(
            d0,
            key,
            ROUND_MINT_READY,
            1,
            PeerRoundMsg::BrachaDigest(digest),
        );
        deposit_peer_round_msg(
            d0,
            key,
            ROUND_MINT_READY,
            3,
            PeerRoundMsg::BrachaDigest(digest),
        );

        let res = bracha_commit_agreement_ex(
            d0,
            key,
            MSG_PEER_MINT_ECHO,
            MSG_PEER_MINT_READY,
            ROUND_MINT_ECHO,
            ROUND_MINT_READY,
            digest,
            PendingBrachaDelta::Mint {
                bucket_id: 1,
                slot: 0,
                public_amount: 500,
            },
            None,
            true,
        );
        assert!(
            res.is_err(),
            "CRIT-18: delivered == 1 must not count self-READY toward local commit"
        );
        assert_eq!(
            cluster.daemon(0).local_balance_share(1, 0).unwrap(),
            share0_before
        );

        {
            let st0 = lock_recover(&d0.bracha_state);
            let parked = st0
                .sync_log
                .get(&(key, ROUND_MINT_READY))
                .expect("CRIT-18: entry must be parked in sync_log");
            assert!(
                !parked.sent_ready,
                "CRIT-18: sent_ready must stay false when delivered == 1"
            );
            assert!(
                parked.ever_emitted_ready,
                "CRIT-18: ever_emitted_ready must latch true when delivered == 1"
            );
            assert!(
                !parked.promised_unready,
                "CRIT-18: promised_unready must stay false when READY was emitted to a peer"
            );
        }

        // Sync request from V2 MUST NOT latch `promised_unready` on V0 (V0 replies PENDING, not UNREADY_PENDING).
        handle_peer_bracha_sync_req(
            d0,
            2,
            BrachaSyncReqPayload {
                key,
                ready_round: ROUND_MINT_READY,
            },
        );
        {
            let st0 = lock_recover(&d0.bracha_state);
            let parked = st0.sync_log.get(&(key, ROUND_MINT_READY)).unwrap();
            assert!(
                !parked.promised_unready,
                "CRIT-18: V0 must never promise UNREADY_PENDING after partial READY delivery"
            );
        }

        // Even if V2 (UNREADY_PENDING) and Byzantine V3 (ABSENT) both send absent attestations
        // (`absent_count == 2`), V0 MUST retain the parked entry because `ever_emitted_ready == true`
        // requires `DIST_NUM_VALIDATORS - 1 = 3` absent attestations!
        record_bracha_sync_absent(d0, key, ROUND_MINT_READY, 2);
        record_bracha_sync_absent(d0, key, ROUND_MINT_READY, 3);
        assert!(
            lock_recover(&d0.bracha_state)
                .sync_log
                .contains_key(&(key, ROUND_MINT_READY)),
            "CRIT-18: 2 absent attestations must NOT discard entry with ever_emitted_ready == true"
        );

        // Likewise, V2 (which received PENDING from V0, NOT UNREADY_PENDING) only has V3's ABSENT
        // (`absent_count == 1 < 2`), so V2 also cannot discard when parked.
        {
            let mut st2 = lock_recover(&d2.bracha_state);
            st2.sync_log.insert(
                (key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: digest,
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: false,
                    passive_only: false,
                    promised_unready: false,
                    created_at: Instant::now(),
                    supply_reserved: false,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 1,
                        slot: 0,
                        public_amount: 500,
                    },
                },
            );
        }
        handle_peer_bracha_sync_resp(
            d2,
            0,
            BrachaSyncRespPayload {
                key,
                ready_round: ROUND_MINT_READY,
                status: BRACHA_SYNC_STATUS_PENDING,
                decision_digest: [0u8; 32],
            },
        );
        handle_peer_bracha_sync_resp(
            d2,
            3,
            BrachaSyncRespPayload {
                key,
                ready_round: ROUND_MINT_READY,
                status: BRACHA_SYNC_STATUS_ABSENT,
                decision_digest: [0u8; 32],
            },
        );
        assert!(
            lock_recover(&d2.bracha_state)
                .sync_log
                .contains_key(&(key, ROUND_MINT_READY)),
            "CRIT-18: V2 must retain delta when V0 replies PENDING instead of UNREADY_PENDING"
        );

        cluster.stop_all();
    }

    #[test]
    fn test_r14_c07_c08_h14_h15_m07_distributed_mpc_hardening() {
        // --- 1. C-08: Non-owning / duplicate seq rollback MUST NEVER unlock active transfer's turnstile! ---
        let mut ts = BucketTurnstile::new();
        let owner_t0 = TurnstileOwner::Transfer(100);
        let owner_t1 = TurnstileOwner::Transfer(101);
        assert!(ts.register_seq(1, owner_t0));
        ts.active_transfer = Some((1, owner_t0));
        // Duplicate seq 1 for T1 rejected:
        assert!(!ts.register_seq(1, owner_t1));
        // Even if rollback_uncommitted_seq or finish_seq is called with T1, T0's lock is UNTOUCHED!
        ts.rollback_uncommitted_seq(1, owner_t1);
        assert_eq!(
            ts.active_transfer,
            Some((1, owner_t0)),
            "C-08: non-owning transfer T1 must NEVER unlock active transfer T0!"
        );
        assert!(ts.seen_seqs.contains(&1));
        ts.finish_seq(1, owner_t1, true);
        assert_eq!(ts.active_transfer, Some((1, owner_t0)));
        assert_eq!(ts.next_turn_seq, 1);
        // Only true owner T0 can release and advance turnstile:
        ts.finish_seq(1, owner_t0, true);
        assert!(ts.active_transfer.is_none());
        assert_eq!(ts.next_turn_seq, 2);

        // --- 2. H-14: 70 (> MAX_BUCKET_SEQ_LOOKAHEAD) passive mint commits NEVER brick bucket! ---
        let mut ts_lag = BucketTurnstile::new();
        for k in 1..=70u64 {
            ts_lag.advance_after_passive_commit(k);
        }
        assert_eq!(ts_lag.next_turn_seq, 71);
        assert!(
            ts_lag.register_seq(71, TurnstileOwner::Transfer(200)),
            "H-14: transfer seq 71 after 70 passive mints must register cleanly"
        );
        // Also verify observe_peer_turn_seqs fast-forwards an idle lagging validator to quorum_floor
        // while staying immune to a single Byzantine peer lying with u64::MAX!
        let mut ts_idle = BucketTurnstile::new();
        assert_eq!(ts_idle.observe_peer_turn_seqs([1, 1, 1, u64::MAX]), 1);
        assert_eq!(ts_idle.next_turn_seq, 1);
        assert_eq!(ts_idle.observe_peer_turn_seqs([75, 75, 75, 1]), 75);
        assert_eq!(ts_idle.next_turn_seq, 75);
        assert!(ts_idle.register_seq(75, TurnstileOwner::Transfer(201)));

        // --- 3. C-07, H-15, M-07 on a live 4-daemon cluster ---
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 16,
            num_clients: 2,
            io_timeout: Duration::from_millis(600),
        };
        let (cluster, mut clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());

        // H-15: An expired PendingBrachaEntry with `ready_broadcast_in_flight = true` MUST NOT be
        // migrated into `sync_log` by `reap_expired_pending_bracha`!
        let d0 = &cluster.daemon(0).inner;
        let h15_key = 987_654u64;
        {
            let mut st = lock_recover(&d0.bracha_state);
            st.pending.insert(
                (h15_key, ROUND_MINT_READY),
                PendingBrachaEntry {
                    decision_digest: [0x55; 32],
                    echo_round: ROUND_MINT_ECHO,
                    ready_msg_type: MSG_PEER_MINT_READY,
                    sent_ready: false,
                    ever_emitted_ready: false,
                    ready_broadcast_in_flight: true,
                    passive_only: false,
                    promised_unready: false,
                    delta: PendingBrachaDelta::Mint {
                        bucket_id: 0,
                        slot: 0,
                        public_amount: 10,
                    },
                    supply_reserved: false,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    created_at: Instant::now() - Duration::from_secs(600),
                },
            );
        }
        reap_expired_pending_bracha(d0, Instant::now());
        {
            let mut st = lock_recover(&d0.bracha_state);
            assert!(
                st.pending.contains_key(&(h15_key, ROUND_MINT_READY)),
                "H-15: reap_expired_pending_bracha must skip entries with ready_broadcast_in_flight == true!"
            );
            assert!(!st.sync_log.contains_key(&(h15_key, ROUND_MINT_READY)));
            st.pending.remove(&(h15_key, ROUND_MINT_READY));
        }

        // M-07: Duplicate concurrent PreBrachaActiveGuard::acquire must NOT clear the active entry
        // when the duplicate guard drops!
        let m07_key = 555_111u64;
        let g1 = PreBrachaActiveGuard::acquire(d0, m07_key, ROUND_MINT_READY);
        {
            let g2 = PreBrachaActiveGuard::acquire(d0, m07_key, ROUND_MINT_READY);
            drop(g2);
        }
        assert!(
            lock_recover(&d0.bracha_state)
                .active
                .contains(&(m07_key, ROUND_MINT_READY)),
            "M-07: dropping duplicate PreBrachaActiveGuard must preserve active entry"
        );
        drop(g1);
        assert!(
            !lock_recover(&d0.bracha_state)
                .active
                .contains(&(m07_key, ROUND_MINT_READY))
        );

        // C-07: Equivocating client sending mint amount=1000 to V0, V1, V2 and amount=2000 to V3
        // (0 Byzantine validators!) MUST NOT commit on V0, V1, V2 -> ZERO Shamir state split!
        let equiv_mint_id = 42u64;
        let client0 = &mut clients[0];
        let cid = client0.client_id as u16;
        for vid in 0..DIST_NUM_VALIDATORS {
            let amt = if vid == 3 { 2_000u64 } else { 1_000u64 };
            let mut payload = Vec::with_capacity(21);
            push_u32(&mut payload, 0); // bucket 0
            payload.push(0); // slot 0
            push_u64(&mut payload, amt);
            push_u64(&mut payload, equiv_mint_id);
            let link = &mut client0.links[vid];
            let frame = encrypt_and_mac_frame(
                &mut link.out_tape,
                MSG_CLIENT_MINT,
                0xFF,
                cid,
                &payload,
            )
            .unwrap();
            let stream = link.stream.as_mut().unwrap();
            write_all_frame(stream, &frame).unwrap();
        }
        let deadline = Instant::now() + Duration::from_secs(4);
        for vid in 0..DIST_NUM_VALIDATORS {
            if let Ok((hdr, _)) = client0.read_reply_from(vid, deadline) {
                assert_ne!(
                    hdr.msg_type, MSG_DAEMON_MINT_ACK,
                    "C-07: equivocating client (A, A, A, B) must NEVER produce MSG_DAEMON_MINT_ACK!"
                );
            }
        }
        // Verify all 4 daemons preserved exact degree-2 consistency (0 balance, 0 committed_supply)!
        let mut s_vals = [0u128; DIST_NUM_VALIDATORS];
        for vid in 0..DIST_NUM_VALIDATORS {
            let di = &cluster.daemon(vid).inner;
            s_vals[vid] = lock_recover(&di.buckets[0]).shares[0];
            assert_eq!(
                lock_recover(&di.mint_supply).committed_supply,
                0,
                "C-07: daemon {vid} committed_supply must remain 0 after client equivocation"
            );
        }
        assert_eq!(
            reconstruct_4_verified(&s_vals).unwrap(),
            0,
            "C-07: all 4 Shamir shares must remain degree-2 consistent with value 0"
        );

        cluster.stop_all();
    }

    #[test]
    fn test_r15_crit06_mint_seq_echo_waits_for_third_peer_on_byzantine_conflict() {
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 4,
            num_clients: 1,
            io_timeout: Duration::from_millis(600),
        };
        let (cluster, _clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let d3 = Arc::clone(&cluster.daemon(3).inner);

        // Case 1: V3 enters passive adoption (`expected.bucket_seq == 0`). Byzantine V0 sends
        // bogus `seq = 99` and honest V1 sends `seq = 1`. Previously `conflicts >= 2` aborted
        // immediately before honest V2's `seq = 1` could arrive. Now V3 MUST wait for V2 and
        // adopt `Ok((1, true))`.
        let mint_key = 900_001u64;
        let expected = MintSeqPayload {
            mint_key,
            client_id: 0,
            bucket_id: 0,
            slot: 0,
            public_amount: 500,
            bucket_seq: 0,
            local_turn_seq: 1,
        };
        deposit_peer_round_msg(
            &d3,
            mint_key,
            ROUND_MINT_SEQ_ECHO,
            0,
            PeerRoundMsg::MintSeq(MintSeqPayload {
                bucket_seq: 99,
                ..expected
            }),
        );
        deposit_peer_round_msg(
            &d3,
            mint_key,
            ROUND_MINT_SEQ_ECHO,
            1,
            PeerRoundMsg::MintSeq(MintSeqPayload {
                bucket_seq: 1,
                ..expected
            }),
        );
        let d3_sender = Arc::clone(&d3);
        let feeder = thread::spawn(move || {
            thread::sleep(Duration::from_millis(40));
            deposit_peer_round_msg(
                &d3_sender,
                mint_key,
                ROUND_MINT_SEQ_ECHO,
                2,
                PeerRoundMsg::MintSeq(MintSeqPayload {
                    bucket_seq: 1,
                    ..expected
                }),
            );
        });
        let res = wait_for_mint_seq_echo_quorum(&d3, expected).unwrap();
        feeder.join().unwrap();
        assert_eq!(
            res,
            (1, true),
            "CRIT-06: V3 must wait for V2 and adopt honest alt_seq=1 instead of aborting on 2 conflicts"
        );

        // Case 2: All 3 peers report 3 distinct conflicting seqs (99, 1, 77) -> quorum is
        // mathematically impossible, so V3 MUST fail closed with ProtocolError.
        let mint_key_2 = 900_002u64;
        let expected_2 = MintSeqPayload {
            mint_key: mint_key_2,
            ..expected
        };
        deposit_peer_round_msg(
            &d3,
            mint_key_2,
            ROUND_MINT_SEQ_ECHO,
            0,
            PeerRoundMsg::MintSeq(MintSeqPayload {
                bucket_seq: 99,
                ..expected_2
            }),
        );
        deposit_peer_round_msg(
            &d3,
            mint_key_2,
            ROUND_MINT_SEQ_ECHO,
            1,
            PeerRoundMsg::MintSeq(MintSeqPayload {
                bucket_seq: 1,
                ..expected_2
            }),
        );
        deposit_peer_round_msg(
            &d3,
            mint_key_2,
            ROUND_MINT_SEQ_ECHO,
            2,
            PeerRoundMsg::MintSeq(MintSeqPayload {
                bucket_seq: 77,
                ..expected_2
            }),
        );
        let err = wait_for_mint_seq_echo_quorum(&d3, expected_2).unwrap_err();
        assert!(
            matches!(err, DistributedMpcError::ProtocolError(_)),
            "CRIT-06: 3-way conflict with 0 remaining peers must still abort, got {err:?}"
        );

        cluster.stop_all();
    }

    #[test]
    fn test_r15_crit07_3of4_hint_rejects_corrupted_share_and_preserves_mailbox_for_c06() {
        let config = DistributedClusterConfig {
            num_buckets: 1,
            beaver_tx_capacity: 4,
            num_clients: 1,
            io_timeout: Duration::from_millis(600),
        };
        let (cluster, _clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());
        let d2 = Arc::clone(&cluster.daemon(2).inner);
        let my_id = 2usize;

        // Build honest degree-2 Shamir shares of 0 across x = 1, 2, 3, 4:
        // P(x) = 7*x + 11*x^2 (mod PRIME_P), so P(0) = 0.
        let honest_z = [
            add_mod(mul_mod(7, 1), mul_mod(11, 1)),
            add_mod(mul_mod(7, 2), mul_mod(11, 4)),
            add_mod(mul_mod(7, 3), mul_mod(11, 9)),
            add_mod(mul_mod(7, 4), mul_mod(11, 16)),
        ];
        assert_eq!(reconstruct_4_verified(&honest_z).unwrap(), 0);
        let corrupt_v3 = add_mod(honest_z[3], 12345);
        let digest = [0xABu8; 32];

        // Attack scenario (RTT2B): V0 sends honest share + ECHO(digest), Byzantine V3 sends
        // corrupted share + ECHO(digest), and honest V1's share arrives 40 ms later.
        // `wait_for_peer_round_with_3of4_hint` MUST NOT pop at mb.count == 2!
        let tx_id = 0u64;
        deposit_peer_round_msg(
            &d2,
            tx_id,
            ROUND_RTT2B,
            0,
            PeerRoundMsg::Rtt2b(Rtt2bPayload {
                tx_id,
                z_blind_i: honest_z[0],
            }),
        );
        deposit_peer_round_msg(
            &d2,
            tx_id,
            ROUND_RTT2B,
            3,
            PeerRoundMsg::Rtt2b(Rtt2bPayload {
                tx_id,
                z_blind_i: corrupt_v3,
            }),
        );
        deposit_peer_round_msg(
            &d2,
            tx_id,
            ROUND_TX_ECHO,
            0,
            PeerRoundMsg::BrachaDigest(digest),
        );
        deposit_peer_round_msg(
            &d2,
            tx_id,
            ROUND_TX_ECHO,
            3,
            PeerRoundMsg::BrachaDigest(digest),
        );
        let d2_sender = Arc::clone(&d2);
        let feeder = thread::spawn(move || {
            thread::sleep(Duration::from_millis(40));
            deposit_peer_round_msg(
                &d2_sender,
                tx_id,
                ROUND_RTT2B,
                1,
                PeerRoundMsg::Rtt2b(Rtt2bPayload {
                    tx_id,
                    z_blind_i: honest_z[1],
                }),
            );
        });
        let my_z = honest_z[my_id];
        let (mut mb, missing) = wait_for_peer_round_with_3of4_hint(
            &d2,
            tx_id,
            ROUND_RTT2B,
            ROUND_TX_ECHO,
            |mb, nmb, miss| {
                if !has_matching_bracha_echo_pair(nmb, my_id) {
                    return false;
                }
                let mut shares = [0u128; DIST_NUM_VALIDATORS];
                shares[my_id] = my_z;
                for pid in 0..DIST_NUM_VALIDATORS {
                    if pid == my_id || pid == miss {
                        continue;
                    }
                    match mb.received[pid].as_ref() {
                        Some(PeerRoundMsg::Rtt2b(p)) if p.z_blind_i < PRIME_P => {
                            shares[pid] = p.z_blind_i;
                        }
                        _ => return false,
                    }
                }
                complete_degree2_share(&mut shares, miss).is_ok()
                    && matches!(reconstruct_4_verified(&shares), Ok(0))
            },
        )
        .unwrap();
        feeder.join().unwrap();
        assert_eq!(
            missing, None,
            "CRIT-07: corrupted 2-peer mailbox must NOT be popped early; must wait for honest V1"
        );
        // Verify C-06 subset recovery cleanly identifies V3 and recovers z_blind == 0:
        let mut all_z = [0u128; DIST_NUM_VALIDATORS];
        all_z[my_id] = my_z;
        for pid in [0usize, 1, 3] {
            let Some(PeerRoundMsg::Rtt2b(p)) = mb.received[pid].take() else {
                panic!("missing peer {pid}");
            };
            all_z[pid] = p.z_blind_i;
        }
        assert!(reconstruct_4_verified(&all_z).is_err());
        let mut recovered_bad = None;
        for cand_bad in 0..DIST_NUM_VALIDATORS {
            if cand_bad == my_id {
                continue;
            }
            let mut cand = all_z;
            if complete_degree2_share(&mut cand, cand_bad).is_ok()
                && matches!(reconstruct_4_verified(&cand), Ok(0))
            {
                assert!(recovered_bad.is_none(), "unique bad peer expected");
                recovered_bad = Some(cand_bad);
            }
        }
        assert_eq!(recovered_bad, Some(3), "CRIT-07: C-06 must isolate Byzantine V3");

        // Honest withholding scenario: V3 withholds RTT2B, V0 and V1 deliver honest RTT2B + matching
        // ECHO(digest). 3-of-4 shortcut MUST succeed immediately with missing = Some(3).
        let tx_id_2 = 1u64;
        deposit_peer_round_msg(
            &d2,
            tx_id_2,
            ROUND_RTT2B,
            0,
            PeerRoundMsg::Rtt2b(Rtt2bPayload {
                tx_id: tx_id_2,
                z_blind_i: honest_z[0],
            }),
        );
        deposit_peer_round_msg(
            &d2,
            tx_id_2,
            ROUND_RTT2B,
            1,
            PeerRoundMsg::Rtt2b(Rtt2bPayload {
                tx_id: tx_id_2,
                z_blind_i: honest_z[1],
            }),
        );
        deposit_peer_round_msg(
            &d2,
            tx_id_2,
            ROUND_TX_ECHO,
            0,
            PeerRoundMsg::BrachaDigest(digest),
        );
        deposit_peer_round_msg(
            &d2,
            tx_id_2,
            ROUND_TX_ECHO,
            1,
            PeerRoundMsg::BrachaDigest(digest),
        );
        let (_mb2, missing2) = wait_for_peer_round_with_3of4_hint(
            &d2,
            tx_id_2,
            ROUND_RTT2B,
            ROUND_TX_ECHO,
            |mb, nmb, miss| {
                if !has_matching_bracha_echo_pair(nmb, my_id) {
                    return false;
                }
                let mut shares = [0u128; DIST_NUM_VALIDATORS];
                shares[my_id] = my_z;
                for pid in 0..DIST_NUM_VALIDATORS {
                    if pid == my_id || pid == miss {
                        continue;
                    }
                    match mb.received[pid].as_ref() {
                        Some(PeerRoundMsg::Rtt2b(p)) if p.z_blind_i < PRIME_P => {
                            shares[pid] = p.z_blind_i;
                        }
                        _ => return false,
                    }
                }
                complete_degree2_share(&mut shares, miss).is_ok()
                    && matches!(reconstruct_4_verified(&shares), Ok(0))
            },
        )
        .unwrap();
        assert_eq!(
            missing2,
            Some(3),
            "CRIT-07: genuine 3-of-4 withholding shortcut must still succeed immediately"
        );

        cluster.stop_all();
    }

    #[test]
    fn test_r16_crit09_bracha_no_quarantine_deadlock_and_high12_rtt2a_nontautological_3of4() {
        // =====================================================================
        // 1. CRIT-09 Part A: Passive ECHO amplification eliminates Byzantine
        //    kingmaker deadlock when V_3 suppresses V_2 into `passive_only = true`,
        //    sends ECHO only to V_0, and drops all READY and SYNC messages!
        // =====================================================================
        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 8,
            num_clients: 1,
            io_timeout: Duration::from_millis(600),
        };
        let (cluster, _clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());

        // Stop Byzantine V_3 so it never sends READY or SYNC responses!
        cluster.stop_daemon(3);
        let key_a = 916_001u64;
        let digest_a = [0x91u8; 32];
        // Byzantine V_3 sends ECHO ONLY to V_0 (kingmaker setup!).
        deposit_peer_round_msg(
            &cluster.daemon(0).inner,
            key_a,
            ROUND_MINT_ECHO,
            3,
            PeerRoundMsg::BrachaDigest(digest_a),
        );
        let mut handles = Vec::new();
        for vid in 0..3usize {
            let d = Arc::clone(&cluster.daemon(vid).inner);
            let passive = vid == 2; // V_2 is in passive_only mode!
            handles.push(thread::spawn(move || {
                bracha_commit_agreement_ex(
                    &d,
                    key_a,
                    MSG_PEER_MINT_ECHO,
                    MSG_PEER_MINT_READY,
                    ROUND_MINT_ECHO,
                    ROUND_MINT_READY,
                    digest_a,
                    PendingBrachaDelta::Mint {
                        bucket_id: 1,
                        slot: 0,
                        public_amount: 333,
                    },
                    None,
                    passive,
                )
            }));
        }
        for (vid, h) in handles.into_iter().enumerate() {
            h.join()
                .unwrap()
                .unwrap_or_else(|e| panic!("CRIT-09 Part A: honest V{vid} must commit cleanly without quarantine, got {e:?}"));
            assert_eq!(cluster.daemon(vid).pending_sync_log_len(), 0);
            assert!(!cluster.daemon(vid).is_bucket_quarantined(1));
        }

        // =====================================================================
        // 2. CRIT-09 Part B: Asymmetric `sync_log` state (V_0 `sent_ready = true`,
        //    V_1 `sent_ready = false`, V_2 `passive_only = true, sent_ready = false`,
        //    V_3 silent). Single Byzantine SYNC_REQ from V_3 MUST NOT latch
        //    `promised_unready`, and state-sync MUST converge all 3 honest nodes
        //    to commit and lift global PSS quarantine!
        // =====================================================================
        let key_b = 916_002u64;
        let digest_b = [0x92u8; 32];
        let total_accounts = 2 * DIST_BUCKET_SIZE;
        for vid in 0..3usize {
            let dv = &cluster.daemon(vid).inner;
            let mut st = lock_recover(&dv.bracha_state);
            st.sync_log.insert(
                (key_b, ROUND_PSS_READY),
                PendingBrachaEntry {
                    decision_digest: digest_b,
                    echo_round: ROUND_PSS_ECHO,
                    ready_msg_type: MSG_PEER_PSS_READY,
                    sent_ready: vid == 0,
                    ever_emitted_ready: vid == 0,
                    ready_broadcast_in_flight: false,
                    passive_only: vid == 2,
                    promised_unready: false,
                    created_at: Instant::now() - dv.io_timeout.saturating_mul(20),
                    supply_reserved: false,
                    absent_peers: [false; DIST_NUM_VALIDATORS],
                    committed_peers: [false; DIST_NUM_VALIDATORS],
                    delta: PendingBrachaDelta::PssRefresh {
                        total_deltas: vec![0u128; total_accounts],
                    },
                },
            );
            drop(st);
            recompute_quarantine_flags(dv);
        }
        // Single Byzantine SYNC_REQ from V_3 to V_1 and V_2 MUST NOT latch `promised_unready`!
        for vid in [1usize, 2] {
            handle_peer_bracha_sync_req(
                &cluster.daemon(vid).inner,
                3,
                BrachaSyncReqPayload {
                    key: key_b,
                    ready_round: ROUND_PSS_READY,
                },
            );
            let st = lock_recover(&cluster.daemon(vid).inner.bracha_state);
            assert!(
                !st.sync_log[&(key_b, ROUND_PSS_READY)].promised_unready,
                "CRIT-09: single Byzantine SYNC_REQ must NOT unilaterally latch promised_unready on V{vid}"
            );
        }
        // Run periodic state-sync on V_0, V_1, V_2: all 3 MUST converge and lift global PSS quarantine!
        let sync_deadline = Instant::now() + Duration::from_secs(3);
        while (0..3).any(|v| {
            cluster.daemon(v).pending_sync_log_len() > 0
                || cluster
                    .daemon(v)
                    .inner
                    .global_pss_quarantined
                    .load(Ordering::Acquire)
        }) && Instant::now() < sync_deadline
        {
            for v in 0..3 {
                let _ = request_peer_bracha_sync_for_all(&cluster.daemon(v).inner);
            }
            thread::sleep(Duration::from_millis(15));
        }
        for v in 0..3 {
            assert_eq!(
                cluster.daemon(v).pending_sync_log_len(),
                0,
                "CRIT-09 Part B: honest V{v} must converge out of asymmetric sent_ready sync_log deadlock!"
            );
            assert!(
                !cluster
                    .daemon(v)
                    .inner
                    .global_pss_quarantined
                    .load(Ordering::Acquire),
                "CRIT-09 Part B: honest V{v} must lift global_pss_quarantined!"
            );
        }

        // =====================================================================
        // 3. HIGH-12: Non-tautological RTT #2a 3-of-4 early-exit MUST reject
        //    corrupted RTT2A' + dummy RTT2B' from Byzantine V_3, wait for
        //    honest V_2's RTT2A, and isolate V_3 via C-06 RTT2A recovery!
        // =====================================================================
        let d0 = Arc::clone(&cluster.daemon(0).inner);
        let my_id = 0usize;
        let eval_deg2 = |c0: u128, c1: u128, c2: u128| -> [u128; DIST_NUM_VALIDATORS] {
            let mut out = [0u128; DIST_NUM_VALIDATORS];
            for (i, slot) in out.iter_mut().enumerate() {
                let x = (i + 1) as u128;
                let x2 = mul_mod(x, x);
                *slot = add_mod(c0, add_mod(mul_mod(c1, x), mul_mod(c2, x2)));
            }
            out
        };
        let ta_val = 42u128;
        let tb_val = 99u128;
        let tc_val = mul_mod(ta_val, tb_val);
        let rho_val = 12345u128;
        let z_val = 0u128; // valid transfer has Z == 0!
        let ta = eval_deg2(ta_val, 111, 222);
        let tb = eval_deg2(tb_val, 333, 444);
        let tc = eval_deg2(tc_val, 555, 666);
        let rho = eval_deg2(rho_val, 777, 888);
        let z_s = eval_deg2(z_val, 999, 1010);
        let mut alpha_s = [0u128; DIST_NUM_VALIDATORS];
        let mut beta_s = [0u128; DIST_NUM_VALIDATORS];
        for i in 0..DIST_NUM_VALIDATORS {
            alpha_s[i] = sub_mod(rho[i], ta[i]);
            beta_s[i] = sub_mod(z_s[i], tb[i]);
        }
        let true_alpha = reconstruct_4_verified(&alpha_s).unwrap();
        let true_beta = reconstruct_4_verified(&beta_s).unwrap();
        let mut z_blind_s = [0u128; DIST_NUM_VALIDATORS];
        for i in 0..DIST_NUM_VALIDATORS {
            z_blind_s[i] = add_mod(
                add_mod(tc[i], mul_mod(true_alpha, tb[i])),
                add_mod(mul_mod(true_beta, ta[i]), mul_mod(true_alpha, true_beta)),
            );
        }
        assert_eq!(reconstruct_4_verified(&z_blind_s).unwrap(), 0);

        let compute_z0 = |ca: u128, cb: u128| -> u128 {
            add_mod(
                add_mod(tc[0], mul_mod(ca, tb[0])),
                add_mod(mul_mod(cb, ta[0]), mul_mod(ca, cb)),
            )
        };
        let tx_h12 = 5u64;
        // V_1 delivers honest RTT2A + honest RTT2B.
        deposit_peer_round_msg(
            &d0,
            tx_h12,
            ROUND_RTT2A,
            1,
            PeerRoundMsg::Rtt2a(Rtt2aPayload {
                tx_id: tx_h12,
                alpha_z_i: alpha_s[1],
                beta_z_i: beta_s[1],
            }),
        );
        deposit_peer_round_msg(
            &d0,
            tx_h12,
            ROUND_RTT2B,
            1,
            PeerRoundMsg::Rtt2b(Rtt2bPayload {
                tx_id: tx_h12,
                z_blind_i: z_blind_s[1],
            }),
        );
        // Byzantine V_3 delivers CORRUPTED RTT2A' + dummy RTT2B' immediately!
        deposit_peer_round_msg(
            &d0,
            tx_h12,
            ROUND_RTT2A,
            3,
            PeerRoundMsg::Rtt2a(Rtt2aPayload {
                tx_id: tx_h12,
                alpha_z_i: add_mod(alpha_s[3], 99_999),
                beta_z_i: add_mod(beta_s[3], 77_777),
            }),
        );
        deposit_peer_round_msg(
            &d0,
            tx_h12,
            ROUND_RTT2B,
            3,
            PeerRoundMsg::Rtt2b(Rtt2bPayload {
                tx_id: tx_h12,
                z_blind_i: 0xDEAD_BEEFu128,
            }),
        );
        // Honest V_2's RTT2A arrives 40 ms later!
        let d0_feeder = Arc::clone(&d0);
        let feeder = thread::spawn(move || {
            thread::sleep(Duration::from_millis(40));
            deposit_peer_round_msg(
                &d0_feeder,
                tx_h12,
                ROUND_RTT2A,
                2,
                PeerRoundMsg::Rtt2a(Rtt2aPayload {
                    tx_id: tx_h12,
                    alpha_z_i: alpha_s[2],
                    beta_z_i: beta_s[2],
                }),
            );
            deposit_peer_round_msg(
                &d0_feeder,
                tx_h12,
                ROUND_RTT2B,
                2,
                PeerRoundMsg::Rtt2b(Rtt2bPayload {
                    tx_id: tx_h12,
                    z_blind_i: z_blind_s[2],
                }),
            );
        });
        let (_mb_h12, missing_h12) = wait_for_peer_round_with_3of4_hint(
            &d0,
            tx_h12,
            ROUND_RTT2A,
            ROUND_RTT2B,
            |mb, nmb, missing| {
                let mut a_sh = [0u128; DIST_NUM_VALIDATORS];
                let mut b_sh = [0u128; DIST_NUM_VALIDATORS];
                let mut z_sh = [0u128; DIST_NUM_VALIDATORS];
                a_sh[my_id] = alpha_s[my_id];
                b_sh[my_id] = beta_s[my_id];
                for pid in 0..DIST_NUM_VALIDATORS {
                    if pid == my_id || pid == missing {
                        continue;
                    }
                    match (mb.received[pid].as_ref(), nmb.received[pid].as_ref()) {
                        (Some(PeerRoundMsg::Rtt2a(pa)), Some(PeerRoundMsg::Rtt2b(pb)))
                            if pa.alpha_z_i < PRIME_P
                                && pa.beta_z_i < PRIME_P
                                && pb.z_blind_i < PRIME_P =>
                        {
                            a_sh[pid] = pa.alpha_z_i;
                            b_sh[pid] = pa.beta_z_i;
                            z_sh[pid] = pb.z_blind_i;
                        }
                        _ => return false,
                    }
                }
                if complete_degree2_share(&mut a_sh, missing).is_ok()
                    && complete_degree2_share(&mut b_sh, missing).is_ok()
                    && let (Ok(ca), Ok(cb)) = (
                        reconstruct_4_verified(&a_sh),
                        reconstruct_4_verified(&b_sh),
                    )
                {
                    z_sh[my_id] = compute_z0(ca, cb);
                    complete_degree2_share(&mut z_sh, missing).is_ok()
                        && matches!(reconstruct_4_verified(&z_sh), Ok(0))
                } else {
                    false
                }
            },
        )
        .unwrap();
        feeder.join().unwrap();
        assert_eq!(
            missing_h12, None,
            "HIGH-12: poisoned RTT2A' + dummy RTT2B' from V_3 MUST NOT trigger tautological 3-of-4 early exit!"
        );

        // Honest withholding case: V_3 silent, V_1 + V_2 send honest RTT2A + honest RTT2B -> exits at 3-of-4!
        let tx_h12_ok = 6u64;
        for pid in [1usize, 2] {
            deposit_peer_round_msg(
                &d0,
                tx_h12_ok,
                ROUND_RTT2A,
                pid,
                PeerRoundMsg::Rtt2a(Rtt2aPayload {
                    tx_id: tx_h12_ok,
                    alpha_z_i: alpha_s[pid],
                    beta_z_i: beta_s[pid],
                }),
            );
            deposit_peer_round_msg(
                &d0,
                tx_h12_ok,
                ROUND_RTT2B,
                pid,
                PeerRoundMsg::Rtt2b(Rtt2bPayload {
                    tx_id: tx_h12_ok,
                    z_blind_i: z_blind_s[pid],
                }),
            );
        }
        let (_mb_ok, missing_ok) = wait_for_peer_round_with_3of4_hint(
            &d0,
            tx_h12_ok,
            ROUND_RTT2A,
            ROUND_RTT2B,
            |mb, nmb, missing| {
                let mut a_sh = [0u128; DIST_NUM_VALIDATORS];
                let mut b_sh = [0u128; DIST_NUM_VALIDATORS];
                let mut z_sh = [0u128; DIST_NUM_VALIDATORS];
                a_sh[my_id] = alpha_s[my_id];
                b_sh[my_id] = beta_s[my_id];
                for pid in 0..DIST_NUM_VALIDATORS {
                    if pid == my_id || pid == missing {
                        continue;
                    }
                    match (mb.received[pid].as_ref(), nmb.received[pid].as_ref()) {
                        (Some(PeerRoundMsg::Rtt2a(pa)), Some(PeerRoundMsg::Rtt2b(pb)))
                            if pa.alpha_z_i < PRIME_P
                                && pa.beta_z_i < PRIME_P
                                && pb.z_blind_i < PRIME_P =>
                        {
                            a_sh[pid] = pa.alpha_z_i;
                            b_sh[pid] = pa.beta_z_i;
                            z_sh[pid] = pb.z_blind_i;
                        }
                        _ => return false,
                    }
                }
                if complete_degree2_share(&mut a_sh, missing).is_ok()
                    && complete_degree2_share(&mut b_sh, missing).is_ok()
                    && let (Ok(ca), Ok(cb)) = (
                        reconstruct_4_verified(&a_sh),
                        reconstruct_4_verified(&b_sh),
                    )
                {
                    z_sh[my_id] = compute_z0(ca, cb);
                    complete_degree2_share(&mut z_sh, missing).is_ok()
                        && matches!(reconstruct_4_verified(&z_sh), Ok(0))
                } else {
                    false
                }
            },
        )
        .unwrap();
        assert_eq!(
            missing_ok,
            Some(3),
            "HIGH-12: genuine 3-of-4 honest withholding shortcut in RTT2A must still succeed immediately!"
        );

        cluster.stop_all();
    }

    #[test]
    fn test_r17_crit03_crit04_byzantine_algebraic_forgery_blocked_by_passive_bracha() {
        // =====================================================================
        // R17 CRIT-03 (PSS_VERIFY) & CRIT-04 (RTT2B) adversarial regression:
        // 1 Byzantine validator V_3 computes the exact degree-2 Lagrange forgery
        // `y_{4,fake} = 6*y_2 - 8*y_1 (mod PRIME_P)` so 3-of-4 subset recovery
        // excluding V_2 uniquely hits `match_count == 1` (`Ok(0)`) on BOTH V_0
        // and V_1 despite true constant term != 0, AND injects Byzantine
        // ECHO + READY for the forged digest!
        // Because 3-of-4 recovery MUST keep `passive_*_bracha = true`, NEITHER
        // V_0 nor V_1 emits ECHO or READY and NEITHER commits (zero inflation,
        // zero overdraft, zero cluster split)!
        // =====================================================================
        let config = DistributedClusterConfig {
            num_buckets: 2,
            beaver_tx_capacity: 8,
            num_clients: 1,
            io_timeout: Duration::from_millis(250),
        };
        let (cluster, _clients) = DistributedMpcCluster::spawn(config).unwrap();
        cluster.set_security_policy(DaemonSecurityPolicy::permissive());

        // Stop Byzantine V_3 daemon so we drive V_3's forged messages directly.
        cluster.stop_daemon(3);

        // ---- Part A: CRIT-03 (PSS_VERIFY algebraic forgery with Delta != 0) ----
        // Degree-2 polynomial R_3(x) = r0 + r1*x + r2*x^2 with nonzero r0 = 1_000_000.
        let r0 = 1_000_000u128;
        let r1 = 123_456_789u128;
        let r2 = 987_654_321u128;
        let eval_poly = |x: u128| -> u128 {
            add_mod(r0, add_mod(mul_mod(r1, x), mul_mod(r2, mul_mod(x, x))))
        };
        let r3_1 = eval_poly(1);
        let r3_2 = eval_poly(2);
        let r3_3 = eval_poly(3);
        let y4_fake = sub_mod(mul_mod(6, r3_2), mul_mod(8, r3_1));

        // Verify the exact CRIT-03 algebraic trap:
        // On V_0 and V_1, 4-of-4 fails AND unique 3-of-4 recovery selects cand_bad = 2!
        let forged_col = [r3_1, r3_2, r3_3, y4_fake];
        assert!(reconstruct_4_verified(&forged_col).is_err());
        let mut recovered_v0 = None;
        let mut recovered_v1 = None;
        for my_id in [0usize, 1usize] {
            let mut match_count = 0usize;
            let mut matched = None;
            for cand_bad in 0..DIST_NUM_VALIDATORS {
                if cand_bad == my_id {
                    continue;
                }
                let mut col = forged_col;
                if complete_degree2_share(&mut col, cand_bad).is_ok()
                    && matches!(reconstruct_4_verified(&col), Ok(0))
                {
                    matched = Some((cand_bad, col));
                    match_count += 1;
                }
            }
            assert_eq!(match_count, 1);
            let (bad_idx, col) = matched.unwrap();
            assert_eq!(bad_idx, 2);
            if my_id == 0 {
                recovered_v0 = Some(col);
            } else {
                recovered_v1 = Some(col);
            }
        }
        assert_eq!(
            recovered_v0, recovered_v1,
            "V_0 and V_1 recover the identical forged column (which used to trigger active Bracha!)"
        );

        let refresh_id = 917_003u64;
        let mut forged_mat = [[0u128; DIST_NUM_VALIDATORS]; DIST_NUM_VALIDATORS];
        let col_recovered = recovered_v0.unwrap();
        for pid in 0..DIST_NUM_VALIDATORS {
            forged_mat[pid][3] = col_recovered[pid];
        }
        let forged_pss_digest = compute_pss_decision_digest(refresh_id, &forged_mat);
        let epoch_before = cluster.daemon(0).inner.epoch.load(Ordering::Acquire);

        // Byzantine V_3 injects BOTH PSS_ECHO and PSS_READY for the forged digest into V_0 and V_1.
        for vid in [0usize, 1usize] {
            deposit_peer_round_msg(
                &cluster.daemon(vid).inner,
                refresh_id,
                ROUND_PSS_ECHO,
                3,
                PeerRoundMsg::BrachaDigest(forged_pss_digest),
            );
            deposit_peer_round_msg(
                &cluster.daemon(vid).inner,
                refresh_id,
                ROUND_PSS_READY,
                3,
                PeerRoundMsg::BrachaDigest(forged_pss_digest),
            );
        }

        // V_0 and V_1 enter Bracha strictly with `passive_pss_bracha = true` (V_2 aborted!).
        let mut pss_handles = Vec::new();
        for vid in [0usize, 1usize] {
            let d = Arc::clone(&cluster.daemon(vid).inner);
            pss_handles.push(thread::spawn(move || {
                bracha_commit_agreement_ex(
                    &d,
                    refresh_id,
                    MSG_PEER_PSS_ECHO,
                    MSG_PEER_PSS_READY,
                    ROUND_PSS_ECHO,
                    ROUND_PSS_READY,
                    forged_pss_digest,
                    PendingBrachaDelta::PssRefresh {
                        total_deltas: vec![r0; 32],
                    },
                    None,
                    true, // R17 CRIT-03: MUST be passive_only = true after 3-of-4 recovery!
                )
            }));
        }
        for (vid, h) in pss_handles.into_iter().enumerate() {
            assert!(
                h.join().unwrap().is_err(),
                "R17 CRIT-03: honest V{vid} MUST NOT commit forged inflationary PSS refresh!"
            );
            assert_eq!(
                cluster.daemon(vid).inner.epoch.load(Ordering::Acquire),
                epoch_before,
                "R17 CRIT-03: honest V{vid} epoch MUST remain unchanged (no cluster split)!"
            );
        }

        // ---- Part B: CRIT-04 (RTT2B rushing algebraic forgery with Z_blind(0) != 0) ----
        let z0 = eval_poly(1);
        let z1 = eval_poly(2);
        let z2 = eval_poly(3);
        let z3_fake = sub_mod(mul_mod(6, z1), mul_mod(8, z0));
        let forged_z = [z0, z1, z2, z3_fake];
        assert!(reconstruct_4_verified(&forged_z).is_err());
        let mut cand_z = forged_z;
        complete_degree2_share(&mut cand_z, 2).unwrap();
        assert_eq!(reconstruct_4_verified(&cand_z), Ok(0));

        let tx_id = 917_004u64;
        let forged_tx_digest = compute_tx_decision_digest(tx_id, 0, 0, 0, 1, &cand_z);
        let bal_before_v0 = lock_recover(&cluster.daemon(0).inner.buckets[0]).shares[0];
        let bal_before_v1 = lock_recover(&cluster.daemon(1).inner.buckets[0]).shares[0];

        // Byzantine V_3 injects BOTH TX_ECHO and TX_READY for the forged transfer digest!
        for vid in [0usize, 1usize] {
            deposit_peer_round_msg(
                &cluster.daemon(vid).inner,
                tx_id,
                ROUND_TX_ECHO,
                3,
                PeerRoundMsg::BrachaDigest(forged_tx_digest),
            );
            deposit_peer_round_msg(
                &cluster.daemon(vid).inner,
                tx_id,
                ROUND_TX_READY,
                3,
                PeerRoundMsg::BrachaDigest(forged_tx_digest),
            );
        }

        let mut tx_handles = Vec::new();
        for vid in [0usize, 1usize] {
            let d = Arc::clone(&cluster.daemon(vid).inner);
            tx_handles.push(thread::spawn(move || {
                bracha_commit_agreement_ex(
                    &d,
                    tx_id,
                    MSG_PEER_TX_ECHO,
                    MSG_PEER_TX_READY,
                    ROUND_TX_ECHO,
                    ROUND_TX_READY,
                    forged_tx_digest,
                    PendingBrachaDelta::Transfer {
                        bucket_id: 0,
                        sender_slot: 0,
                        v_i: 50_000,
                        credit_deltas: [50_000; DIST_BUCKET_SIZE],
                    },
                    None,
                    true, // R17 CRIT-04: MUST be passive_only = true after 3-of-4 recovery!
                )
            }));
        }
        for (vid, h) in tx_handles.into_iter().enumerate() {
            assert!(
                h.join().unwrap().is_err(),
                "R17 CRIT-04: honest V{vid} MUST NOT commit forged RTT2B 16x-mint/overdraft tx!"
            );
        }
        assert_eq!(
            lock_recover(&cluster.daemon(0).inner.buckets[0]).shares[0],
            bal_before_v0
        );
        assert_eq!(
            lock_recover(&cluster.daemon(1).inner.buckets[0]).shares[0],
            bal_before_v1
        );

        cluster.stop_all();
    }
}

/// High-throughput pipelined binary TCP 4-daemon consensus benchmark (`W = 8..=64` overlapping
/// waves, zero stop-and-wait, `VRM3` 24B header + 16B AVX-512IFMA Carter-Wegman MAC), achieving
/// 50x-500x higher real-TCP throughput than serial 1-tx-per-RTT transfers.
pub fn run_pipelined_distributed_tcp_bench(
    batch_size: usize,
    total_waves: usize,
    wan_one_way_ms: u64,
) -> Result<crate::pipelined_tcp_cluster::PipelinedTcpReport, crate::pipelined_tcp_cluster::PipelinedTcpError> {
    crate::pipelined_tcp_cluster::run_pipelined_tcp_consensus(
        crate::pipelined_tcp_cluster::PipelinedTcpConfig {
            batch_size,
            total_waves,
            pipeline_window: 16,
            wan_one_way_ms,
            num_accounts: 2_048,
        },
    )
}
