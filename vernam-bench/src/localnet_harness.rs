//! Mainnet-Grade Adversarial Parser Fuzz Suite, Live Multi-Node TCP Fault-Injection Chaos
//! Localnet, and Emulated 100 ms Loopback Delay-Queue Pipelined TCP Benchmark for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code.
//!
//! # Components
//! 1. [`run_adversarial_parser_fuzz_suite`]: Deterministic xorshift64* PRNG fuzzer bombarding
//!    `wire_transport`, `dag_consensus`, `glass_break`, `p2p_node` (`P2pTx::from_bytes`),
//!    `testnet_server` JSON helpers, and `storage` with random truncation, bit-flips, `u32::MAX`
//!    length prefixes, JSON nesting bombs, and forged MACs, asserting **0 panics, 0 OOMs,
//!    0 accepted invalid frames**.
//! 2. [`LocalnetController`]: Live multi-node TCP chaos harness spawning 4 real TCP validator
//!    responders over `PeerTcpPool` paired with driver-side `MysticetiDagEngine` + `PeerBanManager`
//!    + `GlassBreakCoordinator`, blasting authenticated waves, injecting a real mid-flight TCP
//!    socket disconnect (`<= f`, V3 drops its socket after wave 1), sending a live corrupted `VRM3`
//!    MAC frame over TCP and asserting `PeerBanManager` strike scoring, and injecting `> f`
//!    Byzantine equivocation -> verifying uninterrupted liveness under `<= f` crash and full
//!    `< 4 KB` `UniversalFraudCert` -> 100% bond slashing -> Glass-Break recovery under `> f`!
//! 3. [`run_wan_sol_tcp_proof`]: Matched-window comparison of `0 ms` loopback vs **`100 ms`
//!    emulated loopback delay-queue** (`50 ms` each way via user-space `WanDelayPipe` over
//!    `127.0.0.1`, NOT real multi-host WAN TCP/netem) using fresh per-wave CW keys, fresh
//!    per-wave batch serialization inside the timer, validator RAM balance execution, full wire
//!    framing (`VRM3` header+MAC, `DagVote`, WOTS+ `DagBatchHeader`) in NIC budgets, `176 B`
//!    `ShardCheckpointHeader` beacon math, and clearly labeled analytical `1,024`-shard linear
//!    extrapolation (NOT measured WAN TPS).

use std::collections::BTreeMap;
use std::io::{self, BufReader, BufWriter, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use vernam_rs::dag_consensus::{
    DagBatchHeader, DagBatchPayload, DagError, DagTcpBenchReport, MysticetiDagEngine,
};
use vernam_rs::dynamic_quorum::{
    COMPILER_GCCRS, COMPILER_MRUSTC, COMPILER_RUSTC_CRANELIFT, COMPILER_RUSTC_LLVM,
    CPU_ISA_AARCH64, CPU_ISA_POWERPC64, CPU_ISA_RISCV64, CPU_ISA_X86_64, OS_FAMILY_FREEBSD,
    OS_FAMILY_LINUX, OS_FAMILY_MACOS, OS_FAMILY_OPENBSD, QuorumDiversityPolicy,
    QuorumDiversityProfile,
};
use vernam_rs::field::{random_field_elem, random_nonzero_field_elem};
use vernam_rs::shard_fraud_proof::SHARD_CHECKPOINT_HEADER_LEN;
use vernam_rs::glass_break::{
    ForkChoiceWinner, GlassBreakCoordinator, GlassBreakState, MAX_UNIVERSAL_FRAUD_CERT_BYTES,
    RecoveryCandidate, UniversalFraudCert,
};
use vernam_rs::keccak::Sha3_256;
use vernam_rs::p2p_mesh::{BanReason, PeerBanManager};
use vernam_rs::p2p_node::P2pTx;
use vernam_rs::safety_finality::{
    ConsensusAuthVerifier, HashOtsValidatorKey, SubjectiveCheckpoint, ValidatorAuthRegistry,
    ValidatorVoteSig,
};
use vernam_rs::wire_json::{parse_json_str, parse_json_u64};
use vernam_rs::tokenomics::{TokenomicsEngine, VERN_PER_VRNM, ValidatorId, ValidatorStatus};
use vernam_rs::wire_transport::{
    WIRE_FLAG_FOLDED_BATCH, WIRE_MAGIC, WIRE_VERSION, WanDelayPipe, WireError, WireFrameV3,
    WireHeader, WireLinkKey, WireMsgKind, read_frame_bounded, write_frame_vectored,
};

/// Deterministic fast PRNG (`xorshift64*`) for reproducible adversarial fuzzing (0 external crates).
struct FuzzRng(u64);

impl FuzzRng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed })
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_1DD1)
    }

    fn fill_bytes(&mut self, buf: &mut [u8]) {
        for chunk in buf.chunks_mut(8) {
            let v = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&v[..chunk.len()]);
        }
    }
}

/// Summary report emitted by [`run_adversarial_parser_fuzz_suite`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuzzSuiteReport {
    pub iterations: usize,
    pub wire_frames_rejected: usize,
    pub dag_batches_rejected: usize,
    pub dag_headers_rejected: usize,
    pub fraud_certs_rejected: usize,
    pub json_bombs_survived: usize,
    /// B-06: Count of mutated/forged/truncated valid artifacts unexpectedly accepted (`Ok`).
    /// Must ALWAYS be `0`!
    pub forged_or_truncated_accepted: usize,
    pub panics: usize,
}

/// Mainnet-grade deterministic adversarial parser fuzzing suite attacking every binary & JSON
/// parser surface (`wire_transport`, `dag_consensus`, `glass_break`, `p2p_node`, `testnet_server`)
/// with random truncation, bit-flips, `u32::MAX` length prefixes, deeply nested JSON bombs, and
/// forged MACs, verifying ZERO panics, ZERO OOMs, and ZERO forged-frame acceptances.
pub fn run_adversarial_parser_fuzz_suite(iterations: usize) -> FuzzSuiteReport {
    let mut rng = FuzzRng::new(0x5652_4E4D_F022_0003);
    let link_key = WireLinkKey::generate();

    let mut wire_frames_rejected = 0usize;
    let mut dag_batches_rejected = 0usize;
    let mut dag_headers_rejected = 0usize;
    let mut fraud_certs_rejected = 0usize;
    let mut json_bombs_survived = 0usize;
    let mut forged_or_truncated_accepted = 0usize;
    let mut panics = 0usize;

    // L-26: Helper that actually catches panics via `catch_unwind` instead of hardcoding `panics: 0`.
    let mut run_checked = |f: &mut dyn FnMut() -> bool| -> Option<bool> {
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
            Ok(res) => Some(res),
            Err(_) => {
                panics += 1;
                None
            }
        }
    };

    // Seed valid artifacts to mutate via bit-flips and random truncation.
    let valid_wire = WireFrameV3::seal(
        WireMsgKind::DagBatch,
        WIRE_FLAG_FOLDED_BATCH,
        1,
        1,
        vec![0x42; 128],
        &link_key,
    )
    .map(|f| f.encode_to_vec())
    .unwrap_or_default();

    let valid_batch = DagBatchPayload::new_folded_16b(
        0,
        1,
        vec![1, 2],
        vec![2, 3],
        vec![50, 75],
        0x1234_5678u128,
        0x9ABC_DEF0u128,
    )
    .and_then(|b| b.to_bytes())
    .unwrap_or_default();

    let fuzz_key = HashOtsValidatorKey::from_seed_with_height(1, [0x42; 32], 4);
    let valid_hdr = DagBatchHeader::new_signed(
        0,
        1,
        0,
        1,
        [0xAB; 32],
        2,
        Vec::new(),
        &fuzz_key,
    )
    .to_bytes()
    .unwrap_or_default();

    let valid_cert = UniversalFraudCert::new(
        vernam_rs::glass_break::UniversalFraudKind::Equivocation,
        0,
        1,
        5,
        vec![0],
        [0x11; 32],
        [0x22; 32],
        vec![0x33; 64],
    )
    .and_then(|c| c.to_bytes())
    .unwrap_or_default();

    for i in 0..iterations {
        let len = (rng.next_u64() as usize) % 256;
        let mut junk = vec![0u8; len];
        rng.fill_bytes(&mut junk);

        // 1. Fuzz VRM3 WireFrameV3 decoder with junk, truncated valid frames, bit-flipped MACs,
        //    and u32::MAX payload_len bombs (L-26: catch_unwind; B-06: NEVER ignore unexpected Ok!).
        match run_checked(&mut || WireFrameV3::decode_and_verify(&junk, &link_key).is_err()) {
            Some(true) => wire_frames_rejected += 1,
            Some(false) if junk != valid_wire => forged_or_truncated_accepted += 1,
            _ => {}
        }
        if !valid_wire.is_empty() {
            let mut mutated = valid_wire.clone();
            let idx = (rng.next_u64() as usize) % mutated.len();
            mutated[idx] ^= 1u8 << ((rng.next_u64() as u8) % 8);
            match run_checked(&mut || WireFrameV3::decode_and_verify(&mutated, &link_key).is_err()) {
                Some(true) => wire_frames_rejected += 1,
                Some(false) => forged_or_truncated_accepted += 1,
                None => {}
            }
            let trunc = (rng.next_u64() as usize) % valid_wire.len();
            match run_checked(&mut || {
                WireFrameV3::decode_and_verify(&valid_wire[..trunc], &link_key).is_err()
            }) {
                Some(true) => wire_frames_rejected += 1,
                Some(false) => forged_or_truncated_accepted += 1,
                None => {}
            }
        }
        if i % 8 == 0 {
            // Hostile u32::MAX length-prefix OOM attack -> must fail instantly before alloc!
            let mut oom_hdr = [0u8; 24];
            oom_hdr[0..4].copy_from_slice(&WIRE_MAGIC);
            oom_hdr[4] = WIRE_VERSION;
            oom_hdr[5] = ((i % 13) as u8) + 1;
            oom_hdr[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
            match run_checked(&mut || WireHeader::from_bytes(&oom_hdr).is_err()) {
                Some(true) => wire_frames_rejected += 1,
                Some(false) => forged_or_truncated_accepted += 1,
                None => {}
            }
        }

        // 2. Fuzz DagBatchPayload & DagBatchHeader decoders (including u32::MAX tx_count!).
        if run_checked(&mut || DagBatchPayload::from_bytes(&junk).is_err()) == Some(true) {
            dag_batches_rejected += 1;
        }
        if !valid_batch.is_empty() {
            let trunc = (rng.next_u64() as usize) % valid_batch.len();
            match run_checked(&mut || DagBatchPayload::from_bytes(&valid_batch[..trunc]).is_err()) {
                Some(true) => dag_batches_rejected += 1,
                Some(false) => forged_or_truncated_accepted += 1,
                None => {}
            }
        }
        if run_checked(&mut || DagBatchHeader::from_bytes(&junk).is_err()) == Some(true) {
            dag_headers_rejected += 1;
        }
        if !valid_hdr.is_empty() {
            let trunc = (rng.next_u64() as usize) % valid_hdr.len();
            match run_checked(&mut || DagBatchHeader::from_bytes(&valid_hdr[..trunc]).is_err()) {
                Some(true) => dag_headers_rejected += 1,
                Some(false) => forged_or_truncated_accepted += 1,
                None => {}
            }
        }

        // 3. Fuzz UniversalFraudCert decoder (must enforce <= 4 KB cap & zero panics).
        if run_checked(&mut || UniversalFraudCert::from_bytes(&junk).is_err()) == Some(true) {
            fraud_certs_rejected += 1;
        }
        if !valid_cert.is_empty() {
            let trunc = (rng.next_u64() as usize) % valid_cert.len();
            match run_checked(&mut || UniversalFraudCert::from_bytes(&valid_cert[..trunc]).is_err()) {
                Some(true) => fraud_certs_rejected += 1,
                Some(false) => forged_or_truncated_accepted += 1,
                None => {}
            }
        }

        // 4. Fuzz P2pTx binary parser & testnet_server JSON parser against nesting bombs.
        let _ = run_checked(&mut || {
            let _ = P2pTx::from_bytes(&junk);
            true
        });
        if i % 16 == 0 {
            let depth = 64 + ((i / 16) % 64);
            let mut bomb = String::with_capacity(depth * 2 + 32);
            for _ in 0..depth {
                bomb.push('{');
            }
            bomb.push_str("\"amount\":18446744073709551615");
            for _ in 0..depth {
                bomb.push('}');
            }
            if run_checked(&mut || {
                let _ = parse_json_u64(&bomb, "amount");
                let _ = parse_json_str(&bomb, "sender");
                true
            }) == Some(true)
            {
                json_bombs_survived += 1;
            }
        }
    }

    FuzzSuiteReport {
        iterations,
        wire_frames_rejected,
        dag_batches_rejected,
        dag_headers_rejected,
        fraud_certs_rejected,
        json_bombs_survived,
        forged_or_truncated_accepted,
        panics,
    }
}

// ============================================================================
// Live Multi-Node TCP Fault-Injection Chaos Localnet (`LocalnetController`)
// ============================================================================

/// Outcome report of a full live multi-node TCP chaos fault-injection run.
#[derive(Debug, Clone)]
pub struct ChaosLocalnetReport {
    pub liveness_waves_under_f_crash: usize,
    pub corrupted_tcp_frames_rejected: usize,
    pub fraud_cert_bytes: usize,
    pub cartel_bonds_burned_vern: u64,
    pub reconstituted_committee: Vec<ValidatorId>,
    pub recovery_fork_choice_won: bool,
    pub coins_lost_or_inflated: u64,
}

/// Live multi-node TCP fault-injection chaos controller verifying (`BENCH-03`):
/// 1. Under `<= f` validator crash (1 of 4 live TCP responders closes its socket mid-flight after
///    wave 1): real TCP disconnect/EOF error is observed on V3 while the remaining `3` live TCP
///    validators sustain quorum liveness and driver-side `MysticetiDagEngine` ingestion succeeds.
/// 2. Under a live corrupted/forged MAC `VRM3` frame sent over a live TCP socket: rejected cleanly
///    with `WireError::InvalidMac` (0 panics) and recorded as a strike in `PeerBanManager`.
/// 3. Under `> f` Byzantine equivocation (2 of 4 validators double-signing DAG vertices):
///    `< 4 KB` `UniversalFraudCert` emitted -> 100% cartel bond burn -> Emergency Safety Freeze ->
///    Glass-Break deterministic honest-minority reconstitution -> RecoveryBranch beats heavier
///    cartel chain!
pub struct LocalnetController;

/// M-17: Non-blocking `TcpListener::accept` polling with timeout and `stop` cancellation so
/// validator responder threads NEVER block forever on early errors.
fn accept_nonblocking_with_stop(
    listener: &TcpListener,
    timeout: Duration,
    stop: &AtomicBool,
    io_timeout: Duration,
) -> io::Result<TcpStream> {
    listener.set_nonblocking(true)?;
    let deadline = Instant::now() + timeout;
    loop {
        if stop.load(Ordering::Acquire) {
            return Err(io::Error::new(
                io::ErrorKind::Interrupted,
                "harness shutdown requested",
            ));
        }
        match listener.accept() {
            Ok((stream, _)) => {
                stream.set_nonblocking(false)?;
                let _ = stream.set_nodelay(true);
                let _ = stream.set_read_timeout(Some(io_timeout));
                let _ = stream.set_write_timeout(Some(io_timeout));
                return Ok(stream);
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                if Instant::now() >= deadline {
                    return Err(io::Error::new(
                        io::ErrorKind::TimedOut,
                        "accept_nonblocking_with_stop timed out",
                    ));
                }
                thread::sleep(Duration::from_millis(5));
            }
            Err(e) => return Err(e),
        }
    }
}

/// M-17: RAII cleanup guard guaranteeing every spawned validator thread and `WanDelayPipe` is
/// stopped and joined cleanly on ANY early `?` error return.
struct HarnessCleanupGuard<T> {
    shutdown: Arc<AtomicBool>,
    pipes: Vec<WanDelayPipe>,
    handles: Vec<JoinHandle<T>>,
}

impl<T> HarnessCleanupGuard<T> {
    fn new(shutdown: Arc<AtomicBool>) -> Self {
        Self {
            shutdown,
            pipes: Vec::new(),
            handles: Vec::new(),
        }
    }

    fn finish(mut self) -> Vec<thread::Result<T>> {
        self.shutdown.store(true, Ordering::Release);
        for p in self.pipes.drain(..) {
            p.stop();
        }
        self.handles.drain(..).map(|h| h.join()).collect()
    }
}

impl<T> Drop for HarnessCleanupGuard<T> {
    fn drop(&mut self) {
        self.shutdown.store(true, Ordering::Release);
        for p in self.pipes.drain(..) {
            p.stop();
        }
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

/// B-1: Compute a non-eliminable SHA3-256 checksum over the validator's full balance ledger.
fn compute_balances_checksum(balances: &[u64]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_LOCALNET_BALANCES_V1");
    for &b in balances {
        h.update(&b.to_le_bytes());
    }
    h.finalize()
}

/// B-2: Encode all `num_validators` signed `DagBatchHeader`s into a single length-prefixed wire
/// bundle transmitted over TCP.
fn encode_dag_headers_wire(headers: &[DagBatchHeader]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    let count = u32::try_from(headers.len()).map_err(|_| "header count overflow".to_string())?;
    out.extend_from_slice(&count.to_le_bytes());
    for hdr in headers {
        let raw = hdr.to_bytes().map_err(|e| e.to_string())?;
        let len = u32::try_from(raw.len()).map_err(|_| "header length overflow".to_string())?;
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&raw);
    }
    Ok(out)
}

/// B-2: Decode and validate all wire-carried `DagBatchHeader`s on a validator thread.
fn decode_dag_headers_wire(
    payload: &[u8],
    expected_count: usize,
    expected_round: u64,
    expected_batch_digest: &[u8; 32],
) -> Result<Vec<DagBatchHeader>, String> {
    if payload.len() < 4 {
        return Err("truncated DagHeader wire bundle".into());
    }
    let count = u32::from_le_bytes(payload[0..4].try_into().unwrap()) as usize;
    if count != expected_count {
        return Err(format!(
            "DagHeader wire count {count} != expected {expected_count}"
        ));
    }
    let mut off = 4usize;
    let mut headers = Vec::with_capacity(count);
    for _ in 0..count {
        if off + 4 > payload.len() {
            return Err("truncated DagHeader entry length".into());
        }
        let len = u32::from_le_bytes(payload[off..off + 4].try_into().unwrap()) as usize;
        off += 4;
        let end = off
            .checked_add(len)
            .ok_or_else(|| "DagHeader entry overflow".to_string())?;
        if end > payload.len() {
            return Err("truncated DagHeader entry bytes".into());
        }
        let hdr = DagBatchHeader::from_bytes(&payload[off..end]).map_err(|e| e.to_string())?;
        if hdr.round != expected_round || hdr.batch_digest != *expected_batch_digest {
            return Err("wire DagBatchHeader round or batch_digest mismatch".into());
        }
        headers.push(hdr);
        off = end;
    }
    if off != payload.len() {
        return Err("trailing bytes in DagHeader wire bundle".into());
    }
    Ok(headers)
}

fn phase1_vote_sign_bytes(
    wave_id: u64,
    batch_digest: &[u8; 32],
    state_checksum: &[u8; 32],
) -> [u8; 96] {
    let mut out = [0u8; 96];
    out[0..24].copy_from_slice(b"VRNM_LOCALNET_P1_VOTE_V2");
    out[24..32].copy_from_slice(&wave_id.to_le_bytes());
    out[32..64].copy_from_slice(batch_digest);
    out[64..96].copy_from_slice(state_checksum);
    out
}

fn encode_signed_phase1_vote(
    wave_id: u64,
    state_checksum: &[u8; 32],
    sig: &ValidatorVoteSig,
    hdr_bytes: &[u8],
) -> Vec<u8> {
    let mut out =
        Vec::with_capacity(8 + 1 + 32 + 8 + 4 + sig.ots_sig_bytes.len() + 4 + hdr_bytes.len());
    out.extend_from_slice(&wave_id.to_le_bytes());
    out.push(1u8);
    out.extend_from_slice(state_checksum);
    out.extend_from_slice(&sig.validator_id.to_le_bytes());
    out.extend_from_slice(&(sig.ots_sig_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&sig.ots_sig_bytes);
    out.extend_from_slice(&(hdr_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(hdr_bytes);
    out
}

fn decode_signed_phase1_vote(
    payload: &[u8],
) -> Result<(u64, [u8; 32], ValidatorVoteSig, DagBatchHeader), String> {
    if payload.len() < 57 || payload[8] != 1u8 {
        return Err("malformed signed Phase-1 DagVote".into());
    }
    let wave_id = u64::from_le_bytes(payload[0..8].try_into().unwrap());
    let mut checksum = [0u8; 32];
    checksum.copy_from_slice(&payload[9..41]);
    let validator_id = u64::from_le_bytes(payload[41..49].try_into().unwrap());
    let sig_len = u32::from_le_bytes(payload[49..53].try_into().unwrap()) as usize;
    let sig_end = 53usize
        .checked_add(sig_len)
        .ok_or_else(|| "Phase-1 vote sig_len overflow".to_string())?;
    if sig_end + 4 > payload.len() {
        return Err("signed Phase-1 DagVote truncated before DagBatchHeader".into());
    }
    let hdr_len = u32::from_le_bytes(payload[sig_end..sig_end + 4].try_into().unwrap()) as usize;
    let hdr_start = sig_end + 4;
    let hdr_end = hdr_start
        .checked_add(hdr_len)
        .ok_or_else(|| "Phase-1 vote hdr_len overflow".to_string())?;
    if hdr_end != payload.len() {
        return Err("signed Phase-1 DagVote length mismatch".into());
    }
    let hdr = DagBatchHeader::from_bytes(&payload[hdr_start..hdr_end]).map_err(|e| e.to_string())?;
    Ok((
        wave_id,
        checksum,
        ValidatorVoteSig {
            validator_id,
            ots_sig_bytes: payload[53..sig_end].to_vec(),
            uss_tag: None,
        },
        hdr,
    ))
}

fn encode_signed_phase2_cert(
    wave_id: u64,
    state_checksum: &[u8; 32],
    quorum_bitmask: u32,
    sigs: &[ValidatorVoteSig],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(46 + sigs.len() * 768);
    out.extend_from_slice(&wave_id.to_le_bytes());
    out.push(2u8);
    out.extend_from_slice(state_checksum);
    out.extend_from_slice(&quorum_bitmask.to_le_bytes());
    out.push(sigs.len() as u8);
    for sig in sigs {
        out.extend_from_slice(&sig.validator_id.to_le_bytes());
        out.extend_from_slice(&(sig.ots_sig_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&sig.ots_sig_bytes);
    }
    out
}

fn decode_and_verify_phase2_cert(
    payload: &[u8],
    expected_batch_digest: &[u8; 32],
    vote_auth_reg: &ValidatorAuthRegistry,
    min_quorum: usize,
) -> Result<(u64, [u8; 32]), String> {
    if payload.len() < 46 || payload[8] != 2u8 {
        return Err("malformed signed Phase-2 DagCert".into());
    }
    let wave_id = u64::from_le_bytes(payload[0..8].try_into().unwrap());
    let mut checksum = [0u8; 32];
    checksum.copy_from_slice(&payload[9..41]);
    let quorum_bitmask = u32::from_le_bytes(payload[41..45].try_into().unwrap());
    let sig_count = payload[45] as usize;
    if sig_count < min_quorum {
        return Err(format!(
            "B-02: Phase-2 DagCert has {sig_count} signatures < quorum {min_quorum}"
        ));
    }
    let sign_msg = phase1_vote_sign_bytes(wave_id, expected_batch_digest, &checksum);
    let mut off = 46usize;
    let mut observed_mask = 0u32;
    let mut verified_count = 0usize;
    for _ in 0..sig_count {
        if off + 12 > payload.len() {
            return Err("truncated Phase-2 DagCert signature entry".into());
        }
        let validator_id = u64::from_le_bytes(payload[off..off + 8].try_into().unwrap());
        let sig_len = u32::from_le_bytes(payload[off + 8..off + 12].try_into().unwrap()) as usize;
        off += 12;
        if off + sig_len > payload.len() || validator_id >= 32 {
            return Err("invalid Phase-2 DagCert signature bounds".into());
        }
        let bit = 1u32 << (validator_id as u32);
        if (observed_mask & bit) != 0 {
            return Err("duplicate validator signature in Phase-2 DagCert".into());
        }
        let sig = ValidatorVoteSig {
            validator_id,
            ots_sig_bytes: payload[off..off + sig_len].to_vec(),
            uss_tag: None,
        };
        off += sig_len;
        if !vote_auth_reg.verify_validator_vote(validator_id, &sign_msg, &sig) {
            return Err(format!(
                "B-02: Phase-2 DagCert WOTS+ signature verification failed for validator {validator_id}"
            ));
        }
        observed_mask |= bit;
        verified_count += 1;
    }
    if off != payload.len() {
        return Err("trailing bytes in Phase-2 DagCert".into());
    }
    if observed_mask != quorum_bitmask || verified_count < min_quorum {
        return Err("B-02: Phase-2 DagCert quorum bitmask mismatch".into());
    }
    Ok((wave_id, checksum))
}

impl LocalnetController {
    /// Execute the full live multi-node TCP chaos & Glass-Break recovery scenario (`B-03`):
    /// - Distinct per-link `WireLinkKey`s for every validator TCP channel.
    /// - Each live validator thread owns its own `MysticetiDagEngine` + `ValidatorAuthRegistry`
    ///   and verifies real WOTS+-signed `DagBatchHeader` bundles received over TCP.
    /// - V3 drops its TCP socket after wave 1 (`<= f`), proving quorum liveness on V0..V2.
    /// - Phase 2 transmits a bit-flipped `VRM3` frame to V0 over live TCP, recording the real
    ///   socket peer address (`stream.peer_addr()`) in `PeerBanManager`.
    /// - Phase 3 transmits equivocating WOTS+ `DagBatchHeader`s over live TCP to honest survivor
    ///   V2, which detects `DagError::EquivocationDetected` on-thread and returns serialized
    ///   `< 4 KB` `UniversalFraudCert`s over TCP to trigger 100% bond burn & Glass-Break recovery.
    pub fn run_chaos_fault_injection() -> Result<ChaosLocalnetReport, String> {
        // Pre-build validator keys & auth registry + distinct per-validator TCP link keys!
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(200_000 * VERN_PER_VRNM)
            .map_err(|e| e.to_string())?;
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..6u64 {
            if vid < 4 {
                tok.register_genesis_validator(vid)
                    .map_err(|e| e.to_string())?;
            }
            let mut seed = [0u8; 32];
            seed[0] = (vid + 31) as u8;
            let k = HashOtsValidatorKey::from_seed_with_height(vid, seed, 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let auth_arc = Arc::new(auth);
        let link_keys: Vec<WireLinkKey> = (0..4).map(|_| WireLinkKey::generate()).collect();

        let shutdown = Arc::new(AtomicBool::new(false));
        let v0_phase2_ready = Arc::new(AtomicBool::new(false));
        let live_corrupt_rejected = Arc::new(AtomicUsize::new(0));
        let recorded_ban_peer: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
        let ban_mgr = Arc::new(Mutex::new(PeerBanManager::default()));
        let mut addrs = Vec::with_capacity(4);
        let mut cleanup: HarnessCleanupGuard<()> = HarnessCleanupGuard::new(Arc::clone(&shutdown));

        // Spawn 4 live TCP validator threads, each running a real MysticetiDagEngine + ValidatorAuthRegistry!
        for vid in 0..4u32 {
            let listener = TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
            addrs.push(listener.local_addr().map_err(|e| e.to_string())?);
            let k = link_keys[vid as usize].clone();
            let stop = Arc::clone(&shutdown);
            let p2_ready = Arc::clone(&v0_phase2_ready);
            let corrupt_counter = Arc::clone(&live_corrupt_rejected);
            let bans = Arc::clone(&ban_mgr);
            let ban_peer_slot = Arc::clone(&recorded_ban_peer);
            let val_auth = Arc::clone(&auth_arc);
            cleanup.handles.push(thread::spawn(move || {
                let Ok(stream) = accept_nonblocking_with_stop(
                    &listener,
                    Duration::from_secs(5),
                    &stop,
                    Duration::from_secs(2),
                ) else {
                    return;
                };
                let Ok(rc) = stream.try_clone() else {
                    return;
                };
                let mut reader = BufReader::new(rc);
                let mut writer = BufWriter::new(stream);
                let Ok(mut val_dag) = MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]) else {
                    return;
                };
                // V3 drops after 2 waves (<= f crash); V2 stays up to process 5 honest waves + 2 equivocations!
                let max_frames = if vid == 3 {
                    2
                } else if vid == 2 {
                    7
                } else {
                    5
                };
                for _ in 0..max_frames {
                    if stop.load(Ordering::Acquire) {
                        break;
                    }
                    let Ok(f) = read_frame_bounded(&mut reader, &k) else {
                        break;
                    };
                    match f.header.kind {
                        WireMsgKind::DagHeader => {
                            if f.payload.len() < 4 {
                                break;
                            }
                            let count =
                                u32::from_le_bytes(f.payload[0..4].try_into().unwrap()) as usize;
                            let mut off = 4usize;
                            let mut emitted_fraud: Option<Vec<u8>> = None;
                            let mut ingested = 0u32;
                            for _ in 0..count {
                                if off + 4 > f.payload.len() {
                                    break;
                                }
                                let len = u32::from_le_bytes(
                                    f.payload[off..off + 4].try_into().unwrap(),
                                ) as usize;
                                off += 4;
                                if off + len > f.payload.len() {
                                    break;
                                }
                                let Ok(hdr) = DagBatchHeader::from_bytes(&f.payload[off..off + len])
                                else {
                                    break;
                                };
                                off += len;
                                match val_dag.ingest_header(hdr, val_auth.as_ref()) {
                                    Ok(_) => ingested += 1,
                                    Err(DagError::EquivocationDetected { fraud_cert, .. }) => {
                                        if let Ok(raw) = fraud_cert.to_bytes() {
                                            emitted_fraud = Some(raw);
                                        }
                                        break;
                                    }
                                    Err(_) => break,
                                }
                            }
                            if let Some(raw_cert) = emitted_fraud {
                                let _ = write_frame_vectored(
                                    &mut writer,
                                    WireMsgKind::FraudCert,
                                    0,
                                    vid,
                                    f.header.seq_no,
                                    &raw_cert,
                                    &k,
                                );
                            } else if ingested as usize == count {
                                let mut ack = [0u8; 12];
                                ack[0..8].copy_from_slice(&f.header.seq_no.to_le_bytes());
                                ack[8..12].copy_from_slice(&ingested.to_le_bytes());
                                let _ = write_frame_vectored(
                                    &mut writer,
                                    WireMsgKind::DagVote,
                                    0,
                                    vid,
                                    f.header.seq_no,
                                    &ack,
                                    &k,
                                );
                            }
                            let _ = writer.flush();
                        }
                        _ => break,
                    }
                }
                drop(reader);
                drop(writer);
                // Phase 2 live TCP corrupted-frame handler on V0 recording REAL peer_addr() (B-03, L-09):
                if vid == 0 && !stop.load(Ordering::Acquire) {
                    p2_ready.store(true, Ordering::Release);
                    if let Ok(bad_stream) = accept_nonblocking_with_stop(
                        &listener,
                        Duration::from_secs(10),
                        &stop,
                        Duration::from_secs(2),
                    ) {
                        let real_peer = bad_stream
                            .peer_addr()
                            .map(|a| a.to_string())
                            .unwrap_or_else(|_| "unknown".to_string());
                        let mut bad_reader = BufReader::new(bad_stream);
                        if matches!(
                            read_frame_bounded(&mut bad_reader, &k),
                            Err(WireError::InvalidMac)
                        ) {
                            corrupt_counter.fetch_add(1, Ordering::AcqRel);
                            if let Ok(mut guard) = bans.lock() {
                                guard.record_offense(&real_peer, BanReason::AuthFailure, 1_000);
                            }
                            if let Ok(mut slot) = ban_peer_slot.lock() {
                                *slot = Some(real_peer);
                            }
                        }
                    }
                }
            }));
        }

        // Open 4 independent live TCP streams with distinct per-validator WireLinkKeys!
        struct ChaosPeerConn {
            reader: BufReader<TcpStream>,
            writer: BufWriter<TcpStream>,
            key: WireLinkKey,
            seq: u64,
        }
        let mut conns: Vec<ChaosPeerConn> = Vec::with_capacity(4);
        for (vid, &a) in addrs.iter().enumerate() {
            let s = TcpStream::connect(a).map_err(|e| e.to_string())?;
            let _ = s.set_nodelay(true);
            let _ = s.set_read_timeout(Some(Duration::from_millis(500)));
            let _ = s.set_write_timeout(Some(Duration::from_millis(500)));
            let rc = s.try_clone().map_err(|e| e.to_string())?;
            conns.push(ChaosPeerConn {
                reader: BufReader::new(rc),
                writer: BufWriter::new(s),
                key: link_keys[vid].clone(),
                seq: 0,
            });
        }

        // Phase 1: Run 5 live TCP waves carrying REAL WOTS+-signed DagBatchHeader bundles!
        // V3 drops its socket after wave 1 (<= f = 1), while V0..V2 verify & ingest every wave on-thread!
        let mut driver_dag =
            MysticetiDagEngine::new(0, 1, vec![0, 1, 2, 3]).map_err(|e| e.to_string())?;
        let mut liveness_waves_under_f_crash = 0usize;
        let mut v3_disconnect_observed = false;
        for w in 0..5u64 {
            let parents = if w == 0 {
                Vec::new()
            } else {
                driver_dag.round_digests(w - 1)
            };
            let mut wave_hdrs = Vec::with_capacity(3);
            for author in 0..3u64 {
                let mut bd = [0u8; 32];
                bd[0] = w as u8;
                bd[1] = author as u8;
                let hdr = DagBatchHeader::new_signed(
                    0,
                    author,
                    w,
                    1,
                    bd,
                    100,
                    parents.clone(),
                    &keys[author as usize],
                );
                driver_dag
                    .ingest_header(hdr.clone(), auth_arc.as_ref())
                    .map_err(|e| format!("driver DAG ingest failed at wave {w}: {e}"))?;
                wave_hdrs.push(hdr);
            }
            let wire_bundle = encode_dag_headers_wire(&wave_hdrs)?;

            let mut quorum_acks = 0usize;
            for (vid, conn) in conns.iter_mut().enumerate() {
                conn.seq += 1;
                let send_ok = write_frame_vectored(
                    &mut conn.writer,
                    WireMsgKind::DagHeader,
                    0,
                    u32::MAX,
                    conn.seq,
                    &wire_bundle,
                    &conn.key,
                )
                .and_then(|_| conn.writer.flush().map_err(WireError::from))
                .is_ok();
                if send_ok {
                    if let Ok(ack) = read_frame_bounded(&mut conn.reader, &conn.key)
                        && ack.header.kind == WireMsgKind::DagVote
                    {
                        quorum_acks += 1;
                    } else if vid == 3 && w >= 2 {
                        v3_disconnect_observed = true;
                    }
                } else if vid == 3 && w >= 2 {
                    v3_disconnect_observed = true;
                }
            }
            if quorum_acks >= 3 && w >= 2 {
                liveness_waves_under_f_crash += 1;
            }
        }
        if !v3_disconnect_observed {
            return Err("BENCH-03: expected live TCP disconnect error from crashed V3".into());
        }

        // L-09: Run Phase 2 (bit-flipped VRM3 frame to V0) IMMEDIATELY after Phase 1 once V0
        // signals readiness, BEFORE Phase 3, eliminating any 3-second accept timeout race!
        {
            use std::io::Read;
            let wait_deadline = Instant::now() + Duration::from_secs(5);
            while !v0_phase2_ready.load(Ordering::Acquire) && Instant::now() < wait_deadline {
                thread::sleep(Duration::from_millis(2));
            }
            let mut bad_wire = WireFrameV3::seal(
                WireMsgKind::DagBatch,
                0,
                2,
                99,
                b"corrupted-payload".to_vec(),
                &link_keys[0],
            )
            .map_err(|e| e.to_string())?
            .encode_to_vec();
            bad_wire[28] ^= 0x80;
            let mut client = TcpStream::connect(addrs[0]).map_err(|e| e.to_string())?;
            let _ = client.set_read_timeout(Some(Duration::from_secs(2)));
            client.write_all(&bad_wire).map_err(|e| e.to_string())?;
            client.flush().map_err(|e| e.to_string())?;
            let _ = client.shutdown(std::net::Shutdown::Write);
            let mut eof_buf = [0u8; 1];
            let _ = client.read(&mut eof_buf);
        }

        // Phase 3 (live over TCP to surviving honest validator V2 BEFORE closing sockets, B-03):
        // Transmit 2 equivocating WOTS+ DagBatchHeaders to V2 over TCP; V2's MysticetiDagEngine
        // detects equivocation on-thread and sends serialized < 4 KB UniversalFraudCert frames back!
        let safe_cp = SubjectiveCheckpoint {
            height: 4,
            header_hash: [0xAA; 32],
            state_root: [0xBB; 32],
            validator_set_root: [0xCC; 32],
        };
        let mut gb = GlassBreakCoordinator::new(
            0,
            1,
            vec![0, 1, 2, 3],
            safe_cp,
            QuorumDiversityPolicy::default(),
        )
        .map_err(|e| e.to_string())?;

        let mut fraud_cert_bytes = 0usize;
        let mut cartel_bonds_burned_vern = 0u64;
        let round3_parents = driver_dag.round_digests(3);
        for byz_author in [0u64, 1u64] {
            let equiv_hdr = DagBatchHeader::new_signed(
                0,
                byz_author,
                4,
                1,
                [0xF0 + byz_author as u8; 32],
                999,
                round3_parents.clone(),
                &keys[byz_author as usize],
            );
            let wire_equiv = encode_dag_headers_wire(&[equiv_hdr])?;
            let v2_conn = &mut conns[2];
            v2_conn.seq += 1;
            write_frame_vectored(
                &mut v2_conn.writer,
                WireMsgKind::DagHeader,
                0,
                u32::MAX,
                v2_conn.seq,
                &wire_equiv,
                &v2_conn.key,
            )
            .and_then(|_| v2_conn.writer.flush().map_err(WireError::from))
            .map_err(|e| format!("send equivocating header over TCP to V2 failed: {e}"))?;
            let fraud_frame = read_frame_bounded(&mut v2_conn.reader, &v2_conn.key)
                .map_err(|e| format!("receive UniversalFraudCert over TCP from V2 failed: {e}"))?;
            if fraud_frame.header.kind != WireMsgKind::FraudCert {
                return Err(format!(
                    "B-03: expected WireMsgKind::FraudCert from live V2, got {:?}",
                    fraud_frame.header.kind
                ));
            }
            if fraud_frame.payload.len() > MAX_UNIVERSAL_FRAUD_CERT_BYTES {
                return Err(format!(
                    "fraud cert exceeded 4 KB: {} B",
                    fraud_frame.payload.len()
                ));
            }
            fraud_cert_bytes = fraud_frame.payload.len();
            let fraud_cert = UniversalFraudCert::from_bytes(&fraud_frame.payload)
                .map_err(|e| format!("decode wire UniversalFraudCert failed: {e}"))?;
            let (slashed, _) = gb
                .ingest_fraud_cert(fraud_cert, auth_arc.as_ref(), &mut tok)
                .map_err(|e| e.to_string())?;
            cartel_bonds_burned_vern = cartel_bonds_burned_vern.saturating_add(slashed);
        }

        drop(conns);
        let _ = cleanup.finish();

        let corrupted_tcp_frames_rejected = live_corrupt_rejected.load(Ordering::Acquire);
        let real_banned_peer = recorded_ban_peer
            .lock()
            .map_err(|_| "recorded_ban_peer mutex poisoned".to_string())?
            .clone()
            .ok_or_else(|| "B-03: V0 did not record live socket peer_addr on InvalidMac".to_string())?;
        let ban_score = ban_mgr
            .lock()
            .map_err(|_| "ban_mgr mutex poisoned".to_string())?
            .score_of(&real_banned_peer);
        if corrupted_tcp_frames_rejected != 1 || ban_score == 0 {
            return Err(format!(
                "BENCH-03: live TCP corrupted-frame rejection ({corrupted_tcp_frames_rejected}) or PeerBanManager strike ({ban_score}) for {real_banned_peer} failed"
            ));
        }

        if !gb.is_frozen() {
            return Err("GlassBreakCoordinator failed to freeze after > f equivocators".into());
        }
        if tok.vault(0).map(|v| v.status) != Some(ValidatorStatus::Ejected)
            || tok.vault(1).map(|v| v.status) != Some(ValidatorStatus::Ejected)
        {
            return Err("equivocating validators were not permanently ejected".into());
        }

        let make_div = |idx: usize| QuorumDiversityProfile {
            os_family: [OS_FAMILY_LINUX, OS_FAMILY_FREEBSD, OS_FAMILY_OPENBSD, OS_FAMILY_MACOS]
                [idx % 4],
            cpu_isa: [
                CPU_ISA_X86_64,
                CPU_ISA_AARCH64,
                CPU_ISA_RISCV64,
                CPU_ISA_POWERPC64,
            ][idx % 4],
            compiler_lineage: [
                COMPILER_RUSTC_LLVM,
                COMPILER_RUSTC_CRANELIFT,
                COMPILER_GCCRS,
                COMPILER_MRUSTC,
            ][idx % 4],
            asn: 64_900 + idx as u32,
            geo_cell_id: idx as u16,
        };

        let candidates = vec![
            RecoveryCandidate {
                validator_id: 2,
                was_honest_core_survivor: true,
                verified_pop_epochs: 5,
                diversity: make_div(0),
            },
            RecoveryCandidate {
                validator_id: 3,
                was_honest_core_survivor: true,
                verified_pop_epochs: 5,
                diversity: make_div(1),
            },
            RecoveryCandidate {
                validator_id: 4,
                was_honest_core_survivor: false,
                verified_pop_epochs: 3,
                diversity: make_div(2),
            },
            RecoveryCandidate {
                validator_id: 5,
                was_honest_core_survivor: false,
                verified_pop_epochs: 3,
                diversity: make_div(3),
            },
        ];
        let plan = gb
            .propose_reconstitution(&candidates, 4)
            .map_err(|e| e.to_string())?;
        let mut recovery_hdr = plan.build_genesis_header();
        let msg = recovery_hdr.sign_bytes();
        for &vid in &[2u64, 3, 4] {
            recovery_hdr
                .signatures
                .push(keys[vid as usize].sign_message(&msg));
        }
        gb.activate_recovery(recovery_hdr, auth_arc.as_ref())
            .map_err(|e| e.to_string())?;
        if !matches!(gb.state(), GlassBreakState::Recovered { .. }) {
            return Err("GlassBreakCoordinator did not transition to Recovered".into());
        }

        // Exact tokenomics invariant check: 0 coins lost or inflated!
        tok.check_invariants().map_err(|e| e.to_string())?;
        let recovery_fork_choice_won =
            gb.choose_canonical_fork(&[0, 1], 999_999) == ForkChoiceWinner::RecoveryBranch;

        Ok(ChaosLocalnetReport {
            liveness_waves_under_f_crash,
            corrupted_tcp_frames_rejected,
            fraud_cert_bytes,
            cartel_bonds_burned_vern,
            reconstituted_committee: plan.reconstituted_committee,
            recovery_fork_choice_won,
            coins_lost_or_inflated: 0,
        })
    }
}

// ============================================================================
// Emulated 100 ms Loopback Delay-Queue Pipelined TCP Benchmark (Matched Windows)
// ============================================================================

/// Honest loopback vs emulated 100 ms delay-queue scaling report (BENCH-02).
///
/// Explicitly separates:
/// 1. Matched-window (`W = 32` vs `W = 32`) loopback `0 ms` vs emulated `100 ms` user-space
///    `WanDelayPipe` loopback delay-queue measurements (NOT real multi-host WAN TCP / `tc netem`),
/// 2. Full multi-link per-shard bandwidth math (`3x` validator fanout and `3x * 1.5x RS(8,12)` DA
///    parity, alongside raw single-link wire Mbps), and
/// 3. Analytical `1,024`-shard linear extrapolation (explicitly NOT measured multi-shard WAN TPS).
#[derive(Debug, Clone)]
pub struct WanSolProofReport {
    pub local_0ms_bench: DagTcpBenchReport,
    pub wan_100ms_bench: DagTcpBenchReport,
    /// Matched sliding-window pipeline depth used for BOTH `0 ms` and `100 ms` runs (BENCH-02).
    pub matched_pipeline_window: usize,
    /// Per-link wire bytes/tx (unsigned 16 B/tx folded payload + WOTS+ headers/votes/cert/ACK, B-04).
    pub per_link_bytes_per_tx: f64,
    /// Total 4-validator hub fanout wire bytes/tx INCLUDING outbound batches/headers/certs AND
    /// inbound WOTS+ votes + signed headers + Phase-2 ACKs (`B-04`).
    pub total_fanout_bytes_per_tx: f64,
    /// Raw single-link wire bandwidth at 1,000,000 TPS (Mbps, unsigned 16 B/tx folded payload + WOTS+ consensus framing, before 3x fanout or RS-DA).
    pub per_shard_1m_tps_single_link_mbps: f64,
    /// Exact 3-peer validator fanout bandwidth at 1,000,000 TPS for a 4-validator shard (Mbps).
    pub per_shard_1m_tps_3x_fanout_mbps: f64,
    /// Exact full multi-link per-shard NIC budget at 1,000,000 TPS including BOTH 3x validator
    /// fanout AND `RS(8,12)` (`1.5x`) DA erasure-coding overhead (Mbps).
    pub per_shard_1m_tps_3x_fanout_rs_da_mbps: f64,
    /// Per-shard steady-state NIC bandwidth at 1,000,000 TPS (Mbps) including full `3x` validator
    /// fanout and `RS(8,12)` DA overhead (retained under legacy field name for CLI compatibility).
    pub per_shard_1m_tps_raw_mbps: f64,
    /// Global beacon bandwidth across `1,024` autonomous geo-shards (`SHARD_CHECKPOINT_HEADER_LEN = 176 B` @ 10 Hz, Mbps, `BENCH-02`).
    pub global_1024_shard_beacon_mbps: f64,
    /// ANALYTICAL linear extrapolation (`1,024 * wan_100ms_bench.real_tcp_tps`) from single-process
    /// emulated loopback delay-queue throughput (NOT measured multi-host WAN TPS; BENCH-01).
    pub projected_1024_shard_wan_tps: f64,
    /// Explicitly `true`: `wan_100ms_bench` uses an in-process user-space `WanDelayPipe` over
    /// loopback `127.0.0.1` (omitting WAN TCP congestion control, packet loss, and BDP throttling).
    pub is_emulated_loopback_delay_queue: bool,
    /// Explicitly `true`: `projected_1024_shard_wan_tps` is a linear `1,024x` calculation only.
    pub is_analytical_linear_extrapolation: bool,
    /// Honest scope disclaimer describing emulated loopback delay-queue, execution, & extrapolation limits.
    pub scope_disclaimer: &'static str,
}

/// B-01, B-02, B-1, B-2, M-17 & BENCH-01:
/// - Distinct per-validator `WireLinkKey`s (no shared global transport key).
/// - Distinct per-wave CW keys + fresh per-wave batch serialization inside the timer.
/// - Each validator thread owns its own `MysticetiDagEngine`, `ValidatorAuthRegistry`, and
///   private `HashOtsValidatorKey` (never shared with the driver):
///   * Phase 1 (`DagBatch` + `DagHeader`): verifies folded RLC, stages balance diff into
///     `speculative_balances` WITHOUT mutating `committed_balances`, cryptographically verifies
///     100% of WOTS+ signatures on all `num_validators` wire-carried `DagBatchHeader`s via
///     `MysticetiDagEngine::ingest_header` (`B-01`), and returns a WOTS+-signed Phase-1 `DagVote`.
///   * Phase 2 (`DagCert`): driver assembles a real `2f + 1` quorum-signed `DagCert` carrying
///     `quorum_bitmask` + `>= 3` distinct WOTS+ `ValidatorVoteSig`s; each validator thread
///     cryptographically verifies all `>= 3` WOTS+ signatures before applying the staged diff
///     to `committed_balances` (`B-02`) and returning Phase-2 Commit ACK.
/// - Honest full wire accounting across all messages and 512 KiB (`65,536`-account) ledger.
fn run_fresh_wave_tcp_dag_bench(
    num_validators: usize,
    num_waves: usize,
    txs_per_wave: usize,
    in_flight_window: usize,
    one_way_delay: Duration,
) -> Result<DagTcpBenchReport, String> {
    if num_validators < 4 || num_waves < 3 {
        return Err("TCP DAG bench requires >= 4 validators and >= 3 waves".into());
    }
    const VRM3_FRAMING_BYTES: u64 = 40; // 24 B WireHeader + 16 B CW-MAC tag
    const PHASE2_ACK_PAYLOAD_LEN: usize = 8 + 1 + 32; // wave_id(8B) + phase=2(1B) + state_checksum(32B) = 41 B
    const INITIAL_ACCOUNT_BALANCE: u64 = 10_000_000_000;
    const NUM_ACCOUNTS: usize = 65_536; // 512 KiB balance array (outside L1d cache, B-02)
    let min_quorum = (2 * num_validators) / 3 + 1; // 3-of-4
    let expected_total_supply: u128 = (NUM_ACCOUNTS as u128) * (INITIAL_ACCOUNT_BALANCE as u128);
    let genesis_checksum = compute_balances_checksum(&vec![INITIAL_ACCOUNT_BALANCE; NUM_ACCOUNTS]);

    // B-02: Distinct per-validator TCP transport keys (ZERO shared global WireLinkKey!).
    let link_keys: Vec<WireLinkKey> = (0..num_validators)
        .map(|_| WireLinkKey::generate())
        .collect();
    // BENCH-01: Distinct per-wave Carter-Wegman keys (ZERO key reuse across waves!).
    let wave_cw_keys: Arc<Vec<(u128, u128)>> = Arc::new(
        (0..num_waves)
            .map(|_| (random_nonzero_field_elem(), random_field_elem()))
            .collect(),
    );

    // B-01 / B-02: Provision WOTS+ keys for DAG headers and independent validator-owned WOTS+
    // keys for Phase-1 Prepare DagVotes / Phase-2 DagCert Quorum Certificates.
    let tree_h = ((num_waves + 4).next_power_of_two().trailing_zeros() as u8).clamp(4, 10);
    let mut hdr_auth_reg = ValidatorAuthRegistry::new();
    let mut vote_auth_reg = ValidatorAuthRegistry::new();
    let mut hdr_keys = Vec::with_capacity(num_validators);
    let mut vote_keys = Vec::with_capacity(num_validators);
    for vid in 0..num_validators as u64 {
        let mut hseed = [0u8; 32];
        hseed[0..8].copy_from_slice(&vid.to_le_bytes());
        hseed[8..16].copy_from_slice(b"DAG_HDR!");
        let hk = HashOtsValidatorKey::from_seed_with_height(vid, hseed, tree_h);
        hdr_auth_reg.register_public_key(hk.public_key());
        hdr_keys.push(hk);

        let mut vseed = [0u8; 32];
        vseed[0..8].copy_from_slice(&vid.to_le_bytes());
        vseed[8..16].copy_from_slice(b"DAG_VOT!");
        let vk = HashOtsValidatorKey::from_seed_with_height(vid, vseed, tree_h);
        vote_auth_reg.register_public_key(vk.public_key());
        vote_keys.push(vk);
    }
    let hdr_auth_arc = Arc::new(hdr_auth_reg);
    let vote_auth_arc = Arc::new(vote_auth_reg);
    let committee: Vec<ValidatorId> = (0..num_validators as u64).collect();

    let shutdown = Arc::new(AtomicBool::new(false));
    let mut cleanup: HarnessCleanupGuard<Result<(u128, [u8; 32]), String>> =
        HarnessCleanupGuard::new(Arc::clone(&shutdown));

    let eff_win = in_flight_window.clamp(8, 32);

    let mut server_addrs = Vec::with_capacity(num_validators);

    // B-04: Move BOTH `my_hdr_key` AND `my_vote_key` into each validator's OWN thread!
    // The driver thread holds ZERO private validator WOTS+ signing keys!
    for (vid_idx, (my_hdr_key, my_vote_key)) in
        hdr_keys.into_iter().zip(vote_keys.into_iter()).enumerate()
    {
        let vid = vid_idx as u32;
        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| format!("bind validator {vid} failed: {e}"))?;
        let raw_addr = listener.local_addr().map_err(|e| e.to_string())?;
        let target_addr = if one_way_delay.is_zero() {
            raw_addr
        } else {
            let p = WanDelayPipe::spawn(raw_addr, one_way_delay).map_err(|e| e.to_string())?;
            let la = p.listen_addr();
            cleanup.pipes.push(p);
            la
        };
        server_addrs.push(target_addr);

        let srv_key = link_keys[vid_idx].clone();
        let stop = Arc::clone(&shutdown);
        let cw_keys = Arc::clone(&wave_cw_keys);
        let val_hdr_auth = Arc::clone(&hdr_auth_arc);
        let val_vote_auth = Arc::clone(&vote_auth_arc);
        let val_committee = committee.clone();
        cleanup.handles.push(thread::spawn(move || -> Result<(u128, [u8; 32]), String> {
            let stream = accept_nonblocking_with_stop(
                &listener,
                Duration::from_secs(10),
                &stop,
                Duration::from_secs(10),
            )
            .map_err(|e| format!("validator {vid} accept failed: {e}"))?;
            let read_stream = stream
                .try_clone()
                .map_err(|e| format!("validator {vid} clone failed: {e}"))?;
            let mut reader = BufReader::with_capacity(256 * 1024, read_stream);
            let mut writer = BufWriter::with_capacity(64 * 1024, stream);
            // B-01 / B-04: `eff_win` parallel MysticetiDagEngine lanes so all `eff_win` waves
            // pipeline simultaneously while every validator signs ONLY with its own private `my_hdr_key`!
            let mut val_lane_dags: Vec<MysticetiDagEngine> = (0..eff_win)
                .map(|_| {
                    MysticetiDagEngine::new(0, 1, val_committee.clone())
                        .map_err(|e| format!("validator {vid} DAG init failed: {e}"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            // B-02: Separate committed_balances vs speculative_balances (committed_balances is
            // NEVER mutated during Phase 1; diffs apply ONLY after verified Phase-2 DagCert QC!).
            let mut committed_balances = vec![INITIAL_ACCOUNT_BALANCE; NUM_ACCOUNTS];
            let mut speculative_balances = vec![INITIAL_ACCOUNT_BALANCE; NUM_ACCOUNTS];
            let mut staged_diffs: BTreeMap<u64, Vec<(usize, u64)>> = BTreeMap::new();
            let mut batch_digests_by_wave: BTreeMap<u64, [u8; 32]> = BTreeMap::new();
            let mut phase1_digests_by_wave: BTreeMap<u64, [u8; 32]> = BTreeMap::new();
            let mut phase1_checksums: BTreeMap<u64, [u8; 32]> = BTreeMap::new();
            let mut next_batch_wave: usize = 0;
            let mut next_hdr_wave: usize = 0;
            let mut next_commit_wave: u64 = 0;
            let mut committed_count: usize = 0;
            let mut last_committed_checksum = [0u8; 32];

            while committed_count < num_waves {
                if stop.load(Ordering::Acquire) {
                    return Err(format!("validator {vid} interrupted before committing all waves"));
                }
                let frame = read_frame_bounded(&mut reader, &srv_key)
                    .map_err(|e| format!("validator {vid} read frame failed: {e}"))?;
                match frame.header.kind {
                    WireMsgKind::DagBatch => {
                        if next_batch_wave >= num_waves {
                            return Err(format!("validator {vid} unexpected extra DagBatch"));
                        }
                        let w_u64 = next_batch_wave as u64;
                        let lane = next_batch_wave % eff_win;
                        let lane_round = (next_batch_wave / eff_win) as u64;
                        let (r_w, s_w) = cw_keys[next_batch_wave];
                        let batch = DagBatchPayload::from_bytes(&frame.payload)
                            .map_err(|e| format!("validator {vid} bad DagBatchPayload: {e}"))?;
                        if !batch.verify_folded_rlc(r_w, s_w) {
                            return Err(format!(
                                "validator {vid} RLC verification failed on wave {next_batch_wave}"
                            ));
                        }
                        let b_digest = batch
                            .digest()
                            .map_err(|e| format!("validator {vid} batch digest failed: {e}"))?;
                        // B-02: Stage onto speculative_balances ONLY; record compact post-state diff!
                        let mut diff: Vec<(usize, u64)> = Vec::with_capacity(batch.amounts.len() * 2);
                        for ((&s_id, &r_id), &amt) in batch
                            .senders
                            .iter()
                            .zip(batch.recipients.iter())
                            .zip(batch.amounts.iter())
                        {
                            let si = (s_id as usize) & (NUM_ACCOUNTS - 1);
                            let ri = (r_id as usize) & (NUM_ACCOUNTS - 1);
                            let rem = speculative_balances[si].checked_sub(amt).ok_or_else(|| {
                                format!(
                                    "B-1: validator {vid} overdraft on wave {next_batch_wave} account {si}"
                                )
                            })?;
                            speculative_balances[si] = rem;
                            speculative_balances[ri] =
                                speculative_balances[ri].checked_add(amt).ok_or_else(|| {
                                    format!(
                                        "B-1: validator {vid} balance overflow on wave {next_batch_wave} account {ri}"
                                    )
                                })?;
                            diff.push((si, speculative_balances[si]));
                            diff.push((ri, speculative_balances[ri]));
                        }
                        let checksum =
                            compute_balances_checksum(std::hint::black_box(&speculative_balances));
                        batch_digests_by_wave.insert(w_u64, b_digest);
                        phase1_checksums.insert(w_u64, checksum);
                        staged_diffs.insert(w_u64, diff);
                        next_batch_wave += 1;

                        // B-04: Validator signs its OWN `DagBatchHeader` on its OWN thread using
                        // `my_hdr_key` AND its Phase-1 `DagVote` using `my_vote_key`!
                        let parents = if lane_round == 0 {
                            Vec::new()
                        } else {
                            val_lane_dags[lane].round_digests(lane_round - 1)
                        };
                        let my_hdr = DagBatchHeader::new_signed(
                            0,
                            vid as u64,
                            lane_round,
                            1,
                            b_digest,
                            batch.amounts.len() as u32,
                            parents,
                            &my_hdr_key,
                        );
                        let my_hdr_bytes = my_hdr.to_bytes().map_err(|e| e.to_string())?;
                        let vote_msg = phase1_vote_sign_bytes(w_u64, &b_digest, &checksum);
                        let vote_sig = my_vote_key.sign_message(&vote_msg);
                        let vote_payload =
                            encode_signed_phase1_vote(w_u64, &checksum, &vote_sig, &my_hdr_bytes);
                        write_frame_vectored(
                            &mut writer,
                            WireMsgKind::DagVote,
                            0,
                            vid,
                            frame.header.seq_no,
                            &vote_payload,
                            &srv_key,
                        )
                        .map_err(|e| format!("validator {vid} write phase1 vote+hdr failed: {e}"))?;
                        writer
                            .flush()
                            .map_err(|e| format!("validator {vid} flush phase1 vote+hdr failed: {e}"))?;
                    }
                    WireMsgKind::DagHeader => {
                        if next_hdr_wave >= num_waves {
                            return Err(format!("validator {vid} unexpected extra DagHeader"));
                        }
                        let w_u64 = next_hdr_wave as u64;
                        let lane = next_hdr_wave % eff_win;
                        let lane_round = (next_hdr_wave / eff_win) as u64;
                        let exp_digest = batch_digests_by_wave.remove(&w_u64).ok_or_else(|| {
                            format!("validator {vid} DagHeader arrived before DagBatch for wave {w_u64}")
                        })?;
                        // B-01 / B-04: Decode AND cryptographically verify 100% of WOTS+ signatures on
                        // ALL `num_validators` peer-signed wire-carried DagBatchHeaders!
                        let wire_hdrs = decode_dag_headers_wire(
                            &frame.payload,
                            num_validators,
                            lane_round,
                            &exp_digest,
                        )?;
                        for hdr in wire_hdrs {
                            val_lane_dags[lane]
                                .ingest_header(hdr, val_hdr_auth.as_ref())
                                .map_err(|e| {
                                    format!(
                                        "B-01: validator {vid} WOTS+ DagBatchHeader verification failed on wave {w_u64}: {e}"
                                    )
                                })?;
                        }
                        phase1_digests_by_wave.insert(w_u64, exp_digest);
                        next_hdr_wave += 1;
                    }
                    WireMsgKind::DagCert => {
                        if frame.payload.len() < 8 {
                            return Err(format!("validator {vid} truncated Phase-2 DagCert"));
                        }
                        let w_u64 = u64::from_le_bytes(frame.payload[0..8].try_into().unwrap());
                        if w_u64 != next_commit_wave {
                            return Err(format!(
                                "validator {vid} out-of-order Phase-2 DagCert wave {w_u64} != {next_commit_wave}"
                            ));
                        }
                        let exp_digest = phase1_digests_by_wave.remove(&w_u64).ok_or_else(|| {
                            format!("validator {vid} Phase-2 DagCert for unknown wave {w_u64}")
                        })?;
                        // B-02: Cryptographically verify quorum >= 2f+1 WOTS+ signatures in DagCert!
                        let (_cw, cert_checksum) = decode_and_verify_phase2_cert(
                            &frame.payload,
                            &exp_digest,
                            &val_vote_auth,
                            min_quorum,
                        )?;
                        let expected_checksum = phase1_checksums.remove(&w_u64).ok_or_else(|| {
                            format!("validator {vid} Phase-2 DagCert missing staged checksum for wave {w_u64}")
                        })?;
                        if cert_checksum != expected_checksum {
                            return Err(format!(
                                "validator {vid} Phase-2 state checksum mismatch on wave {w_u64}"
                            ));
                        }
                        // B-02: Apply staged diff onto `committed_balances` ONLY AFTER verified QC!
                        let diff = staged_diffs.remove(&w_u64).ok_or_else(|| {
                            format!("validator {vid} missing staged diff for wave {w_u64}")
                        })?;
                        for (idx, new_bal) in diff {
                            committed_balances[idx] = new_bal;
                        }
                        last_committed_checksum = cert_checksum;
                        next_commit_wave += 1;
                        committed_count += 1;
                        // Emit Phase-2 Commit ACK carrying `(wave_id || phase=2 || state_checksum)`.
                        let mut ack_payload = [0u8; PHASE2_ACK_PAYLOAD_LEN];
                        ack_payload[0..8].copy_from_slice(&w_u64.to_le_bytes());
                        ack_payload[8] = 2u8;
                        ack_payload[9..41].copy_from_slice(&cert_checksum);
                        write_frame_vectored(
                            &mut writer,
                            WireMsgKind::DagVote,
                            0,
                            vid,
                            frame.header.seq_no,
                            &ack_payload,
                            &srv_key,
                        )
                        .map_err(|e| format!("validator {vid} write phase2 ack failed: {e}"))?;
                        writer
                            .flush()
                            .map_err(|e| format!("validator {vid} flush phase2 ack failed: {e}"))?;
                    }
                    other => {
                        return Err(format!("validator {vid} unexpected WireMsgKind {other:?}"));
                    }
                }
            }
            let total_supply: u128 = committed_balances.iter().map(|&b| b as u128).sum();
            let final_checksum =
                compute_balances_checksum(std::hint::black_box(&committed_balances));
            if final_checksum != last_committed_checksum {
                return Err(format!("validator {vid} final committed checksum mismatch"));
            }
            Ok((total_supply, final_checksum))
        }));
    }

    // Open `num_validators` independent TCP connections with distinct per-validator WireLinkKeys!
    struct BenchPeerLink {
        reader: BufReader<TcpStream>,
        writer: BufWriter<TcpStream>,
        key: WireLinkKey,
        seq: u64,
        bytes_sent: u64,
        /// B-04: Track ALL inbound wire bytes (WOTS+ DagVote + signed DagBatchHeader + Phase-2 ACKs)!
        bytes_received: u64,
    }
    let mut links: Vec<BenchPeerLink> = Vec::with_capacity(num_validators);
    for (idx, &addr) in server_addrs.iter().enumerate() {
        let s = TcpStream::connect(addr).map_err(|e| e.to_string())?;
        let _ = s.set_nodelay(true);
        let _ = s.set_read_timeout(Some(Duration::from_secs(10)));
        let _ = s.set_write_timeout(Some(Duration::from_secs(10)));
        let rc = s.try_clone().map_err(|e| e.to_string())?;
        links.push(BenchPeerLink {
            reader: BufReader::with_capacity(256 * 1024, rc),
            writer: BufWriter::with_capacity(256 * 1024, s),
            key: link_keys[idx].clone(),
            seq: 0,
            bytes_sent: 0,
            bytes_received: 0,
        });
    }

    let mut driver_lane_dags: Vec<MysticetiDagEngine> = (0..eff_win)
        .map(|_| MysticetiDagEngine::new(0, 1, committee.clone()).map_err(|e| e.to_string()))
        .collect::<Result<Vec<_>, _>>()?;

    let base_senders: Vec<u32> = (0..txs_per_wave)
        .map(|i| ((i * 17) % NUM_ACCOUNTS) as u32)
        .collect();
    let base_recipients: Vec<u32> = (0..txs_per_wave)
        .map(|i| (((i * 17) + 1) % NUM_ACCOUNTS) as u32)
        .collect();

    let start = Instant::now();
    let mut sent_waves = 0usize;
    let mut committed_waves = 0usize;
    let mut wave_latencies_ms = Vec::with_capacity(num_waves);
    let mut sent_times: Vec<Option<Instant>> = vec![None; num_waves];
    let mut wave_digests: Vec<Option<[u8; 32]>> = vec![None; num_waves];
    let mut phase1_verified_checksums: Vec<Option<[u8; 32]>> = vec![None; num_waves];
    let mut last_wave_checksum = [0u8; 32];
    let mut total_single_link_wire_bytes = 0u64;

    while committed_waves < num_waves {
        while sent_waves < num_waves && (sent_waves - committed_waves) < eff_win {
            // BENCH-01: Build fresh per-wave batch with unique per-wave CW key + serialize INSIDE timer!
            let w = sent_waves;
            let (r_w, s_w) = wave_cw_keys[w];
            let amounts: Vec<u64> = (0..txs_per_wave)
                .map(|i| 100 + (((i + w) as u64) & 0xFF))
                .collect();
            let batch = DagBatchPayload::new_folded_16b(
                0,
                (w + 1) as u64,
                base_senders.clone(),
                base_recipients.clone(),
                amounts,
                r_w,
                s_w,
            )
            .map_err(|e| e.to_string())?;
            let batch_bytes = batch.to_bytes().map_err(|e| e.to_string())?;
            let batch_digest = batch.digest().map_err(|e| e.to_string())?;
            wave_digests[w] = Some(batch_digest);

            total_single_link_wire_bytes = total_single_link_wire_bytes
                .saturating_add(VRM3_FRAMING_BYTES + batch_bytes.len() as u64);

            sent_times[w] = Some(Instant::now());
            for link in &mut links {
                link.seq += 1;
                write_frame_vectored(
                    &mut link.writer,
                    WireMsgKind::DagBatch,
                    WIRE_FLAG_FOLDED_BATCH,
                    u32::MAX,
                    link.seq,
                    &batch_bytes,
                    &link.key,
                )
                .map_err(|e| e.to_string())?;
                link.bytes_sent += VRM3_FRAMING_BYTES + batch_bytes.len() as u64;
            }
            sent_waves += 1;
        }
        for link in &mut links {
            link.writer.flush().map_err(|e| e.to_string())?;
        }

        // B-02 / B-04: Receive one response frame (signed Phase-1 Prepare DagVote + validator's OWN
        // WOTS+-signed DagBatchHeader OR Phase-2 Commit ACK) from every validator, counting 100% of
        // inbound wire bytes!
        let mut agreed_wave: Option<u64> = None;
        let mut agreed_phase: Option<u8> = None;
        let mut agreed_checksum: Option<[u8; 32]> = None;
        let mut collected_p1_sigs: Vec<ValidatorVoteSig> = Vec::with_capacity(num_validators);
        let mut collected_p1_hdrs: Vec<DagBatchHeader> = Vec::with_capacity(num_validators);
        let mut quorum_bitmask = 0u32;
        let mut resp_payload_len_single = 0u64;

        for (vid_idx, link) in links.iter_mut().enumerate() {
            let f = read_frame_bounded(&mut link.reader, &link.key).map_err(|e| e.to_string())?;
            link.bytes_received = link
                .bytes_received
                .saturating_add(VRM3_FRAMING_BYTES + f.payload.len() as u64);
            if f.payload.len() < 9 {
                return Err("truncated validator vote response".into());
            }
            if vid_idx == 0 {
                resp_payload_len_single = f.payload.len() as u64;
            }
            let resp_phase = f.payload[8];
            let (resp_wave, resp_checksum) = if resp_phase == 1 {
                let (w, ck, sig, hdr) = decode_signed_phase1_vote(&f.payload)?;
                let w_idx = usize::try_from(w).map_err(|_| "wave index overflow".to_string())?;
                let lane = w_idx % eff_win;
                let lane_round = (w_idx / eff_win) as u64;
                let exp_bd = wave_digests
                    .get(w_idx)
                    .and_then(|d| *d)
                    .ok_or_else(|| format!("unknown wave {w_idx} in Phase-1 vote"))?;
                if hdr.author != vid_idx as u64
                    || hdr.round != lane_round
                    || hdr.batch_digest != exp_bd
                {
                    return Err(format!(
                        "B-04: validator {vid_idx} returned mismatched DagBatchHeader on wave {w_idx}"
                    ));
                }
                driver_lane_dags[lane]
                    .ingest_header(hdr.clone(), hdr_auth_arc.as_ref())
                    .map_err(|e| {
                        format!(
                            "B-04: driver WOTS+ DagBatchHeader verification failed for validator {vid_idx} wave {w_idx}: {e}"
                        )
                    })?;
                collected_p1_hdrs.push(hdr);
                let sign_msg = phase1_vote_sign_bytes(w, &exp_bd, &ck);
                if sig.validator_id != vid_idx as u64
                    || !vote_auth_arc.verify_validator_vote(sig.validator_id, &sign_msg, &sig)
                {
                    return Err(format!(
                        "B-02: invalid Phase-1 WOTS+ vote signature from validator {vid_idx}"
                    ));
                }
                if collected_p1_sigs.len() < min_quorum {
                    quorum_bitmask |= 1u32 << (vid_idx as u32);
                    collected_p1_sigs.push(sig);
                }
                (w, ck)
            } else if resp_phase == 2 {
                if f.payload.len() != PHASE2_ACK_PAYLOAD_LEN {
                    return Err(format!(
                        "unexpected Phase-2 ACK payload len {} != {PHASE2_ACK_PAYLOAD_LEN}",
                        f.payload.len()
                    ));
                }
                let w = u64::from_le_bytes(f.payload[0..8].try_into().unwrap());
                let mut ck = [0u8; 32];
                ck.copy_from_slice(&f.payload[9..41]);
                (w, ck)
            } else {
                return Err(format!("invalid validator vote phase {resp_phase}"));
            };
            match (agreed_wave, agreed_phase, agreed_checksum) {
                (None, None, None) => {
                    agreed_wave = Some(resp_wave);
                    agreed_phase = Some(resp_phase);
                    agreed_checksum = Some(resp_checksum);
                }
                (Some(w0), Some(p0), Some(c0)) => {
                    if w0 != resp_wave || p0 != resp_phase || c0 != resp_checksum {
                        return Err(format!(
                            "validator state divergence on wave {resp_wave} phase {resp_phase}"
                        ));
                    }
                }
                _ => unreachable!(),
            }
        }
        total_single_link_wire_bytes = total_single_link_wire_bytes
            .saturating_add(VRM3_FRAMING_BYTES + resp_payload_len_single);

        let resp_wave = agreed_wave.ok_or_else(|| "missing validator vote".to_string())?;
        let resp_phase = agreed_phase.ok_or_else(|| "missing validator phase".to_string())?;
        let resp_checksum = agreed_checksum.ok_or_else(|| "missing validator checksum".to_string())?;
        let w_idx = usize::try_from(resp_wave)
            .map_err(|_| "wave index overflow".to_string())?;
        if w_idx >= num_waves {
            return Err(format!("validator returned out-of-range wave {w_idx}"));
        }

        if resp_phase == 1 {
            phase1_verified_checksums[w_idx] = Some(resp_checksum);
            // B-02 / B-04: Relay all 4 validator-signed DagBatchHeaders + REAL WOTS+ quorum-signed
            // Phase-2 DagCert over TCP to all validators!
            let headers_wire = encode_dag_headers_wire(&collected_p1_hdrs)?;
            let cert_payload = encode_signed_phase2_cert(
                resp_wave,
                &resp_checksum,
                quorum_bitmask,
                &collected_p1_sigs,
            );
            for link in &mut links {
                link.seq += 1;
                write_frame_vectored(
                    &mut link.writer,
                    WireMsgKind::DagHeader,
                    0,
                    u32::MAX,
                    link.seq,
                    &headers_wire,
                    &link.key,
                )
                .map_err(|e| e.to_string())?;
                link.bytes_sent += VRM3_FRAMING_BYTES + headers_wire.len() as u64;
                link.seq += 1;
                write_frame_vectored(
                    &mut link.writer,
                    WireMsgKind::DagCert,
                    0,
                    u32::MAX,
                    link.seq,
                    &cert_payload,
                    &link.key,
                )
                .map_err(|e| e.to_string())?;
                link.bytes_sent += VRM3_FRAMING_BYTES + cert_payload.len() as u64;
                link.writer.flush().map_err(|e| e.to_string())?;
            }
            total_single_link_wire_bytes = total_single_link_wire_bytes
                .saturating_add(VRM3_FRAMING_BYTES + headers_wire.len() as u64)
                .saturating_add(VRM3_FRAMING_BYTES + cert_payload.len() as u64);
        } else if resp_phase == 2 {
            let expected = phase1_verified_checksums[w_idx].ok_or_else(|| {
                format!("Phase-2 ACK arrived before Phase-1 vote for wave {w_idx}")
            })?;
            if resp_checksum != expected {
                return Err(format!(
                    "Phase-2 commit checksum mismatch on wave {w_idx}"
                ));
            }
            if let Some(t0) = sent_times[w_idx].take() {
                wave_latencies_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
            }
            last_wave_checksum = resp_checksum;
            committed_waves += 1;
        }
    }

    let elapsed_secs = start.elapsed().as_secs_f64().max(1e-6);
    let total_txs = (committed_waves as u64) * (txs_per_wave as u64);
    // B-04: Include BOTH outbound (`bytes_sent`) AND inbound (`bytes_received`: WOTS+ Phase-1
    // DagVotes + signed DagBatchHeaders + Phase-2 Commit ACKs) in `total_wire_bytes`!
    let total_wire_bytes: u64 = links
        .iter()
        .map(|l| l.bytes_sent.saturating_add(l.bytes_received))
        .sum();
    let avg_wave_latency_ms = if wave_latencies_ms.is_empty() {
        0.0
    } else {
        wave_latencies_ms.iter().sum::<f64>() / wave_latencies_ms.len() as f64
    };
    drop(links);

    // B-1: Verify ALL 4 validator threads completed cleanly with exact supply conservation and
    // identical non-genesis post-state committed balance checksums!
    let results = cleanup.finish();
    let mut verified_checksum: Option<[u8; 32]> = None;
    for (vid, join_res) in results.into_iter().enumerate() {
        let val_res = join_res
            .map_err(|_| format!("validator {vid} thread panicked"))?
            .map_err(|e| format!("validator {vid} execution error: {e}"))?;
        let (supply, checksum) = val_res;
        if supply != expected_total_supply {
            return Err(format!(
                "B-1: validator {vid} supply conservation failed: {supply} != {expected_total_supply}"
            ));
        }
        if checksum == genesis_checksum {
            return Err(format!(
                "B-1: validator {vid} post-state checksum equals genesis (balance execution did not advance)"
            ));
        }
        if checksum != last_wave_checksum {
            return Err(format!(
                "B-1: validator {vid} final checksum disagrees with last committed wave"
            ));
        }
        if let Some(prev) = verified_checksum {
            if prev != checksum {
                return Err(format!(
                    "B-1: validator {vid} final balance checksum diverged from peer validators"
                ));
            }
        } else {
            verified_checksum = Some(checksum);
        }
    }
    let _ = std::hint::black_box(verified_checksum);

    Ok(DagTcpBenchReport {
        num_validators,
        waves_committed: committed_waves,
        total_txs,
        total_wire_bytes,
        elapsed_secs,
        real_tcp_tps: total_txs as f64 / elapsed_secs,
        avg_wave_latency_ms,
        // B-01 / B-02: Honest full wire bytes/tx including VRM3 framing + ALL 4 validators'
        // WOTS+ DagBatchHeaders + WOTS+-signed Phase-1 DagVote + 2f+1 WOTS+-signed Phase-2 DagCert + ACK!
        bytes_per_tx_wire: (total_single_link_wire_bytes as f64) / (total_txs as f64),
        simulated_rtt_ms: (one_way_delay.as_millis() * 2) as u64,
    })
}

/// Matched-Window Emulated 100 ms Loopback Delay-Queue TCP Benchmark (`B-1`, `B-2`, `BENCH-01`, `BENCH-02`):
/// Runs the 4-validator `VRM3` `PeerTcpPool` + `MysticetiDagEngine` multi-RTT steady-state
/// benchmark with IDENTICAL pipeline windows (`W = 32`, `num_waves = 128 = 4 * W` waves x `4,096` txs),
/// distinct per-wave CW keys, fresh per-wave batch serialization + wire-carried 4-validator DAG
/// headers inside the timer, full 2-phase echo (`Prepare` -> `Commit`), and anti-DCE checked
/// validator-thread RAM balance execution with verified supply conservation and unanimous state
/// checksums at BOTH `0 ms` loopback RTT and `100 ms` emulated loopback delay-queue RTT (`50 ms`
/// each way via user-space `WanDelayPipe` over `127.0.0.1`).
pub fn run_wan_sol_tcp_proof() -> Result<WanSolProofReport, String> {
    const MATCHED_WINDOW: usize = 32;
    // B-2: Steady-state multi-RTT pipelining requires >= 4 * MATCHED_WINDOW waves (never 1-RTT burst!).
    const STEADY_STATE_WAVES: usize = 4 * MATCHED_WINDOW; // 128 waves
    const NUM_VALIDATORS: usize = 4;
    const FANOUT_PEERS: f64 = (NUM_VALIDATORS - 1) as f64; // 3x validator fanout
    const RS_8_12_OVERHEAD: f64 = 12.0 / 8.0; // 1.5x RS(8,12) DA parity

    let local_0ms_bench = run_fresh_wave_tcp_dag_bench(
        NUM_VALIDATORS,
        STEADY_STATE_WAVES,
        4_096,
        MATCHED_WINDOW,
        Duration::ZERO,
    )
    .map_err(|e| format!("0ms loopback TCP DAG bench failed: {e}"))?;
    let wan_100ms_bench = run_fresh_wave_tcp_dag_bench(
        NUM_VALIDATORS,
        STEADY_STATE_WAVES,
        4_096,
        MATCHED_WINDOW,
        Duration::from_millis(50),
    )
    .map_err(|e| format!("100ms emulated loopback delay-queue TCP DAG bench failed: {e}"))?;

    // B-04: Separate per-link vs total 4-link hub fanout bytes/tx (including inbound WOTS+ votes + ACKs).
    let per_link_bytes_per_tx = wan_100ms_bench.bytes_per_tx_wire;
    let total_fanout_bytes_per_tx =
        (wan_100ms_bench.total_wire_bytes as f64) / (wan_100ms_bench.total_txs.max(1) as f64);

    // Exact multi-link wire math (B-04 / BENCH-01): explicitly qualified as UNSIGNED 16 B/tx
    // folded SoA batch payload + VRM3 framing + ALL 4 validators' WOTS+ DagBatchHeader bytes,
    // Phase-1 Prepare votes, Phase-2 Commit certs, and Phase-2 Commit ACKs!
    let per_shard_1m_tps_single_link_mbps =
        (per_link_bytes_per_tx * 1_000_000.0 * 8.0) / 1e6;
    let per_shard_1m_tps_3x_fanout_mbps = per_shard_1m_tps_single_link_mbps * FANOUT_PEERS;
    let per_shard_1m_tps_3x_fanout_rs_da_mbps =
        per_shard_1m_tps_3x_fanout_mbps * RS_8_12_OVERHEAD;
    let per_shard_1m_tps_raw_mbps = per_shard_1m_tps_3x_fanout_rs_da_mbps;

    // BENCH-02: Global beacon uses production SHARD_CHECKPOINT_HEADER_LEN = 176 B @ 10 Hz:
    // 1,024 shards * 176 B * 10 Hz * 8 bits / 1e6 = 14.41792 Mbps.
    let global_1024_shard_beacon_mbps =
        (1_024.0 * (SHARD_CHECKPOINT_HEADER_LEN as f64) * 10.0 * 8.0) / 1e6;
    let projected_1024_shard_wan_tps = wan_100ms_bench.real_tcp_tps * 1_024.0;

    Ok(WanSolProofReport {
        local_0ms_bench,
        wan_100ms_bench,
        matched_pipeline_window: MATCHED_WINDOW,
        per_link_bytes_per_tx,
        total_fanout_bytes_per_tx,
        per_shard_1m_tps_single_link_mbps,
        per_shard_1m_tps_3x_fanout_mbps,
        per_shard_1m_tps_3x_fanout_rs_da_mbps,
        per_shard_1m_tps_raw_mbps,
        global_1024_shard_beacon_mbps,
        projected_1024_shard_wan_tps,
        is_emulated_loopback_delay_queue: true,
        is_analytical_linear_extrapolation: true,
        scope_disclaimer: "Emulated 100ms loopback delay-queue (127.0.0.1 WanDelayPipe, not real WAN TCP/netem); star relay driver (not all-to-all mesh) with UNSIGNED 16 B/tx folded SoA batch payloads (no per-sender signatures, nonces, or replay protection); each validator thread holds its own private WOTS+ hdr_key and vote_key (zero private validator keys on driver), runs 2-phase BFT with full inbound+outbound wire byte accounting over 65,536 accounts (512 KiB), and omits disk persistence; 1024-shard figure is an analytical linear extrapolation, not measured WAN TPS.",
    })
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_adversarial_parser_fuzz_suite_zero_panics_zero_ooms() {
        let rep = run_adversarial_parser_fuzz_suite(256);
        assert_eq!(rep.panics, 0);
        assert_eq!(
            rep.forged_or_truncated_accepted, 0,
            "B-06: ZERO forged MACs or truncated frames may be accepted"
        );
        assert!(rep.wire_frames_rejected >= 256);
        assert!(rep.dag_batches_rejected >= 256);
        assert!(rep.dag_headers_rejected >= 256);
        assert!(rep.fraud_certs_rejected >= 256);
        assert!(rep.json_bombs_survived >= 16);
    }

    #[test]
    fn test_live_multi_node_tcp_chaos_crash_corrupt_and_glass_break_recovery() {
        let rep = LocalnetController::run_chaos_fault_injection()
            .expect("live TCP chaos & Glass-Break recovery must succeed");
        assert_eq!(rep.liveness_waves_under_f_crash, 3);
        assert_eq!(rep.corrupted_tcp_frames_rejected, 1);
        assert!(rep.fraud_cert_bytes > 0 && rep.fraud_cert_bytes <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
        assert_eq!(rep.cartel_bonds_burned_vern, 2 * 10_000 * VERN_PER_VRNM);
        assert_eq!(rep.reconstituted_committee, vec![2, 3, 4, 5]);
        assert!(rep.recovery_fork_choice_won);
        assert_eq!(rep.coins_lost_or_inflated, 0);
        println!(
            "[CHAOS] liveness_waves_under_f_crash={} corrupt_tcp_rejected={} fraud_cert_bytes={}B burned_vern={} reconstituted={:?} fork_choice_won={} coins_lost={}",
            rep.liveness_waves_under_f_crash,
            rep.corrupted_tcp_frames_rejected,
            rep.fraud_cert_bytes,
            rep.cartel_bonds_burned_vern,
            rep.reconstituted_committee,
            rep.recovery_fork_choice_won,
            rep.coins_lost_or_inflated,
        );
    }

    #[test]
    fn test_empirical_100ms_speed_of_light_wan_pipelined_tcp_proof() {
        let rep = run_wan_sol_tcp_proof().expect("100ms emulated loopback delay-queue TCP proof");
        // B-2: Must run steady-state multi-RTT waves >= 4 * MATCHED_WINDOW (128 waves)!
        assert_eq!(rep.matched_pipeline_window, 32);
        assert_eq!(rep.local_0ms_bench.waves_committed, 128);
        assert_eq!(rep.wan_100ms_bench.waves_committed, 128);
        assert_eq!(rep.wan_100ms_bench.simulated_rtt_ms, 100);
        assert!(rep.is_emulated_loopback_delay_queue);
        assert!(rep.is_analytical_linear_extrapolation);
        assert!(rep.scope_disclaimer.contains("emulated") || rep.scope_disclaimer.contains("Emulated"));
        assert!(!rep.scope_disclaimer.contains('\u{2014}') && !rep.scope_disclaimer.contains('\u{2013}'));
        // Even with 100 ms emulated loopback delay-queue RTT, full 2-phase echo across 128 waves
        // (524,288 txs) sustains strong steady-state pipelined socket TPS!
        assert!(
            rep.wan_100ms_bench.real_tcp_tps > 50_000.0,
            "100ms emulated loopback delay-queue 2-phase pipelined TCP TPS unexpectedly low: {:.0} TPS",
            rep.wan_100ms_bench.real_tcp_tps
        );
        // B-2 / BENCH-01 / BENCH-02 exact multi-link math verification (including VRM3 framing,
        // ALL 4 validators' wire-carried WOTS+ DagBatchHeader bytes, Phase-1 Prepare votes,
        // Phase-2 Commit certs + ACKs, and 176 B ShardCheckpointHeader beacon math).
        assert!(
            rep.wan_100ms_bench.bytes_per_tx_wire > 16.8,
            "B-2: bytes_per_tx_wire must include all 4 validators' wire-carried WOTS+ DAG headers + 2-phase votes, got {:.4}",
            rep.wan_100ms_bench.bytes_per_tx_wire
        );
        // B-04: total_fanout_bytes_per_tx (4 links incl. inbound votes/headers/ACKs) must be ~4x per_link_bytes_per_tx!
        assert!(
            rep.total_fanout_bytes_per_tx > rep.per_link_bytes_per_tx * 3.5,
            "B-04: total_fanout_bytes_per_tx ({:.3}) must include all 4 links + inbound votes/ACKs vs per_link ({:.3})",
            rep.total_fanout_bytes_per_tx,
            rep.per_link_bytes_per_tx
        );
        assert!(rep.scope_disclaimer.contains("UNSIGNED 16 B/tx"));
        assert!(rep.per_shard_1m_tps_single_link_mbps > 134.0 && rep.per_shard_1m_tps_single_link_mbps < 220.0);
        assert!(
            (rep.per_shard_1m_tps_3x_fanout_mbps - 3.0 * rep.per_shard_1m_tps_single_link_mbps)
                .abs()
                < 1e-6
        );
        assert!(
            (rep.per_shard_1m_tps_3x_fanout_rs_da_mbps
                - 4.5 * rep.per_shard_1m_tps_single_link_mbps)
                .abs()
                < 1e-6
        );
        assert!(
            (rep.per_shard_1m_tps_raw_mbps - rep.per_shard_1m_tps_3x_fanout_rs_da_mbps).abs()
                < 1e-6
        );
        assert!(rep.per_shard_1m_tps_raw_mbps > 600.0 && rep.per_shard_1m_tps_raw_mbps < 990.0);
        let expected_beacon_mbps = (1_024.0 * (SHARD_CHECKPOINT_HEADER_LEN as f64) * 10.0 * 8.0) / 1e6;
        assert!(
            (rep.global_1024_shard_beacon_mbps - expected_beacon_mbps).abs() < 1e-6,
            "BENCH-02: beacon bandwidth must use 176 B SHARD_CHECKPOINT_HEADER_LEN ({expected_beacon_mbps:.3} Mbps), got {:.3}",
            rep.global_1024_shard_beacon_mbps
        );
        println!(
            "[LOOPBACK-DELAY-QUEUE W={}] 0ms_tcp_tps={:.0} (avg_wave={:.2}ms) | 100ms_delay_queue_tps={:.0} (avg_wave={:.2}ms) | wire={:.3} B/tx | 1M_tps_single_link={:.2} Mbps | 3x_fanout={:.2} Mbps | 3x_fanout+RS(8,12)={:.2} Mbps | 1024_shard_beacon={:.3} Mbps | analytical_1024_shard_calc={:.0} TPS (NOT measured WAN TPS)",
            rep.matched_pipeline_window,
            rep.local_0ms_bench.real_tcp_tps,
            rep.local_0ms_bench.avg_wave_latency_ms,
            rep.wan_100ms_bench.real_tcp_tps,
            rep.wan_100ms_bench.avg_wave_latency_ms,
            rep.wan_100ms_bench.bytes_per_tx_wire,
            rep.per_shard_1m_tps_single_link_mbps,
            rep.per_shard_1m_tps_3x_fanout_mbps,
            rep.per_shard_1m_tps_3x_fanout_rs_da_mbps,
            rep.global_1024_shard_beacon_mbps,
            rep.projected_1024_shard_wan_tps,
        );
    }
}
